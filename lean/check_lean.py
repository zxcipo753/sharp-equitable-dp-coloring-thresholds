#!/usr/bin/env python3
"""Audit the EquitableDPAllD Lean 4 source and replay closed proof terms in independent kernels."""

from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
PACKAGE = "EquitableDPAllD"
AUDIT = PACKAGE + ".Audit"
VERSION = "4.35.0"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"(?:\b(?:sorry|admit|axiom|native_decide|sorryAx|unsafe|implemented_by|extern)\b|set_option\s+linter\.)"
)
PRINT = re.compile(r"^#print axioms ([.\w]+)$", re.MULTILINE)
AXIOMS = re.compile(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]")
EMPTY = re.compile(r"'([^']+)' does not depend on any axioms")
KERNEL_REPORTS = {
    "leanchecker": ROOT / "leanchecker_report.txt",
    "leanchecker-paranoid": ROOT / "leanchecker_paranoid_report.txt",
}
TOOLS = ("lean", "leanexport", "leanchecker", "leanchecker-paranoid", "nanoda_bin")

GATE_DIGESTS = {
    "strongly_equitable_dp_coloring_2D_plus_1": "2852e7c02ab3d1d831a0572a863140e1115086713fcaf21dc7d6da71eec6ab29",
    "injective_dp_coloring_2D_plus_1": "d870b985a373444534124094973aabda9c64c1652fa2e2da8f55abb6ce833113",
    "lower_bound_kdd_obstruction": "428cac8975219c567e3a2ef2490fd7cbd0feff70d44070d1c7de5844b08ee038",
    "lower_bound_kd1_obstruction": "5842330cd6e591cd843f4514bb1aa4c430476b6fbeee2e422982d40000afe466",
    "exact_thresholds_2D_plus_1": "c66e312b44c170badd92125fc11c4be9d0977a815fe913372e7ed520f12e36f7",
    "post_coloring_block_partition": "8b0bbdc85fb641686dcc23c7a0a3bbdbbcf9482782ff0b263c08d86d0e07109e"
}
HEADLINES = tuple(GATE_DIGESTS)
STRUCTURAL = ("token_laplacian_vanishing", "link_homology_vanishing", "alternating_homology_vanishing")
AUXILIARY = [
    "Chain.laplacian_form",
    "Chain.hodge",
    "Chain.lift_filling",
    "Token.spectral",
    "Token.local_bound",
    "Hodge.uniform_lists",
    "Hodge.endpoint",
    "Endpoint.group_counts",
    "Endpoint.endpoint_cases",
    "Alternating.group_endpoint",
    "Alternating.idempotent",
    "Filling.Diagram.fundamental_chain",
    "Oriented.Family.transversal",
    "Slots.Data.color_of_transversal",
    "Slots.strong_of_alternating",
    "injective_of_strong",
    "thresholds_of_strong",
    "Choices.list_above_degree",
    "Choices.face_link_pool",
    "Choices.link_vanishing",
    "Choices.vanishing_of_token_test",
    "Choices.copied_pool",
    "Token.Q_pad",
    "Token.inherit_test",
    "Choices.copies_of_token_test",
    "Oriented.intertwine",
    "Oriented.weighted_complex",
    "Oriented.weighted_exact_iff",
    "Choices.copy_weight_sq",
    "Choices.weighted_copies_of_token_test",
    "Oriented.relax_pair",
    "Oriented.harmonic",
    "Choices.block_bound",
    "Choices.harmonic_row",
    "Oriented.join_fill",
    "Oriented.project_cycle",
    "Choices.odd_front",
    "Choices.odd_pool",
    "Choices.endpoint_pool",
    "Slots.Data.join",
    "Slots.Data.slice_swaps",
    "Slots.Data.fill_real",
    "Slots.Data.vanishing",
    "Oriented.odd_representative",
    "Oriented.normalize_one",
    "Slots.Data.balanced_fill",
    "Slots.Data.class_vanishing"
]

def check_config(config: str, manifest: Path):
    for option in ("autoImplicit", "relaxedAutoImplicit"):
        require(re.search(rf"^{option}\s*=\s*false\s*$", config, re.M), f"Missing compiler flag {option}")
    require(re.search(r'^name\s*=\s*"equitable_dp_all_d"$', config, re.M), "Package name")
    require(f'[[lean_lib]]\nname = "{PACKAGE}"' in config, "Library name")
    packages = json.loads(manifest.read_text())["packages"]
    math = next(p for p in packages if p["name"] == "mathlib")
    require(math["rev"] == math["inputRev"] == "56a005855ea17e0b0958f73ec801ae140b0a1679", "Mathlib manifest")


MAIN_TARGETS: list[str] = []


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha256(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1 << 20), b""):
            digest.update(chunk)
    return digest.hexdigest()


def checked(cmd, env, *, stdin=None):
    proc = subprocess.run(
        cmd,
        cwd=ROOT,
        env=env,
        input=stdin,
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
    )
    require(proc.returncode == 0, f"{cmd[0]} exited {proc.returncode}:\n{proc.stdout[-7000:]}")
    return proc.stdout


def source_declarations(path, lines):
    """Index the explicit namespaces and sections used by these source modules."""
    scopes, stack, names = [], [], []
    pairs = {")": "(", "]": "[", "}": "{", "⟩": "⟨"}
    for number, line in enumerate(lines, 1):
        code = line.split("--", 1)[0].rstrip()
        for char in code:
            if char in pairs.values():
                stack.append((char, number))
            elif char in pairs:
                require(stack and stack[-1][0] == pairs[char], f"{path}:{number}: unexpected {char}")
                stack.pop()
        scope = re.fullmatch(r"(namespace|(?:noncomputable )?section)(?: ([.\w]+))?", code)
        closing = re.fullmatch(r"end(?: ([.\w]+))?", code)
        decl = re.match(r"(?:theorem|lemma) ([.\w']+)", code)
        if scope:
            scopes.append((scope[1], scope[2]))
        elif closing:
            require(scopes and scopes[-1][1] == closing[1], f"{path}:{number}: mismatched end")
            scopes.pop()
        elif decl:
            parts = [n for kind, n in scopes if kind == "namespace"]
            names.append(".".join(parts + [decl[1]]))
    require(not stack, f"{path}: unmatched delimiters {stack}")
    require(not scopes, f"{path}: unclosed sections {scopes}")
    return names


def source_audit():
    files = sorted(
        p
        for p in ROOT.rglob("*.lean")
        if not {".lake", ".git", "_refs"}.intersection(p.relative_to(ROOT).parts)
    )
    require(files, "No .lean files found")
    counts, digests, findings = {}, {}, []
    declared = Counter()
    for path in files:
        lines = path.read_text(encoding="utf-8").splitlines()
        name = str(path.relative_to(ROOT))
        counts[name] = len(lines)
        digests[name] = sha256(path)
        declared.update(source_declarations(name, lines))
        for number, line in enumerate(lines, 1):
            code_part = line.split("--", 1)[0]
            if FORBIDDEN.search(code_part):
                findings.append(f"{name}:{number}: {line.strip()}")
    require(not findings, "\n".join(findings))
    require(
        (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v" + VERSION,
        "Unexpected Lean toolchain pin",
    )
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = PRINT.findall(audit_text)
    for target in explicit:
        require(declared[target] == 1, f"Expected one source theorem for {target}, found {declared[target]}")
    main = (ROOT / PACKAGE / "Main.lean").read_text(encoding="utf-8")
    exports = list(HEADLINES) + list(STRUCTURAL)
    for name in HEADLINES:
        require(f"theorem {name} : SpecGate.{name} :=" in main,
                "Missing unconditional export " + name)
    for name in STRUCTURAL:
        require(re.search(rf"^theorem {name}\b", main, re.M), "Missing structural theorem " + name)
    require("theorem alternating_homology_vanishing : Slots.ClassTarget ∧ Slots.AlternatingTarget :=" in main,
            "Unexpected alternation statement")
    bundle = audit_text.split("theorem verified_bundle :", 1)[-1].split("end EquitableDPAllD.Audit")[0]
    expected = " ∧ ".join("SpecGate." + name for name in HEADLINES)
    require(" ".join(bundle.split(":=", 1)[0].split()) == expected, "Incomplete bundle")
    targets = exports + ["Audit.spec_gate_" + n for n in HEADLINES] + AUXILIARY + ["Audit.verified_bundle"]
    MAIN_TARGETS[:] = [PACKAGE + "." + n for n in targets]
    require(Counter(explicit) == Counter(MAIN_TARGETS), f"Audit targets differ: {Counter(explicit) - Counter(MAIN_TARGETS)}, {Counter(MAIN_TARGETS) - Counter(explicit)}")
    rev = "56a005855ea17e0b0958f73ec801ae140b0a1679"
    config = (ROOT / "lakefile.toml").read_text(encoding="utf-8")
    require(f'rev = "{rev}"' in config and f'name = "{PACKAGE}"' in config, "Package or revision mismatch")
    manifest = ROOT / "lake-manifest.json"
    require(sha256(manifest) == "2d3ee2fccfad378b3904e24a8e0a9fd10880c779da47ced7d5a50b379aacaf31", "Reference manifest differs")
    package = ROOT / PACKAGE
    check_config(config, manifest)
    for path in files:
        body = path.read_text(encoding="utf-8")
        require(re.match(r"module\n\n(?:public import [\w.]+\n)+\n@\[expose\] public section\n", body),
                f"Wrong module header in {path}")
    modules = {str(p.relative_to(ROOT).with_suffix("")).replace(os.sep, "."): p for p in files}
    visited = set()
    def visit(name, ancestors):
        require(name in modules, f"Unresolved import {name}")
        require(name not in ancestors, f"Cycle of imports through {name}")
        if name in visited:
            return
        body = modules[name].read_text(encoding="utf-8")
        for mod in re.findall(r"^public import (\S+)$", body, re.MULTILINE):
            if mod != "Mathlib":
                visit(mod, ancestors | {name})
        visited.add(name)
    require(re.findall(r"^public import (\S+)$", modules[PACKAGE].read_text(), re.M) == [AUDIT], "Wrong root")
    visit(PACKAGE, set())
    require(visited == set(modules), f"Unreachable source modules: {set(modules)-visited}")
    specs = (package / "SpecGates.lean").read_text(encoding="utf-8")
    for name, expected in GATE_DIGESTS.items():
        require(f"def {name} : Prop :=" in specs, f"Missing specification of {name}")
        gate = re.search(rf"^theorem spec_gate_{name} :\s+SpecGate\.{name} =\s+\((.*?)\) := rfl$", audit_text, re.M | re.S)
        require(gate, f"Missing native rfl gate {name}")
        rhs = gate[1]
        require(not re.search(r"\b(EquitableDPAllD|SpecGate|Cover|Strong|Equitable|Proper|Universal|InjectionAt|Slots|Endpoint|Token)\b", rhs),
                f"Non-native RHS of {name}")
        actual = hashlib.sha256(" ".join(rhs.split()).encode()).hexdigest()
        require(actual == expected, f"Unexpected statement in gate {name}")
    require(audit_text.count(") := rfl") == len(HEADLINES), "Unexpected number of gates")
    for path in files:
        source = path.read_text(encoding="utf-8")
        for line in source.splitlines():
            code = line.split("--", 1)[0]
            require(not re.search(r"\bpush_neg\b|∑[^\n,]*\bin\b", code), f"Deprecated syntax in {path}")
            require(not re.match(r"^\s*(?:private |meta )?import ", code), f"Nonpublic import in {path}")
    return {
        "native_gate_sources": len(HEADLINES),
        "reachable_modules": sorted(visited),
        "exports": exports,
        "static_targets": len(explicit),
        "mathlib_revision": rev,
        "file_count": len(files),
        "total_lines": sum(counts.values()),
        "per_file_lines": counts,
        "source_sha256": digests,
        "forbidden_constructs": 0,
    }


def check_axioms(lake, env):
    lean = [lake, "env", "lean", "--stdin"]
    audit_text = (ROOT / PACKAGE / "Audit.lean").read_text(encoding="utf-8")
    explicit = sorted(set(PRINT.findall(audit_text)))
    for req in MAIN_TARGETS:
        require(req in explicit, f"Missing #print axioms for {req} in Audit.lean")
    query = f"import {PACKAGE}\n" + "".join(f"#print axioms {t}\n" for t in explicit)
    output = checked(lean, env, stdin=query)
    found = {n: [] for n in EMPTY.findall(output)}
    for n, raw in AXIOMS.findall(output):
        found[n] = sorted(v.strip() for v in raw.split(",") if v.strip())
    require(set(explicit) == set(found), f"Axiom output mismatch: missing={set(explicit)-set(found)}")
    for name, values in found.items():
        require(set(values) <= ALLOWED, f"Unpermitted axioms for {name}: {values}")
    return explicit, found, output


def inspect_export(path: Path, targets: set[str]):
    names, found, assumptions = {0: ""}, set(), set()
    counts = Counter()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        header = stream.readline()
        digest.update(header)
        meta = json.loads(header)["meta"]
        require(meta["lean"]["version"] == VERSION, "Wrong compiler version in proof export")
        lines = 1
        for raw in stream:
            lines += 1
            digest.update(raw)
            row = json.loads(raw)
            if "in" in row:
                part = row.get("str") or row["num"]
                atom = part["str"] if "str" in part else str(part["i"])
                parent = names[part["pre"]]
                names[row["in"]] = f"{parent}.{atom}" if parent else atom
            elif "inductive" in row:
                for key in ("types", "ctors", "recs"):
                    counts[key] += len(row["inductive"][key])
            elif "il" not in row and "ie" not in row:
                kind, decl = next(iter(row.items()))
                require(kind in ("def", "thm", "axiom", "opaque", "quot"), f"Unknown declaration category {kind}")
                counts[kind] += 1
                name = names[decl["name"]]
                if kind == "axiom":
                    require(name in ALLOWED, "Unpermitted export assumption " + name)
                    assumptions.add(name)
                if name in targets:
                    require(
                        kind == "thm" and "type" in decl and "value" in decl,
                        f"{name} is missing an exported theorem type or proof",
                    )
                    found.add(name)
    require(found == targets, f"Missing exported proofs: {sorted(targets - found)}")
    return {
        "lean_version": VERSION,
        "lean_githash": meta["lean"]["githash"],
        "exporter": meta["exporter"],
        "format": meta["format"],
        "bytes": path.stat().st_size,
        "lines": lines,
        "sha256": digest.hexdigest(),
        "axioms": sorted(assumptions),
        "targets": sorted(found),
        "decl_counts": dict(counts),
        "total_exported_decls": sum(counts.values()),
    }


def elapsed(t):
    return round(time.monotonic() - t, 2)


def replay(label, cmd, env):
    print(f"Replaying {label} ...", flush=True)
    started = time.monotonic()
    output = checked(cmd, env)
    print(f"  PASS ({elapsed(started):.2f}s)", flush=True)
    return {"exit_code": 0, "seconds": elapsed(started), "output": output.strip()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true", help="Run only static source hygiene checks.")
    parser.add_argument("--fresh", action="store_true", help="Also recheck Audit from scratch with leanchecker --fresh.")
    parser.add_argument("--threads", type=int, default=4, help="Rust nanoda_bin checker threads.")
    parser.add_argument("--json-out", type=Path, default=ROOT / "lean_audit_report.json")
    parser.add_argument("--nanoda-out", type=Path, default=ROOT / "nanoda_report.txt")
    parser.add_argument("--axioms-out", type=Path, default=ROOT / "axioms_report.txt")
    parser.add_argument("--archive", type=Path, help="Optionally retain the replayed NDJSON as gzip.")
    args = parser.parse_args()
    require(args.threads > 0, "Thread count must be positive")
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    started = time.monotonic()

    report = source_audit()
    print(f"Source audit passed for {report['file_count']} files, {report['total_lines']} lines.", flush=True)
    print(f"Reachable modules {len(report['reachable_modules'])}/{report['file_count']}, native rfl gate sources {report['native_gate_sources']}/{len(HEADLINES)}.")
    print(f"Theorem exports {len(report['exports'])}/9, forbidden constructs {report['forbidden_constructs']}.")
    if args.static_only:
        print(f"Lean v{VERSION}, "
              f"Mathlib {report['mathlib_revision'][:8]}, manifest and {report['static_targets']} print targets checked.")
        print("Source checks only. Elaboration, warnings, proof dependencies and kernel replay are untested.")
        return

    env = dict(os.environ)
    elan = Path(env.get("ELAN_HOME") or Path.home() / ".elan")
    env["PATH"] = str(elan / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = str(args.threads)
    lake = shutil.which("lake", path=env["PATH"])
    require(lake, "Lake was not found")
    bins = {}
    for name in TOOLS:
        resolved = checked([lake, "env", "sh", "-c", 'command -v "$1"', "sh", name], env).strip()
        require(resolved and Path(resolved).is_file(), "Missing binary " + name)
        bins[name] = resolved

    t = time.monotonic()
    checked([lake, "--wfail", "build", PACKAGE], env)
    report["build"] = {"exit_code": 0, "warnings": 0, "seconds": elapsed(t)}
    targets, axioms, axioms_text = check_axioms(lake, env)
    args.axioms_out.write_text(axioms_text, encoding="utf-8")
    report.update(axioms=axioms, explicit_audit_targets=targets)
    print(f"Build and theorem axiom checks passed for {len(targets)} audit targets.", flush=True)

    with tempfile.TemporaryDirectory(prefix="eqdp-audit-") as tmp:
        export = Path(tmp) / "certificates.ndjson"
        t = time.monotonic()
        with export.open("wb") as out:
            subprocess.run(
                [lake, "env", bins["leanexport"], AUDIT, "--", *targets],
                cwd=ROOT,
                env=env,
                stdout=out,
                check=True,
            )
        report["export"] = inspect_export(export, set(targets))
        report["export"]["seconds"] = elapsed(t)
        print(
            f"Checked proof export {report['export']['sha256']} ({report['export']['total_exported_decls']} decls).",
            flush=True,
        )
        for binary in ("leanchecker", "leanchecker-paranoid"):
            report[binary + "_from_export"] = replay(
                binary + " --from-export",
                [bins[binary], "--from-export", str(export)],
                env,
            )
            replay_data = report[binary + "_from_export"]
            KERNEL_REPORTS[binary].write_text(
                f"{PACKAGE} {binary} --from-export\n"
                f"Lean v{VERSION}\nExport SHA-256: {report['export']['sha256']}\n"
                f"Exit code: {replay_data['exit_code']}\nSeconds: {replay_data['seconds']}\n"
                f"{replay_data['output']}\n", encoding="utf-8")
        if args.fresh:
            report["leanchecker_fresh"] = replay(
                "lake env leanchecker --fresh " + AUDIT,
                [lake, "env", "leanchecker", "--fresh", AUDIT],
                env,
            )
        config = Path(tmp) / "nanoda.json"
        config.write_text(
            json.dumps(
                {
                    "export_file_path": str(export),
                    "permitted_axioms": sorted(ALLOWED),
                    "unpermitted_axiom_hard_error": True,
                    "nat_extension": True,
                    "string_extension": True,
                    "pp_to_stdout": True,
                    "print_success_message": True,
                    "num_threads": args.threads,
                }
            )
        )
        nanoda = replay("Rust nanoda_bin", [bins["nanoda_bin"], str(config)], env)
        match = re.search(r"^Checked (\d+) declarations with no errors\s*$", nanoda["output"], re.MULTILINE)
        require(match, "Rust checker did not report its successful declaration count")
        count = int(match[1])
        require(
            count == report["export"]["total_exported_decls"],
            f"Rust declaration count {count} disagrees with NDJSON inventory {report['export']['total_exported_decls']}",
        )
        nanoda.update(declarations=count, errors=0, threads=args.threads)
        report["nanoda_bin"] = nanoda
        args.nanoda_out.write_text(
            f"{PACKAGE} Quadruple-Kernel & nanoda_bin Verification Report\n"
            f"=============================================================\n"
            f"Lean version: {VERSION}\n"
            f"Export SHA-256: {report['export']['sha256']}\n"
            f"Exported targets: {', '.join(targets)}\n"
            f"Exported axioms: {', '.join(report['export']['axioms'])}\n"
            f"Total exported declarations: {count}\n"
            f"leanchecker --from-export: PASS ({report['leanchecker_from_export']['seconds']}s)\n"
            f"leanchecker-paranoid --from-export: PASS ({report['leanchecker-paranoid_from_export']['seconds']}s)\n"
            f"nanoda_bin: PASS ({nanoda['seconds']}s) — {nanoda['output']}\n",
            encoding="utf-8",
        )
        if args.archive:
            args.archive.parent.mkdir(parents=True, exist_ok=True)
            with export.open("rb") as src, args.archive.open("wb") as dest:
                with gzip.GzipFile(filename="", mode="wb", fileobj=dest, mtime=0) as compressed:
                    shutil.copyfileobj(src, compressed)
            report["archive_sha256"] = sha256(args.archive)

    report["elapsed_seconds"] = elapsed(started)
    args.json_out.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"All requested checks passed. Rust checked {count} declarations with zero errors.", flush=True)


if __name__ == "__main__":
    main()
