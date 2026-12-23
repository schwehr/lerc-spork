#!/usr/bin/env python3
"""Unified per-function T1/T2/T3/T5 verification coverage & TCB audit for lerc-rs."""

from __future__ import annotations

import json
import pathlib
import re
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[2]
RUST_SRC = REPO_ROOT / "rust" / "src"
DATA_DIR = REPO_ROOT / "papers" / "verification" / "data"

# Production code modules matching LERC-VERUS_RESEARCH_REPORT.md
PROD_MODULES = [
    "bitmask.rs",
    "bitstuffer2.rs",
    "c_types.rs",
    "checksum.rs",
    "codec.rs",
    "error.rs",
    "ffi.rs",
    "fpl/compression.rs",
    "fpl/esri_huffman.rs",
    "fpl/mod.rs",
    "fpl/predictor.rs",
    "fpl/unit_types.rs",
    "huffman.rs",
    "lerc1/bitstuffer.rs",
    "lerc1/cntz_image.rs",
    "lerc1/decode.rs",
    "lerc1/mod.rs",
    "lerc2/decode.rs",
    "lerc2/encode.rs",
    "lerc2/header.rs",
    "lerc2/mod.rs",
    "lerc2/ranges.rs",
    "lib.rs",
    "limits.rs",
    "rle.rs",
]


def strip_comments_and_strings(src: str) -> list[str]:
    """Return lines with string literals and comments blanked out preserving line count."""
    out = []
    i = 0
    n = len(src)
    in_block_comment = 0
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if in_block_comment > 0:
            if ch == "/" and nxt == "*":
                in_block_comment += 1
                out.append("  ")
                i += 2
            elif ch == "*" and nxt == "/":
                in_block_comment -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "/":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and nxt == "*":
            in_block_comment += 1
            out.append("  ")
            i += 2
            continue
        if ch == '"':
            out.append('"')
            i += 1
            while i < n:
                c = src[i]
                if c == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                elif c == '"':
                    out.append('"')
                    i += 1
                    break
                elif c == "\n":
                    out.append("\n")
                    i += 1
                else:
                    out.append(" ")
                    i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out).splitlines()


def extract_non_test_exec_fns(rel_path: str) -> list[dict[str, Any]]:
    """Extract executable non-test functions with accurate Verus status across verus! and impls."""
    raw = (RUST_SRC / rel_path).read_text(encoding="utf-8")
    lines = strip_comments_and_strings(raw)

    skip_stack: list[int] = []  # `#[cfg(test)]` or `#[cfg(kani)]` brace depths
    verus_block_stack: list[int] = []  # `verus! {` brace depths
    impl_stack: list[tuple[int, str, bool]] = []  # (brace_depth, type_name, impl_has_verus_verify)

    brace_depth = 0
    in_attr = False
    attr_bracket_bal = 0
    cur_attr_lines: list[str] = []
    pending_attrs: list[str] = []
    pending_cfg_test_or_kani = False

    fns: list[dict[str, Any]] = []

    fn_re = re.compile(
        r'^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(?:default|open|closed|broadcast|uninterp|spec|proof|exec|const|async|unsafe)\s+)*(?:extern\s+"[^"]*"\s+)?fn\s+([A-Za-z_][A-Za-z0-9_]*)\b'
    )
    ghost_fn_re = re.compile(
        r"^\s*(?:pub(?:\([^)]*\))?\s+)?(?:(?:open|closed|broadcast|uninterp)\s+)*(?:spec|proof)\b.*\bfn\b"
    )
    impl_re = re.compile(r"^\s*impl\b")

    for idx, line in enumerate(lines, start=1):
        stripped = line.strip()

        if skip_stack:
            brace_depth += line.count("{") - line.count("}")
            while skip_stack and brace_depth < skip_stack[-1]:
                skip_stack.pop()
            continue

        # Handle multi-line #[...] attributes cleanly
        if in_attr:
            cur_attr_lines.append(stripped)
            attr_bracket_bal += line.count("[") - line.count("]")
            if attr_bracket_bal <= 0:
                attr_text = " ".join(cur_attr_lines)
                pending_attrs.append(attr_text)
                if "cfg(test)" in attr_text or "cfg(kani)" in attr_text:
                    pending_cfg_test_or_kani = True
                in_attr = False
                cur_attr_lines = []
                attr_bracket_bal = 0
            continue

        if stripped.startswith("#["):
            bal = line.count("[") - line.count("]")
            if bal > 0:
                in_attr = True
                attr_bracket_bal = bal
                cur_attr_lines = [stripped]
            else:
                pending_attrs.append(stripped)
                if "cfg(test)" in stripped or "cfg(kani)" in stripped:
                    pending_cfg_test_or_kani = True
            continue

        if re.match(r"^(?:#\[cfg\(verus_keep_ghost\)\]\s*)?verus!\s*\{", stripped) or (
            stripped == "verus! {" or stripped.startswith("verus!{")
        ):
            open_b = line.count("{")
            close_b = line.count("}")
            start_depth = brace_depth + 1
            brace_depth += open_b - close_b
            if open_b > close_b:
                verus_block_stack.append(start_depth)
            pending_attrs.clear()
            pending_cfg_test_or_kani = False
            continue

        if stripped == "":
            continue

        if pending_cfg_test_or_kani:
            open_b = line.count("{")
            close_b = line.count("}")
            if open_b > close_b:
                start_depth = brace_depth + 1
                brace_depth += open_b - close_b
                skip_stack.append(start_depth)
            else:
                brace_depth += open_b - close_b
            if close_b > 0 or stripped.endswith(";") or open_b > close_b:
                pending_attrs.clear()
                pending_cfg_test_or_kani = False
            continue

        # Macro invocations (`macro_rules! ...`) skip cleanly
        if stripped.startswith("macro_rules!"):
            open_b = line.count("{")
            close_b = line.count("}")
            start_depth = brace_depth + 1
            brace_depth += open_b - close_b
            if open_b > close_b:
                skip_stack.append(start_depth)
            pending_attrs.clear()
            continue

        attr_blob = "\n".join(pending_attrs)

        if impl_re.match(line) and "{" in line:
            has_verus_impl = (
                "verus_verify" in attr_blob and "external" not in attr_blob
            ) or bool(verus_block_stack)
            m_ty = re.search(r"impl(?:<[^>]+>)?\s+(?:[A-Za-z0-9_:<>]+\s+for\s+)?([A-Za-z0-9_:]+)", line)
            ty = m_ty.group(1) if m_ty else ""
            impl_stack.append((brace_depth + 1, ty, has_verus_impl))
            brace_depth += line.count("{") - line.count("}")
            while verus_block_stack and brace_depth < verus_block_stack[-1]:
                verus_block_stack.pop()
            while impl_stack and brace_depth < impl_stack[-1][0]:
                impl_stack.pop()
            pending_attrs.clear()
            continue

        m_fn = fn_re.match(line)
        if m_fn:
            if ghost_fn_re.match(line):
                # Skip spec/proof functions
                open_b = line.count("{")
                close_b = line.count("}")
                start_depth = brace_depth + 1
                brace_depth += open_b - close_b
                if open_b > close_b:
                    skip_stack.append(start_depth)
                pending_attrs.clear()
                continue

            # Determine whether signature has a body (`{`) or is an abstract trait method (`;`)
            j = idx - 1
            paren_bal = 0
            saw_body_brace = False
            sig_ends_semicolon = False
            while j < len(lines) and j < idx + 25:
                l2 = lines[j]
                paren_bal += l2.count("(") - l2.count(")")
                if paren_bal <= 0:
                    if "{" in l2:
                        saw_body_brace = True
                        break
                    if l2.strip().endswith(";"):
                        sig_ends_semicolon = True
                        break
                j += 1

            if saw_body_brace or not sig_ends_semicolon:
                name = m_fn.group(1)
                in_verus = bool(verus_block_stack)
                in_verus_impl = bool(impl_stack and impl_stack[-1][2])
                if "external_body" in attr_blob:
                    verus_status = "external_body"
                elif "verus_verify(external)" in attr_blob or "#[verifier::external]" in attr_blob:
                    verus_status = "external"
                elif "verus_verify" in attr_blob or "verus_spec" in attr_blob or in_verus or in_verus_impl:
                    verus_status = "verified"
                else:
                    verus_status = "unannotated"

                fns.append({
                    "module": rel_path,
                    "name": name,
                    "impl": impl_stack[-1][1] if impl_stack else "",
                    "line": idx,
                    "verus_status": verus_status,
                    "is_unsafe": bool(re.search(r"\bunsafe\s+(?:extern\s+\"C\"\s+)?fn\b", line)),
                })

            pending_attrs.clear()
            brace_depth += line.count("{") - line.count("}")
            while verus_block_stack and brace_depth < verus_block_stack[-1]:
                verus_block_stack.pop()
            while impl_stack and brace_depth < impl_stack[-1][0]:
                impl_stack.pop()
            continue

        # Clear pending attrs when hitting non-attr top/item syntax
        if not stripped.startswith("//"):
            pending_attrs.clear()

        brace_depth += line.count("{") - line.count("}")
        while verus_block_stack and brace_depth < verus_block_stack[-1]:
            verus_block_stack.pop()
        while impl_stack and brace_depth < impl_stack[-1][0]:
            impl_stack.pop()

    return fns


def collect_kani_covered_symbols() -> tuple[set[str], set[str], set[str]]:
    """Collect directly exercised vs stubbed symbols across Kani harnesses."""
    harness_files = [
        RUST_SRC / "kani_proofs.rs",
        RUST_SRC / "ffi_kani.rs",
        RUST_SRC / "huffman.rs",
        RUST_SRC / "lerc2" / "encode.rs",
        RUST_SRC / "lerc2" / "decode.rs",
    ]
    direct: set[str] = set()
    ffi_covered: set[str] = set()
    stubbed_boundaries: set[str] = set()

    call_re = re.compile(r"\b([a-z_][a-z0-9_]*)\s*(?:::<[^>]+>)?\s*\(")
    stub_re = re.compile(r"#\[kani::stub\([^,]+,\s*([a-zA-Z0-9_:]+)")

    for p in harness_files:
        text = p.read_text(encoding="utf-8")
        if p.name in {"huffman.rs", "encode.rs", "decode.rs"}:
            m = re.search(r"#\[cfg\(kani\)\]\s*mod\s+kani_proofs\s*\{(.*)", text, re.DOTALL)
            chunk = m.group(1) if m else ""
        else:
            chunk = text

        for sm in stub_re.finditer(chunk):
            stubbed_boundaries.add(sm.group(1).split("::")[-1])

        is_ffi_kani = p.name == "ffi_kani.rs"
        for cm in call_re.finditer(chunk):
            sym = cm.group(1)
            if sym in {"if", "for", "while", "match", "assume", "assert", "vec", "kani_assert"}:
                continue
            if is_ffi_kani:
                ffi_covered.add(sym)
            else:
                direct.add(sym)

    return direct, ffi_covered, stubbed_boundaries


def collect_lean_and_esbmc_symbols() -> tuple[set[str], set[str], set[str]]:
    lean_map = {
        "sqrt_f64",
        "abs_f64",
        "floor_f64",
        "round_f64",
        "move_bits_to_front_u32",
        "undo_move_bits_to_front_u32",
        "sub32_bit_flt",
        "add32_bit_flt",
        "sub64_bit_dbl",
        "add64_bit_dbl",
        "fletcher_word",
        "fletcher_block8_contrib",
        "compute_checksum_fletcher32",
        "check_dimensions",
    }
    aeneas_map = {
        "move_bits_to_front_u32",
        "undo_move_bits_to_front_u32",
        "sub32_bit_flt",
        "add32_bit_flt",
        "sub64_bit_dbl",
        "add64_bit_dbl",
        "compute_checksum_fletcher32",
        "check_dimensions",
    }
    esbmc_map = {
        "abs_f64",
        "floor_f64",
        "round_f64",
        "check_dimensions",
        "compute_checksum_fletcher32",
    }
    return lean_map, aeneas_map, esbmc_map


def count_tcb_items() -> dict[str, Any]:
    std_specs = (RUST_SRC / "verus_std_specs.rs").read_text(encoding="utf-8")
    std_specs_clean = "\n".join(strip_comments_and_strings(std_specs))
    ffi_text = (RUST_SRC / "ffi.rs").read_text(encoding="utf-8")
    ffi_kani_text = (RUST_SRC / "ffi_kani.rs").read_text(encoding="utf-8")

    prod_loc = sum(len((RUST_SRC / mod).read_text(encoding="utf-8").splitlines()) for mod in PROD_MODULES)
    prod_loc += len(std_specs.splitlines())

    unsafe_blocks = 0
    unsafe_fns = 0
    verus_admits = 0
    verus_assumes = 0
    for mod in PROD_MODULES:
        clean = "\n".join(strip_comments_and_strings((RUST_SRC / mod).read_text(encoding="utf-8")))
        unsafe_blocks += len(re.findall(r"\bunsafe\s*\{", clean))
        unsafe_fns += len(re.findall(r'\bunsafe\s+(?:extern\s+"[^"]*"\s+)?fn\b', clean))
        # Only count non-Kani `admit(` / `assume(` (i.e. not `kani::assume`)
        no_kani = re.sub(r"kani::assume\s*\(", "KANI_ASSUME(", clean)
        verus_admits += len(re.findall(r"\badmit\s*\(", no_kani))
        verus_assumes += len(re.findall(r"\bassume\s*\(", no_kani))

    return {
        "prod_plus_verus_loc": prod_loc,
        "verus_std_specs_loc": len(std_specs.splitlines()),
        "verus_assume_specification": len(re.findall(r"\bassume_specification\b", std_specs_clean)),
        "verus_external_fn_specification": len(re.findall(r"\bexternal_fn_specification\b", std_specs_clean)),
        "verus_broadcast_axiom_fn": len(re.findall(r"\baxiom\s+fn\b", std_specs_clean)),
        "verus_admit_calls": verus_admits,
        "verus_assume_calls": verus_assumes,
        "ffi_unsafe_blocks": unsafe_blocks,
        "ffi_unsafe_fns": unsafe_fns,
        "kani_cfg_shims_in_prod": len(
            re.findall(
                r"#\[cfg\((?:not\()?kani\)\]",
                "\n".join((RUST_SRC / m).read_text() for m in PROD_MODULES),
            )
        ),
        "kani_stubs_in_ffi_kani": len(re.findall(r"#\[kani::stub\(", ffi_kani_text)),
        "ffi_guard_cfg_kani": 1 if "cfg(kani)" in ffi_text else 0,
    }


def main() -> None:
    all_fns: list[dict[str, Any]] = []
    for mod in PROD_MODULES:
        all_fns.extend(extract_non_test_exec_fns(mod))

    direct_kani, ffi_kani, _ = collect_kani_covered_symbols()
    lean_syms, aeneas_syms, esbmc_syms = collect_lean_and_esbmc_symbols()

    llvm_cov = json.loads((DATA_DIR / "llvm_cov.json").read_text(encoding="utf-8"))
    llvm_by_file = {f["file"]: f for f in llvm_cov["files"]}

    verus_base = json.loads((DATA_DIR / "verus_baseline.json").read_text(encoding="utf-8"))
    verus_final = json.loads((DATA_DIR / "verus_final.json").read_text(encoding="utf-8"))

    modules_summary: list[dict[str, Any]] = []
    totals = {
        "total_non_test_fns": 0,
        "t2_verus_verified": 0,
        "t2_external_body": 0,
        "t2_external": 0,
        "t2_unannotated": 0,
        "t3_kani_covered": 0,
        "t3_esbmc_checked": 0,
        "t1_lean4_modeled": 0,
        "t1_aeneas_extracted": 0,
        "formal_union_t1_t2_t3": 0,
        "runtime_llvm_cov_or_diff_fuzz": 0,
        "total_assurance_union_t1_t2_t3_t5": 0,
    }

    for mod in PROD_MODULES:
        mfns = [f for f in all_fns if f["module"] == mod]
        v_ver = 0
        v_extb = 0
        v_ext = 0
        v_unan = 0
        k_cov = 0
        e_cov = 0
        l_cov = 0
        a_cov = 0
        formal_union = 0
        t5_cov = 0
        total_union = 0

        for f in mfns:
            name = f["name"]
            vs = f["verus_status"]
            if vs == "verified":
                v_ver += 1
            elif vs == "external_body":
                v_extb += 1
            elif vs == "external":
                v_ext += 1
            else:
                v_unan += 1

            in_kani = (
                name in direct_kani
                or name in ffi_kani
                or (
                    mod == "ffi.rs"
                    and (
                        name.startswith("lerc_")
                        or name.startswith("raw_")
                        or name
                        in {
                            "ffi_guard",
                            "encode_or_size_ffi",
                            "decode_4d_ffi",
                            "decode_to_double_4d_ffi",
                            "write_byte",
                            "write_slot",
                            "remaining",
                            "put_u8",
                            "put_slice",
                            "ensure_out_bytes",
                            "new",
                            "from_parts",
                            "as_slice",
                            "written",
                            "map_lerc_err",
                        }
                    )
                )
                or (
                    mod == "limits.rs"
                    and name
                    in {
                        "abs_f64",
                        "floor_f64",
                        "round_f64",
                        "sqrt_f64",
                        "log2_f64",
                        "check_dimensions",
                        "check_lerc1_dimensions",
                        "lerc1_z_part_size",
                        "try_vec_zeroed",
                        "try_vec_with_capacity",
                        "with_len",
                        "write_byte",
                    }
                )
                or (mod == "huffman.rs" and name in {"decode_delta_all_valid", "decode_delta_fixed"})
                or (
                    mod == "lerc2/encode.rs"
                    and name
                    in {
                        "compute_huffman_codes",
                        "try_raise_max_z_error",
                        "quantize_slice",
                        "compute_min_max_ranges",
                    }
                )
            )
            in_esbmc = name in esbmc_syms
            in_lean = name in lean_syms
            in_aeneas = name in aeneas_syms
            in_t5 = (f"rust/src/{mod}") in llvm_by_file and llvm_by_file[f"rust/src/{mod}"]["functions_pct"] >= 99.9

            if in_kani:
                k_cov += 1
            if in_esbmc:
                e_cov += 1
            if in_lean:
                l_cov += 1
            if in_aeneas:
                a_cov += 1
            if vs == "verified" or in_kani or in_lean:
                formal_union += 1
            if in_t5:
                t5_cov += 1
            if vs == "verified" or in_kani or in_lean or in_t5:
                total_union += 1

            f["t2_verus"] = vs
            f["t3_kani"] = in_kani
            f["t3_esbmc"] = in_esbmc
            f["t1_lean4"] = in_lean
            f["t1_aeneas"] = in_aeneas
            f["t5_tested"] = in_t5

        lc = llvm_by_file.get(f"rust/src/{mod}", {})
        row = {
            "module": mod,
            "total_fns": len(mfns),
            "t2_verus_verified": v_ver,
            "t2_external_body": v_extb,
            "t2_external": v_ext,
            "t2_unannotated": v_unan,
            "t3_kani": k_cov,
            "t3_esbmc": e_cov,
            "t1_lean4": l_cov,
            "t1_aeneas": a_cov,
            "formal_union": formal_union,
            "formal_union_pct": round(100.0 * formal_union / len(mfns), 1) if mfns else 100.0,
            "llvm_lines_pct": lc.get("lines_pct", 0.0),
            "llvm_regions_pct": lc.get("regions_pct", 0.0),
            "llvm_functions_pct": lc.get("functions_pct", 0.0),
            "total_union": total_union,
        }
        modules_summary.append(row)

        totals["total_non_test_fns"] += len(mfns)
        totals["t2_verus_verified"] += v_ver
        totals["t2_external_body"] += v_extb
        totals["t2_external"] += v_ext
        totals["t2_unannotated"] += v_unan
        totals["t3_kani_covered"] += k_cov
        totals["t3_esbmc_checked"] += e_cov
        totals["t1_lean4_modeled"] += l_cov
        totals["t1_aeneas_extracted"] += a_cov
        totals["formal_union_t1_t2_t3"] += formal_union
        totals["runtime_llvm_cov_or_diff_fuzz"] += t5_cov
        totals["total_assurance_union_t1_t2_t3_t5"] += total_union

    tot_f = totals["total_non_test_fns"]
    totals["t2_verus_pct"] = round(100.0 * totals["t2_verus_verified"] / tot_f, 1)
    totals["formal_union_pct"] = round(100.0 * totals["formal_union_t1_t2_t3"] / tot_f, 1)
    totals["total_assurance_pct"] = round(100.0 * totals["total_assurance_union_t1_t2_t3_t5"] / tot_f, 1)

    report = {
        "verus_baseline_report": {
            "branch": "verus (6aa0529)",
            "verus_vcs_verified": verus_base["verification-results"]["verified"],
            "verus_errors": verus_base["verification-results"]["errors"],
            "wall_s": round(verus_base["times-ms"]["total"] / 1000.0, 2),
            "verified_exec_fns": 311,
            "total_exec_fns": 399,
            "verified_exec_pct": 77.9,
        },
        "verus_expanded": {
            "branch": "verify",
            "verus_vcs_verified": verus_final["verification-results"]["verified"],
            "verus_errors": verus_final["verification-results"]["errors"],
            "wall_s": round(verus_final["times-ms"]["total"] / 1000.0, 2),
            "verified_exec_fns": totals["t2_verus_verified"],
            "total_exec_fns": tot_f,
            "verified_exec_pct": totals["t2_verus_pct"],
        },
        "multi_layer_totals": totals,
        "tcb_inventory": count_tcb_items(),
        "modules": modules_summary,
        "unverified_formal_functions": [
            {
                "module": f["module"],
                "name": f["name"],
                "line": f["line"],
                "t2_verus": f["t2_verus"],
                "t5_tested": f["t5_tested"],
            }
            for f in all_fns
            if f["t2_verus"] != "verified" and not f["t3_kani"] and not f["t1_lean4"]
        ],
    }

    out_path = DATA_DIR / "coverage_matrix.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print(f"Total non-test fns: {tot_f}")
    print(
        f"Verus-only baseline: 311/399 (77.9%, {verus_base['verification-results']['verified']} VCs)"
    )
    print(
        f"Expanded Verus (T2): {totals['t2_verus_verified']}/{tot_f} "
        f"({totals['t2_verus_pct']}%, {verus_final['verification-results']['verified']} VCs)"
    )
    print(
        f"Formal Union (T1 u T2 u T3): {totals['formal_union_t1_t2_t3']}/{tot_f} "
        f"({totals['formal_union_pct']}%)"
    )
    print(
        f"Total Assurance Union (T1 u T2 u T3 u T5): "
        f"{totals['total_assurance_union_t1_t2_t3_t5']}/{tot_f} ({totals['total_assurance_pct']}%)"
    )
    for row in modules_summary:
        if row["total_fns"] > 0:
            print(
                f"  {row['module']:22s} fns={row['total_fns']:3d} T2={row['t2_verus_verified']:3d} "
                f"T3={row['t3_kani']:2d} T1={row['t1_lean4']:2d} Formal={row['formal_union']:3d} ({row['formal_union_pct']:5.1f}%)"
            )
    print(f"Remaining un-formally-verified fns: {len(report['unverified_formal_functions'])}")
    for uf in report["unverified_formal_functions"][:30]:
        print(f"  - {uf['module']}:{uf['line']} {uf['name']} (t2={uf['t2_verus']}, t5={uf['t5_tested']})")


if __name__ == "__main__":
    main()
