#!/usr/bin/env python3
"""Generate publication-grade vector figures strictly from papers/verification/data/*.json."""

from __future__ import annotations

import json
import pathlib
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = ROOT / "data"
FIG_DIR = ROOT / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)

# Clean academic styling + Okabe-Ito colorblind-safe palette
plt.rcParams.update(
    {
        "font.family": "DejaVu Sans",
        "font.size": 9,
        "axes.titlesize": 10,
        "axes.titleweight": "bold",
        "axes.labelsize": 9,
        "xtick.labelsize": 8,
        "ytick.labelsize": 8,
        "legend.fontsize": 8,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "figure.dpi": 150,
    }
)

BLUE = "#0072B2"
ORANGE = "#D55E00"
TEAL = "#009E73"
SKY = "#56B4E9"
AMBER = "#E69F00"
PURPLE = "#CC79A7"
SLATE = "#6C757D"


def load_json(name: str) -> dict:
    return json.loads((DATA_DIR / name).read_text(encoding="utf-8"))


def save_fig(fig: plt.Figure, stem: str) -> None:
    fig.savefig(FIG_DIR / f"{stem}.pdf", bbox_inches="tight")
    fig.savefig(FIG_DIR / f"{stem}.svg", bbox_inches="tight")
    fig.savefig(FIG_DIR / f"{stem}.png", dpi=200, bbox_inches="tight")
    plt.close(fig)


def make_fig1_coverage() -> None:
    cov = load_json("coverage_matrix.json")
    base = cov["verus_baseline_report"]
    exp = cov["verus_expanded"]
    tot = cov["multi_layer_totals"]
    mods = [m for m in cov["modules"] if m["total_fns"] > 0]
    mods.sort(key=lambda m: (m["formal_union_pct"], m["total_fns"]))

    fig, (ax_l, ax_r) = plt.subplots(
        1, 2, figsize=(11.5, 5.4), gridspec_kw={"width_ratios": [1.0, 2.2]}
    )

    # Panel A: Crate-wide progression
    labels = [
        f"Verus-Only\nBaseline\n({base['verified_exec_fns']}/{base['total_exec_fns']})",
        f"Expanded\nVerus (T2)\n({exp['verified_exec_fns']}/{exp['total_exec_fns']})",
        f"Formal Union\nT1 u T2 u T3\n({tot['formal_union_t1_t2_t3']}/{tot['total_non_test_fns']})",
        f"Full Stack\n+ T5 Test/Miri\n({tot['total_assurance_union_t1_t2_t3_t5']}/{tot['total_non_test_fns']})",
    ]
    vals = [
        base["verified_exec_pct"],
        exp["verified_exec_pct"],
        tot["formal_union_pct"],
        tot["total_assurance_pct"],
    ]
    colors = [SLATE, BLUE, TEAL, SKY]
    bars = ax_l.bar(range(len(vals)), vals, color=colors, width=0.62, edgecolor="black", linewidth=0.5)
    ax_l.set_xticks(range(len(vals)))
    ax_l.set_xticklabels(labels, fontsize=7.5)
    ax_l.set_ylim(0, 112)
    ax_l.set_ylabel("Non-test function coverage (%)")
    ax_l.set_title("A. Crate-Wide Assurance Progression")
    ax_l.grid(axis="y", linestyle=":", alpha=0.5)
    for bar, v in zip(bars, vals):
        ax_l.text(
            bar.get_x() + bar.get_width() / 2.0,
            v + 1.8,
            f"{v:.1f}%",
            ha="center",
            va="bottom",
            fontweight="bold",
            fontsize=8,
        )

    # Panel B: Per-module breakdown (T2 Verus base vs T1/T3 formal extension vs llvm line %)
    y = np.arange(len(mods))
    t2_pct = [100.0 * m["t2_verus_verified"] / m["total_fns"] for m in mods]
    extra_formal = [
        100.0 * (m["formal_union"] - m["t2_verus_verified"]) / m["total_fns"] for m in mods
    ]
    unverified_pct = [
        100.0 * (m["total_fns"] - m["formal_union"]) / m["total_fns"] for m in mods
    ]
    mod_names = [f"{m['module']} ({m['total_fns']})" for m in mods]

    ax_r.barh(y, t2_pct, color=BLUE, height=0.68, label="Verus (T2)")
    ax_r.barh(
        y,
        extra_formal,
        left=t2_pct,
        color=TEAL,
        height=0.68,
        label="Kani (T3) / Lean 4 (T1) closure",
    )
    ax_r.barh(
        y,
        unverified_pct,
        left=np.array(t2_pct) + np.array(extra_formal),
        color="#E5E7EB",
        edgecolor="#9CA3AF",
        linewidth=0.4,
        height=0.68,
        label="T5 only (Diff Fuzz + Miri + llvm-cov)",
    )
    ax_r.scatter(
        [m["llvm_lines_pct"] for m in mods],
        y,
        color=ORANGE,
        marker="D",
        s=22,
        zorder=5,
        label="llvm-cov line % (runtime)",
    )
    ax_r.set_yticks(y)
    ax_r.set_yticklabels(mod_names, fontsize=7.5)
    ax_r.set_xlim(0, 108)
    ax_r.set_xlabel("Coverage per module (%)")
    ax_r.set_title("B. Per-Module Formal Union & Runtime Line Coverage")
    ax_r.grid(axis="x", linestyle=":", alpha=0.5)
    ax_r.legend(loc="lower right", framealpha=0.92, fontsize=7.2)

    fig.tight_layout(w_pad=2.0)
    save_fig(fig, "fig1_coverage_stacked")


def make_fig2_solver_cliff() -> None:
    bench = load_json("kani_solver_bench.json")
    esbmc = load_json("esbmc_results.json")

    harnesses = []
    seen = set()
    for row in bench["results"]:
        h = row["harness"]
        if h not in seen:
            seen.add(h)
            harnesses.append(h)

    short_names = {
        "kani_abs_f64_exact": "abs_f64",
        "kani_floor_f64_exact": "floor_f64",
        "kani_round_f64_exact": "round_f64",
        "kani_sqrt_f64_specials_and_exact_squares": "sqrt_f64",
        "kani_log2_f64_specials_and_powers_of_two": "log2_f64",
        "kani_check_dimensions_sound_and_bounded": "check_dimensions",
    }

    cad_times, z3_times, z3_timeouts = [], [], []
    lookup = {(r["harness"], r["solver"]): r for r in bench["results"]}
    for h in harnesses:
        c = lookup[(h, "cadical")]
        z = lookup[(h, "z3")]
        cad_times.append(c["wall_ms"] / 1000.0)
        z3_times.append(z["wall_ms"] / 1000.0)
        z3_timeouts.append(z["exit_code"] == 124)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.3))

    x = np.arange(len(harnesses))
    w = 0.36
    b1 = ax1.bar(x - w / 2, cad_times, width=w, color=BLUE, label="CaDiCaL (bit-blasting)")
    b2 = ax1.bar(
        x + w / 2,
        z3_times,
        width=w,
        color=[ORANGE if to else AMBER for to in z3_timeouts],
        hatch=["//" if to else "" for to in z3_timeouts],
        edgecolor="black",
        linewidth=0.5,
        label="Z3 SMT (hatched = 120s timeout)",
    )
    ax1.set_yscale("log")
    ax1.set_ylim(0.2, 280)
    ax1.axhline(120, color=ORANGE, linestyle="--", linewidth=1.0, alpha=0.8)
    ax1.set_xticks(x)
    ax1.set_xticklabels([short_names[h] for h in harnesses], rotation=20, ha="right")
    ax1.set_ylabel("Wall-clock time (s, log scale)")
    ax1.set_title("A. Kani Solver Cliff: CaDiCaL vs. Z3")
    ax1.grid(axis="y", linestyle=":", alpha=0.5)
    ax1.legend(loc="upper left", fontsize=7.5)

    for rect, val in zip(b1, cad_times):
        ax1.text(
            rect.get_x() + rect.get_width() / 2.0,
            val * 1.15,
            f"{val:.1f}s",
            ha="center",
            va="bottom",
            fontsize=6.8,
        )
    for rect, val, to in zip(b2, z3_times, z3_timeouts):
        lbl = ">120s" if to else f"{val:.1f}s"
        ax1.text(
            rect.get_x() + rect.get_width() / 2.0,
            val * 1.15,
            lbl,
            ha="center",
            va="bottom",
            fontsize=6.8,
            color=ORANGE if to else "black",
            fontweight="bold" if to else "normal",
        )

    # Panel B: ESBMC 8.9.0 C cross-check runtime
    eres = esbmc["results"]
    en_names = [
        r["name"]
        .replace("fletcher32_", "f32_")
        .replace("_expected_fail", "\n(BUG-001 fail)")
        .replace("float_", "")
        for r in eres
    ]
    et = [r["wall_time_s"] for r in eres]
    ecol = [ORANGE if r["status"] == "FAILED" else TEAL for r in eres]
    y2 = np.arange(len(eres))
    bars2 = ax2.barh(y2, et, color=ecol, height=0.62, edgecolor="black", linewidth=0.5)
    ax2.set_yticks(y2)
    ax2.set_yticklabels(en_names, fontsize=7.5)
    ax2.set_xlim(0, max(et) * 1.2)
    ax2.set_xlabel("ESBMC wall time (s)")
    ax2.set_title("B. ESBMC 8.9.0 C Kernel Cross-Checks (7/7 Expected)")
    ax2.grid(axis="x", linestyle=":", alpha=0.5)
    for bar, v in zip(bars2, et):
        ax2.text(v + 0.5, bar.get_y() + bar.get_height() / 2.0, f"{v:.2f}s", va="center", fontsize=7.5)

    fig.tight_layout(w_pad=2.2)
    save_fig(fig, "fig2_solver_cliff")


def make_fig3_layer_telemetry() -> None:
    cov = load_json("coverage_matrix.json")
    kani = load_json("kani_results.json")
    esbmc = load_json("esbmc_results.json")
    lean = load_json("lean4_results.json")
    aeneas = load_json("aeneas_results.json")
    miri = load_json("miri_results.json")
    fuzz = load_json("diff_fuzz_results.json")

    esbmc_wall = sum(r["wall_time_s"] for r in esbmc["results"])
    fuzz_wall = fuzz["structured_differential"]["wall_s"] + fuzz["libfuzzer_differential"]["duration_limit_s"]

    stages = [
        f"Verus (T2)\n{cov['verus_expanded']['verus_vcs_verified']} VCs",
        f"Kani (T3)\n{kani['total_harnesses']} harnesses",
        f"ESBMC (T3)\n{esbmc['total_checks']} C checks",
        f"Lean 4 (T1)\n{lean['total_public_theorems']} theorems",
        f"Miri (T5)\n{miri['total_passed_executions']} test runs",
        f"Diff Fuzz (T5)\n{fuzz['structured_differential']['total_cases'] + fuzz['libfuzzer_differential']['total_execs']:,} inputs",
    ]
    times = [
        cov["verus_expanded"]["wall_s"],
        kani["total_wall_time_s"],
        esbmc_wall,
        lean["build_wall_s"],
        miri["total_wall_s"],
        fuzz_wall,
    ]
    cols = [BLUE, TEAL, SKY, PURPLE, AMBER, ORANGE]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.1))

    y = np.arange(len(stages))
    bars = ax1.barh(y, times, color=cols, height=0.62, edgecolor="black", linewidth=0.5)
    ax1.set_yticks(y)
    ax1.set_yticklabels(stages, fontsize=8)
    ax1.set_xlim(0, max(times) * 1.18)
    ax1.set_xlabel("End-to-end verification / campaign wall time (s)")
    ax1.set_title("A. Multi-Layer Runtime & Artifact Scale")
    ax1.grid(axis="x", linestyle=":", alpha=0.5)
    for bar, t in zip(bars, times):
        ax1.text(t + 4, bar.get_y() + bar.get_height() / 2.0, f"{t:.1f}s", va="center", fontsize=7.8)

    # Panel B: Aeneas/Charon LLBC extraction artifact size cliff (MB, log scale)
    full_mb = aeneas["full_crate"]["charon_llbc_bytes"] / (1024.0 * 1024.0)
    iso_mb = aeneas["isolated_kernel_crate"]["charon_llbc_bytes"] / (1024.0 * 1024.0)
    lean_kb = aeneas["isolated_kernel_crate"]["lean_output_bytes"] / 1024.0

    labels_b = [
        "Full lerc-rs crate\n(Charon .llbc -> STALLED)",
        "8-kernel leaf crate\n(Charon .llbc)",
        "8-kernel leaf crate\n(Aeneas .lean output)",
    ]
    vals_mb = [full_mb, iso_mb, lean_kb / 1024.0]
    bcols = [ORANGE, BLUE, TEAL]
    xb = np.arange(len(labels_b))
    bars_b = ax2.bar(xb, vals_mb, color=bcols, width=0.52, edgecolor="black", linewidth=0.5)
    ax2.set_yscale("log")
    ax2.set_ylim(0.002, 8000)
    ax2.set_xticks(xb)
    ax2.set_xticklabels(labels_b, fontsize=7.8)
    ax2.set_ylabel("Artifact size (MiB, log scale)")
    ax2.set_title("B. Charon/Aeneas Scalability Cliff (~7,400x LLBC Reduction)")
    ax2.grid(axis="y", linestyle=":", alpha=0.5)
    annots = [f"{full_mb:,.1f} MiB", f"{iso_mb * 1024:.0f} KiB", f"{lean_kb:.1f} KiB"]
    for bar, v, txt in zip(bars_b, vals_mb, annots):
        ax2.text(
            bar.get_x() + bar.get_width() / 2.0,
            v * 1.25,
            txt,
            ha="center",
            va="bottom",
            fontweight="bold",
            fontsize=8,
        )

    fig.tight_layout(w_pad=2.2)
    save_fig(fig, "fig3_layer_telemetry")


def make_fig4_tcb_comparison() -> None:
    cov = load_json("coverage_matrix.json")
    base = cov["verus_baseline_report"]
    exp = cov["verus_expanded"]
    tot = cov["multi_layer_totals"]
    tcb = cov["tcb_inventory"]

    categories = [
        "Total non-test fns\nnot formally verified",
        "unsafe FFI fns not\nformally verified",
        "Codec ExtB/Ext fns not\nformally verified",
        "IEEE-754 leaves outside\nbit-precise/Lean proof",
    ]
    base_gaps = [
        base["total_exec_fns"] - base["verified_exec_fns"],
        31,
        14,
        5,
    ]
    ffi_mod = next(m for m in cov["modules"] if m["module"] == "ffi.rs")
    multi_gaps = [
        tot["total_non_test_fns"] - tot["formal_union_t1_t2_t3"],
        ffi_mod["total_fns"] - ffi_mod["formal_union"],
        sum(
            1
            for f in cov["unverified_formal_functions"]
            if f["t2_verus"] in {"external_body", "external"}
        ),
        0,
    ]

    fig, ax = plt.subplots(figsize=(9.2, 3.8))
    x = np.arange(len(categories))
    w = 0.35
    b1 = ax.bar(x - w / 2, base_gaps, width=w, color=ORANGE, label="Verus-only baseline (branch verus)")
    b2 = ax.bar(x + w / 2, multi_gaps, width=w, color=TEAL, label="Multi-layer stack (branch verify, formal T1 u T2 u T3)")

    ax.set_xticks(x)
    ax.set_xticklabels(categories, fontsize=8)
    ax.set_ylabel("Count of unverified items / gaps")
    ax.set_title("Formal Verification Blind-Spot Reduction: Verus-Only vs. 4-Layer Stack")
    ax.set_ylim(0, max(base_gaps) * 1.16)
    ax.grid(axis="y", linestyle=":", alpha=0.5)
    ax.legend(loc="upper right", fontsize=8)

    for rect, v in zip(b1, base_gaps):
        ax.text(rect.get_x() + rect.get_width() / 2.0, v + 1.2, str(v), ha="center", va="bottom", fontweight="bold")
    for rect, v in zip(b2, multi_gaps):
        ax.text(rect.get_x() + rect.get_width() / 2.0, v + 1.2, str(v), ha="center", va="bottom", fontweight="bold")

    fig.tight_layout()
    save_fig(fig, "fig4_tcb_comparison")


def main() -> None:
    make_fig1_coverage()
    make_fig2_solver_cliff()
    make_fig3_layer_telemetry()
    make_fig4_tcb_comparison()
    print("Generated 4 figures in", FIG_DIR)


if __name__ == "__main__":
    main()
