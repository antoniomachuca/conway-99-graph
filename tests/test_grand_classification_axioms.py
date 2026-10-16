#!/usr/bin/env python3
"""tests/test_grand_classification_axioms.py

Forensic Kernel Axiom and Four-State Taxonomy Audit for Conway.GrandClassification.
Verifies:
1. All remaining declarations compile under Lean 4.33.1 and their kernel
   axioms (via `lake env lean`) are a subset of [propext, Quot.sound] with
   0 sorryAx and 0 Classical.choice.
2. The conditional main theorem `conway_aut_trivial_of_hypotheses` and the
   branch lemma `conway_no_z3_fpf_of_hypotheses` are present.
3. No `sorry` token occurs outside comments in any Conway/*.lean file.

Expected declarations in Conway.GrandClassification:
   - conway_z3_fpf_trace_dichotomy_holds
   - conway_no_z3_fpf_of_hypotheses
   - conway_no_z7_deduction
   - conway_no_order_14_deduction
   - conway_no_order_14_analytical_trace_deduction
   - conway_no_frob21_orbit_row4_deduction
   - conway_divisible_by_7_excluded
   - conway_parity_rigidity_deduction
   - conway_no_order_4_group_deduction
   - conway_no_dihedral_group_deduction
   - conway_aut_trivial_of_hypotheses
"""

import subprocess
import re
from pathlib import Path
import pytest

REPO_ROOT = Path(__file__).resolve().parents[1]
GRAND_LEAN = REPO_ROOT / "Conway" / "GrandClassification.lean"
CONWAY_DIR = REPO_ROOT / "Conway"

ALL_EXPECTED_DECLS = [
    "no_order11_fpf_of_cnf",
    "literatureBounds_of_narrow",
    "no_fixed3_orbit_matrix_of_cnf_unsat",
    "no_z3_fpf_t6_of_cnf_unsat",
    "conway_z3_fpf_trace_dichotomy_holds",
    "conway_no_z3_fpf_of_hypotheses",
    "conway_no_z7_deduction",
    "conway_no_order_14_deduction",
    "conway_no_order_14_analytical_trace_deduction",
    "conway_no_frob21_orbit_row4_deduction",
    "conway_divisible_by_7_excluded",
    "conway_parity_rigidity_deduction",
    "conway_no_order_4_group_deduction",
    "conway_no_dihedral_group_deduction",
    "conway_aut_trivial_of_hypotheses",
]


def get_lean_axioms():
    """Runs `lake env lean Conway/GrandClassification.lean` and parses #print axioms."""
    cmd = ["lake", "env", "lean", str(GRAND_LEAN)]
    result = subprocess.run(cmd, cwd=REPO_ROOT, capture_output=True, text=True)
    assert result.returncode == 0, f"Lean compilation failed with error:\n{result.stderr}"

    axioms_map = {}
    # Pattern 1: 'Matrix99.<decl>' depends on axioms: [<axioms>]
    pattern_dep = re.compile(
        r"'Matrix99\.([A-Za-z0-9_]+)'\s+depends on axioms:\s*\[(.*?)\]", re.DOTALL
    )
    for match in pattern_dep.finditer(result.stdout):
        decl_name = match.group(1)
        raw_axioms = [a.strip() for a in match.group(2).replace("\n", " ").split(",") if a.strip()]
        axioms_map[decl_name] = raw_axioms

    # Pattern 2: 'Matrix99.<decl>' does not depend on any axioms
    pattern_none = re.compile(
        r"'Matrix99\.([A-Za-z0-9_]+)'\s+does not depend on any axioms"
    )
    for match in pattern_none.finditer(result.stdout):
        decl_name = match.group(1)
        axioms_map[decl_name] = []

    return axioms_map


def strip_lean_comments(text: str) -> str:
    """Remove /- ... -/ block comments (non-nested) and -- line comments."""
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    lines = [line.split("--")[0] for line in text.splitlines()]
    return "\n".join(lines)


class TestGrandClassificationKernelAxioms:
    """Forensic verification of Lean 4 kernel axioms for GrandClassification."""

    @classmethod
    def setup_class(cls):
        cls.axioms = get_lean_axioms()

    def test_all_declarations_present_in_kernel_output(self):
        """All expected declarations must be present in kernel output."""
        for decl in ALL_EXPECTED_DECLS:
            assert decl in self.axioms, f"Missing kernel axiom output for {decl}"

    def test_conditional_main_theorems_present(self):
        """The named-hypothesis conditional theorems must exist."""
        for decl in ("conway_aut_trivial_of_hypotheses",
                     "conway_no_z3_fpf_of_hypotheses"):
            assert decl in self.axioms, f"{decl} missing from kernel axioms"

    def test_fictitious_unconditional_theorem_removed(self):
        """The fictitious unconditional theorem must remain absent."""
        assert "conway_automorphism_group_trivial" not in self.axioms, (
            "conway_automorphism_group_trivial must be removed from GrandClassification.lean"
        )

    def test_crowning_theorem_axioms(self):
        """The conditional main theorem must keep axioms in [propext, Quot.sound]."""
        decl = "conway_aut_trivial_of_hypotheses"
        assert decl in self.axioms, f"{decl} missing from kernel axioms"
        ax = set(self.axioms[decl])
        standard_foundations = {"propext", "Quot.sound"}
        assert ax.issubset(standard_foundations), (
            f"{decl} violates standard foundation policy: {ax}"
        )
        assert "sorryAx" not in ax, f"{decl} contains sorryAx"
        assert "Classical.choice" not in ax, f"{decl} contains Classical.choice"

    def test_all_theorems_proved_foundation_policy(self):
        """Every declaration in GrandClassification must satisfy the foundation policy."""
        standard_foundations = {"propext", "Quot.sound"}
        for decl in ALL_EXPECTED_DECLS:
            assert decl in self.axioms, f"Missing axiom record for {decl}"
            ax = set(self.axioms[decl])
            assert ax.issubset(standard_foundations), (
                f"{decl} violates standard foundation policy: {ax}"
            )
            assert "sorryAx" not in ax, f"{decl} contains sorryAx"
            assert "Classical.choice" not in ax, f"{decl} contains Classical.choice"

    def test_zero_sorryax_and_zero_invented_axioms(self):
        """No declaration may transitively depend on sorryAx or invented shortcuts."""
        forbidden_axioms = {
            "sorryAx",
            "djematene_discriminant_obstruction",
            "z3_fixed3_orbit_matrix_certificate_obstruction",
            "conway_no_z2_certificate_obstruction",
        }
        for decl, ax_list in self.axioms.items():
            ax = set(ax_list)
            intersect = ax.intersection(forbidden_axioms)
            assert not intersect, f"{decl} contains forbidden axioms: {intersect}"

    def test_zero_classical_choice_globally(self):
        """No declaration in GrandClassification may pull in Classical.choice."""
        for decl, ax in self.axioms.items():
            assert "Classical.choice" not in ax, (
                f"Declaration {decl} taints kernel with Classical.choice: {ax}"
            )

    def test_source_code_has_zero_active_sorry(self):
        """GrandClassification.lean must contain 0 active sorry tokens."""
        content = strip_lean_comments(GRAND_LEAN.read_text(encoding="utf-8"))
        match = re.search(r"\bsorry\b", content)
        assert not match, f"Found active 'sorry' in GrandClassification.lean"

    def test_no_sorry_token_anywhere_in_conway(self):
        """No `sorry` token may occur outside comments in any Conway/*.lean file."""
        offenders = []
        for path in sorted(CONWAY_DIR.glob("*.lean")):
            content = strip_lean_comments(path.read_text(encoding="utf-8"))
            for idx, line in enumerate(content.splitlines(), start=1):
                if re.search(r"\bsorry\b", line):
                    offenders.append(f"{path.name}:{idx}: {line.strip()}")
        assert not offenders, "Active 'sorry' tokens found:\n" + "\n".join(offenders)
