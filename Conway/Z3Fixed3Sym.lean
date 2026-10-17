/-
  Conway/Z3Fixed3Sym.lean

  Symmetry reduction of the fixed-3 case split to 24 representatives.

  * `relabelF`: relabelling by a permutation that maps the fixed points
    {0, 1, 2} onto themselves (they may be permuted); trace preserved.
  * Data: for each of the 216 configurations k (`cfgPi`, `cfgM1`, `cfgM2`)
    a relabelling `sigs[k]` of the indices 0..14 and a representative
    `repOf[k]` ∈ `reps` (24 entries).  Every table entry is checked in the
    kernel by `decide`: `symOK_c` (T(rep) i j = T(k) (σ i) (σ j)) and
    `goodSig_c` (σ is a permutation of 0..14 mapping {0, 1, 2} to itself).
    The data were produced by `gen_cases.py` (EXPLORED tooling); nothing
    about them is trusted beyond these kernel checks.
  * `exists_rep_table`: every fixed-3 orbit matrix of trace 4 can be
    relabelled so that its 15 x 15 block is `Tk r` for a representative r.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
-/
import Conway.Z3Fixed3Cases

namespace Matrix99
open ConwayOrbit

namespace Z3Fixed3OrbitMatrix

/-! ## Relabelling that may permute the fixed points -/

structure PermF where
  π : Fin 35 → Fin 35
  inj : ∀ a b, π a = π b → a = b
  surj : ∀ y, ∃ x, π x = y
  pres : ∀ i : Fin 35, (π i).val < 3 ↔ i.val < 3

theorem PermF.size (σ : PermF) (i : Fin 35) :
    z3Fixed3OrbitSizes (σ.π i) = z3Fixed3OrbitSizes i := by
  unfold z3Fixed3OrbitSizes
  if h : i.val < 3 then
    rw [if_pos h, if_pos ((σ.pres i).mpr h)]
  else
    rw [if_neg h, if_neg (fun h' => h ((σ.pres i).mp h'))]

def relabelF (M : Z3Fixed3OrbitMatrix) (σ : PermF) : Z3Fixed3OrbitMatrix where
  B := fun i j => M.B (σ.π i) (σ.π j)
  row_sum := fun i => by
    show (List.finRange 35).foldl (fun acc j => acc + M.B (σ.π i) (σ.π j)) 0 = 14
    rw [foldl35_eq (fun j => M.B (σ.π i) (σ.π j)),
      sumFin_comp_eq σ.π σ.inj σ.surj (fun j => M.B (σ.π i) j)]
    exact row_sf M (σ.π i)
  degree_symmetry := fun i j => by
    show z3Fixed3OrbitSizes i * M.B (σ.π i) (σ.π j) =
      z3Fixed3OrbitSizes j * M.B (σ.π j) (σ.π i)
    rw [← σ.size i, ← σ.size j]
    exact M.degree_symmetry (σ.π i) (σ.π j)
  srg_equation := fun i j => by
    show (List.finRange 35).foldl
        (fun acc k => acc + M.B (σ.π i) (σ.π k) * M.B (σ.π k) (σ.π j)) 0 +
        M.B (σ.π i) (σ.π j) = 12 * delta35 i j + 2 * z3Fixed3OrbitSizes j
    rw [foldl35_eq (fun k => M.B (σ.π i) (σ.π k) * M.B (σ.π k) (σ.π j)),
      sumFin_comp_eq σ.π σ.inj σ.surj (fun k => M.B (σ.π i) k * M.B k (σ.π j)),
      srg_sf M (σ.π i) (σ.π j), σ.size j]
    unfold delta35
    if hij : i = j then
      rw [if_pos (congrArg σ.π hij), if_pos hij]
    else
      rw [if_neg (fun e => hij (σ.inj i j e)), if_neg hij]
  diag_parity := fun i => M.diag_parity (σ.π i)
  diag_fixed := fun i hi => M.diag_fixed (σ.π i) ((σ.pres i).mpr hi)
  entry_bound := fun i j => by
    show M.B (σ.π i) (σ.π j) ≤ z3Fixed3OrbitSizes j
    rw [← σ.size j]
    exact M.entry_bound (σ.π i) (σ.π j)

theorem trace_relabelF (M : Z3Fixed3OrbitMatrix) (σ : PermF) :
    topologicalTrace35 (M.relabelF σ).B = topologicalTrace35 M.B := by
  rw [trace_sf, trace_sf]
  exact sumFin_comp_eq σ.π σ.inj σ.surj (fun k => M.B k k)

namespace Cases

/-! ## Configurations, representatives, relabellings -/

def cfgPi (k : Nat) : List Nat := perms4.getD (k / 9) []
def cfgM1 (k : Nat) : Nat := k / 3 % 3
def cfgM2 (k : Nat) : Nat := k % 3
def Tk (k i j : Nat) : Nat := T (cfgPi k) (cfgM1 k) (cfgM2 k) i j

/-- Representative (configuration index) of each of the 216 configurations. -/
def repOf : List Nat := [0, 1, 1, 1, 1, 5, 1, 5, 1, 9, 10, 10, 10, 13, 14, 10, 14, 13, 18, 18, 14, 18, 22, 13, 14, 13, 10, 27, 27, 29, 29, 31, 29, 27, 31, 31, 27, 29, 27, 27, 31, 31, 29, 29, 31, 18, 14, 18, 14, 10, 13, 18, 13, 22, 9, 10, 10, 10, 13, 14, 10, 14, 13, 63, 64, 64, 64, 67, 68, 64, 68, 67, 27, 29, 27, 27, 31, 31, 29, 29, 31, 81, 82, 81, 82, 85, 86, 81, 86, 89, 81, 81, 82, 81, 89, 86, 82, 86, 85, 27, 27, 29, 29, 31, 29, 27, 31, 31, 27, 27, 29, 29, 31, 29, 27, 31, 31, 81, 81, 82, 81, 89, 86, 82, 86, 85, 18, 14, 18, 14, 10, 13, 18, 13, 22, 27, 29, 27, 27, 31, 31, 29, 29, 31, 144, 67, 146, 67, 64, 68, 146, 68, 146, 153, 85, 85, 85, 86, 82, 85, 82, 86, 81, 82, 81, 82, 85, 86, 81, 86, 89, 27, 29, 27, 27, 31, 31, 29, 29, 31, 27, 27, 29, 29, 31, 29, 27, 31, 31, 18, 18, 14, 18, 22, 13, 14, 13, 10, 153, 85, 85, 85, 86, 82, 85, 82, 86, 144, 146, 67, 146, 146, 68, 67, 68, 64]

/-- The 24 representatives. -/
def reps : List Nat := [0, 1, 5, 9, 10, 13, 14, 18, 22, 27, 29, 31, 63, 64, 67, 68, 81, 82, 85, 86, 89, 144, 146, 153]

/-- Relabelling (new index ↦ old index on 0..14) moving configuration k to its representative. -/
def sigs : List (List Nat) := [
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [1, 2, 0, 7, 9, 8, 10, 11, 13, 12, 14, 3, 5, 4, 6],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [1, 2, 0, 7, 10, 8, 9, 11, 14, 12, 13, 3, 6, 4, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [1, 0, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 13, 12, 14],
  [2, 0, 1, 11, 14, 12, 13, 3, 6, 4, 5, 7, 10, 9, 8],
  [2, 0, 1, 11, 12, 13, 14, 3, 4, 5, 6, 7, 9, 8, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [2, 0, 1, 11, 14, 12, 13, 3, 6, 4, 5, 7, 10, 9, 8],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 11, 14, 13, 12],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 11, 14, 13, 12],
  [1, 2, 0, 7, 10, 8, 9, 11, 14, 13, 12, 3, 6, 4, 5],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [1, 0, 2, 7, 8, 10, 9, 3, 4, 6, 5, 11, 13, 12, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [1, 2, 0, 7, 9, 10, 8, 11, 14, 12, 13, 3, 5, 6, 4],
  [2, 0, 1, 11, 12, 13, 14, 3, 4, 5, 6, 7, 10, 8, 9],
  [1, 2, 0, 7, 10, 8, 9, 11, 12, 13, 14, 3, 6, 4, 5],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [1, 0, 2, 7, 8, 9, 10, 3, 4, 5, 6, 11, 14, 12, 13],
  [2, 0, 1, 11, 12, 14, 13, 3, 4, 6, 5, 7, 9, 8, 10],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [1, 2, 0, 7, 9, 8, 10, 11, 12, 14, 13, 3, 5, 4, 6],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [1, 2, 0, 7, 10, 9, 8, 11, 13, 12, 14, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [2, 0, 1, 11, 13, 12, 14, 3, 5, 4, 6, 7, 9, 10, 8],
  [1, 0, 2, 7, 8, 10, 9, 3, 4, 6, 5, 11, 14, 12, 13],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 11, 13, 14, 12],
  [1, 2, 0, 7, 9, 8, 10, 11, 13, 14, 12, 3, 5, 4, 6],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 11, 13, 14, 12],
  [2, 0, 1, 11, 12, 14, 13, 3, 4, 6, 5, 7, 10, 8, 9],
  [2, 0, 1, 11, 13, 12, 14, 3, 5, 4, 6, 7, 9, 10, 8],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [0, 2, 1, 5, 6, 3, 4, 13, 14, 11, 12, 9, 10, 7, 8],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [0, 2, 1, 5, 6, 4, 3, 13, 14, 12, 11, 9, 10, 8, 7],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 6, 5, 3, 4, 10, 9, 7, 8, 14, 13, 11, 12],
  [0, 1, 2, 6, 5, 3, 4, 10, 9, 7, 8, 14, 13, 11, 12],
  [1, 0, 2, 10, 9, 8, 7, 6, 5, 4, 3, 14, 11, 13, 12],
  [2, 0, 1, 14, 13, 11, 12, 6, 5, 3, 4, 10, 8, 9, 7],
  [0, 2, 1, 6, 5, 4, 3, 14, 13, 12, 11, 10, 9, 8, 7],
  [1, 2, 0, 10, 8, 9, 7, 14, 13, 11, 12, 6, 4, 5, 3],
  [0, 2, 1, 6, 5, 4, 3, 14, 13, 12, 11, 10, 9, 8, 7],
  [1, 2, 0, 10, 7, 8, 9, 14, 12, 13, 11, 6, 3, 4, 5],
  [0, 1, 2, 6, 5, 3, 4, 10, 9, 7, 8, 14, 13, 11, 12],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [1, 0, 2, 8, 7, 10, 9, 4, 3, 6, 5, 13, 12, 11, 14],
  [0, 2, 1, 4, 3, 6, 5, 12, 11, 14, 13, 8, 7, 10, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [2, 0, 1, 11, 12, 13, 14, 3, 4, 5, 6, 10, 7, 8, 9],
  [0, 2, 1, 4, 3, 6, 5, 12, 11, 14, 13, 8, 7, 10, 9],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [1, 0, 2, 8, 7, 9, 10, 4, 3, 5, 6, 14, 12, 11, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [2, 0, 1, 11, 12, 14, 13, 3, 4, 6, 5, 9, 7, 8, 10],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 2, 1, 4, 3, 5, 6, 12, 11, 13, 14, 8, 7, 9, 10],
  [0, 2, 1, 4, 3, 5, 6, 12, 11, 13, 14, 8, 7, 9, 10],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [1, 0, 2, 9, 10, 8, 7, 5, 6, 4, 3, 13, 11, 14, 12],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [0, 2, 1, 5, 6, 4, 3, 13, 14, 12, 11, 9, 10, 8, 7],
  [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8, 13, 14, 11, 12],
  [1, 2, 0, 9, 7, 8, 10, 13, 12, 14, 11, 5, 3, 4, 6],
  [2, 0, 1, 13, 14, 11, 12, 5, 6, 3, 4, 9, 8, 10, 7],
  [1, 2, 0, 9, 8, 10, 7, 13, 14, 11, 12, 5, 4, 6, 3],
  [0, 2, 1, 5, 6, 4, 3, 13, 14, 12, 11, 9, 10, 8, 7],
  [0, 1, 2, 6, 5, 4, 3, 10, 9, 8, 7, 14, 13, 12, 11],
  [1, 0, 2, 10, 9, 7, 8, 6, 5, 3, 4, 14, 12, 13, 11],
  [0, 1, 2, 6, 5, 4, 3, 10, 9, 8, 7, 14, 13, 12, 11],
  [0, 2, 1, 6, 5, 3, 4, 14, 13, 11, 12, 10, 9, 7, 8],
  [0, 1, 2, 6, 5, 4, 3, 10, 9, 8, 7, 14, 13, 12, 11],
  [1, 2, 0, 10, 8, 7, 9, 14, 11, 13, 12, 6, 4, 3, 5],
  [2, 0, 1, 14, 13, 12, 11, 6, 5, 4, 3, 10, 7, 9, 8],
  [1, 2, 0, 10, 7, 9, 8, 14, 13, 12, 11, 6, 3, 5, 4],
  [0, 2, 1, 6, 5, 3, 4, 14, 13, 11, 12, 10, 9, 7, 8],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [1, 0, 2, 7, 8, 10, 9, 3, 4, 6, 5, 13, 11, 12, 14],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [2, 0, 1, 12, 11, 13, 14, 4, 3, 5, 6, 10, 8, 7, 9],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [2, 0, 1, 12, 14, 11, 13, 4, 6, 3, 5, 8, 10, 9, 7],
  [1, 0, 2, 8, 7, 9, 10, 4, 3, 5, 6, 12, 13, 11, 14],
  [1, 0, 2, 8, 10, 7, 9, 4, 6, 3, 5, 12, 14, 13, 11],
  [1, 2, 0, 8, 10, 7, 9, 12, 14, 13, 11, 4, 6, 3, 5],
  [1, 0, 2, 8, 10, 7, 9, 4, 6, 3, 5, 12, 14, 13, 11],
  [2, 0, 1, 12, 11, 13, 14, 4, 3, 5, 6, 8, 9, 7, 10],
  [2, 0, 1, 12, 14, 11, 13, 4, 6, 3, 5, 8, 10, 9, 7],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [1, 0, 2, 8, 7, 10, 9, 4, 3, 6, 5, 12, 13, 11, 14],
  [2, 0, 1, 12, 11, 13, 14, 4, 3, 5, 6, 8, 10, 7, 9],
  [0, 2, 1, 4, 3, 6, 5, 12, 11, 14, 13, 8, 7, 10, 9],
  [1, 2, 0, 8, 10, 7, 9, 12, 11, 13, 14, 4, 6, 3, 5],
  [0, 2, 1, 4, 3, 6, 5, 12, 11, 14, 13, 8, 7, 10, 9],
  [1, 2, 0, 8, 9, 10, 7, 12, 14, 11, 13, 4, 5, 6, 3],
  [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10, 12, 11, 13, 14],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [2, 0, 1, 11, 13, 12, 14, 3, 5, 4, 6, 9, 7, 10, 8],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 13, 11, 14, 12],
  [1, 2, 0, 7, 9, 8, 10, 13, 11, 14, 12, 3, 5, 4, 6],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 13, 11, 14, 12],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [2, 0, 1, 11, 13, 12, 14, 3, 5, 4, 6, 9, 7, 10, 8],
  [1, 2, 0, 7, 10, 9, 8, 13, 12, 11, 14, 3, 6, 5, 4],
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
  [2, 0, 1, 11, 13, 12, 14, 3, 5, 4, 6, 10, 7, 9, 8],
  [2, 0, 1, 13, 12, 14, 11, 5, 4, 6, 3, 7, 9, 8, 10],
  [1, 0, 2, 9, 7, 10, 8, 5, 3, 6, 4, 12, 13, 11, 14],
  [1, 0, 2, 9, 7, 10, 8, 5, 3, 6, 4, 12, 13, 11, 14],
  [1, 2, 0, 7, 9, 8, 10, 13, 12, 14, 11, 3, 5, 4, 6],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 13, 11, 14, 12],
  [1, 2, 0, 9, 8, 10, 7, 12, 14, 11, 13, 5, 4, 6, 3],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 13, 11, 14, 12],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [1, 0, 2, 7, 8, 9, 10, 3, 4, 5, 6, 14, 11, 12, 13],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [2, 0, 1, 12, 11, 14, 13, 4, 3, 6, 5, 9, 8, 7, 10],
  [0, 2, 1, 3, 4, 5, 6, 11, 12, 13, 14, 7, 8, 9, 10],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [1, 0, 2, 9, 10, 7, 8, 5, 6, 3, 4, 13, 12, 14, 11],
  [2, 0, 1, 13, 14, 12, 11, 5, 6, 4, 3, 9, 7, 10, 8],
  [0, 2, 1, 5, 6, 3, 4, 13, 14, 11, 12, 9, 10, 7, 8],
  [1, 2, 0, 9, 7, 10, 8, 13, 14, 12, 11, 5, 3, 6, 4],
  [0, 2, 1, 5, 6, 3, 4, 13, 14, 11, 12, 9, 10, 7, 8],
  [1, 2, 0, 9, 8, 7, 10, 13, 11, 14, 12, 5, 4, 3, 6],
  [0, 1, 2, 5, 6, 4, 3, 9, 10, 8, 7, 13, 14, 12, 11],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [1, 0, 2, 8, 7, 9, 10, 4, 3, 5, 6, 12, 14, 11, 13],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [0, 2, 1, 4, 3, 5, 6, 12, 11, 13, 14, 8, 7, 9, 10],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [1, 2, 0, 8, 10, 9, 7, 12, 13, 11, 14, 4, 6, 5, 3],
  [2, 0, 1, 12, 11, 14, 13, 4, 3, 6, 5, 8, 9, 7, 10],
  [1, 2, 0, 8, 9, 7, 10, 12, 11, 14, 13, 4, 5, 3, 6],
  [0, 2, 1, 4, 3, 5, 6, 12, 11, 13, 14, 8, 7, 9, 10],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [1, 0, 2, 8, 7, 10, 9, 4, 3, 6, 5, 12, 14, 11, 13],
  [2, 0, 1, 12, 13, 11, 14, 4, 5, 3, 6, 8, 9, 10, 7],
  [2, 0, 1, 12, 11, 14, 13, 4, 3, 6, 5, 8, 10, 7, 9],
  [0, 1, 2, 4, 3, 6, 5, 8, 7, 10, 9, 12, 11, 14, 13],
  [2, 0, 1, 12, 13, 11, 14, 4, 5, 3, 6, 8, 9, 10, 7],
  [1, 0, 2, 8, 9, 7, 10, 4, 5, 3, 6, 12, 13, 14, 11],
  [1, 0, 2, 8, 9, 7, 10, 4, 5, 3, 6, 12, 13, 14, 11],
  [1, 2, 0, 8, 9, 7, 10, 12, 13, 14, 11, 4, 5, 3, 6],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [2, 0, 1, 13, 11, 14, 12, 5, 3, 6, 4, 8, 9, 7, 10],
  [2, 0, 1, 11, 14, 12, 13, 3, 6, 4, 5, 9, 7, 10, 8],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 14, 11, 13, 12],
  [1, 0, 2, 7, 9, 8, 10, 3, 5, 4, 6, 14, 11, 13, 12],
  [1, 2, 0, 9, 7, 10, 8, 11, 14, 12, 13, 5, 3, 6, 4],
  [1, 0, 2, 9, 8, 10, 7, 5, 4, 6, 3, 11, 13, 12, 14],
  [1, 2, 0, 7, 10, 8, 9, 14, 12, 13, 11, 3, 6, 4, 5],
  [1, 0, 2, 9, 8, 10, 7, 5, 4, 6, 3, 11, 13, 12, 14],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [0, 1, 2, 3, 4, 6, 5, 7, 8, 10, 9, 11, 12, 14, 13],
  [2, 0, 1, 11, 14, 12, 13, 3, 6, 4, 5, 10, 7, 9, 8],
  [0, 2, 1, 3, 4, 6, 5, 11, 12, 14, 13, 7, 8, 10, 9],
  [1, 2, 0, 7, 9, 10, 8, 14, 12, 11, 13, 3, 5, 6, 4],
  [2, 0, 1, 11, 14, 12, 13, 3, 6, 4, 5, 10, 7, 9, 8],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 14, 11, 13, 12],
  [1, 0, 2, 7, 10, 8, 9, 3, 6, 4, 5, 14, 11, 13, 12],
  [1, 2, 0, 7, 10, 8, 9, 14, 11, 13, 12, 3, 6, 4, 5]
]

def sig (k i : Nat) : Nat := (sigs.getD k []).getD i 0
def rep (k : Nat) : Nat := repOf.getD k 0

def symOKB (k : Nat) : Bool :=
  (List.range 15).all fun i => (List.range 15).all fun j =>
    decide (Tk (rep k) i j = Tk k (sig k i) (sig k j))

def goodSigB (k : Nat) : Bool :=
  ((List.range 15).all fun i => decide (sig k i < 15)) &&
  ((List.range 15).all fun i => (List.range 15).all fun j =>
    decide (sig k i = sig k j → i = j)) &&
  ((List.range 15).all fun y => (List.range 15).any fun i => decide (sig k i = y)) &&
  ((List.range 15).all fun i => decide (sig k i < 3 ↔ i < 3))

theorem symOK_0 : ∀ k, k < 18 → symOKB (0 + k) = true := by decide
theorem goodSig_0 : ∀ k, k < 18 → goodSigB (0 + k) = true := by decide
theorem symOK_1 : ∀ k, k < 18 → symOKB (18 + k) = true := by decide
theorem goodSig_1 : ∀ k, k < 18 → goodSigB (18 + k) = true := by decide
theorem symOK_2 : ∀ k, k < 18 → symOKB (36 + k) = true := by decide
theorem goodSig_2 : ∀ k, k < 18 → goodSigB (36 + k) = true := by decide
theorem symOK_3 : ∀ k, k < 18 → symOKB (54 + k) = true := by decide
theorem goodSig_3 : ∀ k, k < 18 → goodSigB (54 + k) = true := by decide
theorem symOK_4 : ∀ k, k < 18 → symOKB (72 + k) = true := by decide
theorem goodSig_4 : ∀ k, k < 18 → goodSigB (72 + k) = true := by decide
theorem symOK_5 : ∀ k, k < 18 → symOKB (90 + k) = true := by decide
theorem goodSig_5 : ∀ k, k < 18 → goodSigB (90 + k) = true := by decide
theorem symOK_6 : ∀ k, k < 18 → symOKB (108 + k) = true := by decide
theorem goodSig_6 : ∀ k, k < 18 → goodSigB (108 + k) = true := by decide
theorem symOK_7 : ∀ k, k < 18 → symOKB (126 + k) = true := by decide
theorem goodSig_7 : ∀ k, k < 18 → goodSigB (126 + k) = true := by decide
theorem symOK_8 : ∀ k, k < 18 → symOKB (144 + k) = true := by decide
theorem goodSig_8 : ∀ k, k < 18 → goodSigB (144 + k) = true := by decide
theorem symOK_9 : ∀ k, k < 18 → symOKB (162 + k) = true := by decide
theorem goodSig_9 : ∀ k, k < 18 → goodSigB (162 + k) = true := by decide
theorem symOK_10 : ∀ k, k < 18 → symOKB (180 + k) = true := by decide
theorem goodSig_10 : ∀ k, k < 18 → goodSigB (180 + k) = true := by decide
theorem symOK_11 : ∀ k, k < 18 → symOKB (198 + k) = true := by decide
theorem goodSig_11 : ∀ k, k < 18 → goodSigB (198 + k) = true := by decide

theorem rep_mem : ∀ k, k < 216 → rep k ∈ reps := by decide +kernel

theorem checks (k : Nat) (hk : k < 216) : symOKB k = true ∧ goodSigB k = true := by
  if h0 : k < 18 then
    have e : 0 + (k - 0) = k := by omega
    have a := symOK_0 (k - 0) (by omega)
    have b := goodSig_0 (k - 0) (by omega)
    rw [e] at a b
    exact ⟨a, b⟩
  else
    if h1 : k < 36 then
      have e : 18 + (k - 18) = k := by omega
      have a := symOK_1 (k - 18) (by omega)
      have b := goodSig_1 (k - 18) (by omega)
      rw [e] at a b
      exact ⟨a, b⟩
    else
      if h2 : k < 54 then
        have e : 36 + (k - 36) = k := by omega
        have a := symOK_2 (k - 36) (by omega)
        have b := goodSig_2 (k - 36) (by omega)
        rw [e] at a b
        exact ⟨a, b⟩
      else
        if h3 : k < 72 then
          have e : 54 + (k - 54) = k := by omega
          have a := symOK_3 (k - 54) (by omega)
          have b := goodSig_3 (k - 54) (by omega)
          rw [e] at a b
          exact ⟨a, b⟩
        else
          if h4 : k < 90 then
            have e : 72 + (k - 72) = k := by omega
            have a := symOK_4 (k - 72) (by omega)
            have b := goodSig_4 (k - 72) (by omega)
            rw [e] at a b
            exact ⟨a, b⟩
          else
            if h5 : k < 108 then
              have e : 90 + (k - 90) = k := by omega
              have a := symOK_5 (k - 90) (by omega)
              have b := goodSig_5 (k - 90) (by omega)
              rw [e] at a b
              exact ⟨a, b⟩
            else
              if h6 : k < 126 then
                have e : 108 + (k - 108) = k := by omega
                have a := symOK_6 (k - 108) (by omega)
                have b := goodSig_6 (k - 108) (by omega)
                rw [e] at a b
                exact ⟨a, b⟩
              else
                if h7 : k < 144 then
                  have e : 126 + (k - 126) = k := by omega
                  have a := symOK_7 (k - 126) (by omega)
                  have b := goodSig_7 (k - 126) (by omega)
                  rw [e] at a b
                  exact ⟨a, b⟩
                else
                  if h8 : k < 162 then
                    have e : 144 + (k - 144) = k := by omega
                    have a := symOK_8 (k - 144) (by omega)
                    have b := goodSig_8 (k - 144) (by omega)
                    rw [e] at a b
                    exact ⟨a, b⟩
                  else
                    if h9 : k < 180 then
                      have e : 162 + (k - 162) = k := by omega
                      have a := symOK_9 (k - 162) (by omega)
                      have b := goodSig_9 (k - 162) (by omega)
                      rw [e] at a b
                      exact ⟨a, b⟩
                    else
                      if h10 : k < 198 then
                        have e : 180 + (k - 180) = k := by omega
                        have a := symOK_10 (k - 180) (by omega)
                        have b := goodSig_10 (k - 180) (by omega)
                        rw [e] at a b
                        exact ⟨a, b⟩
                      else
                        -- last chunk
                        have e : 198 + (k - 198) = k := by omega
                        have a := symOK_11 (k - 198) (by omega)
                        have b := goodSig_11 (k - 198) (by omega)
                        rw [e] at a b
                        exact ⟨a, b⟩

/-! ## From the checks to statements -/

theorem symOK_spec {k : Nat} (h : symOKB k = true) (i j : Nat) (hi : i < 15) (hj : j < 15) :
    Tk (rep k) i j = Tk k (sig k i) (sig k j) := by
  unfold symOKB at h
  rw [List.all_eq_true] at h
  have h1 := h i (List.mem_range.mpr hi)
  rw [List.all_eq_true] at h1
  exact of_decide_eq_true (h1 j (List.mem_range.mpr hj))

theorem goodSig_spec {k : Nat} (h : goodSigB k = true) :
    (∀ i, i < 15 → sig k i < 15) ∧ (∀ i j, i < 15 → j < 15 → sig k i = sig k j → i = j) ∧
    (∀ y, y < 15 → ∃ i, i < 15 ∧ sig k i = y) ∧ (∀ i, i < 15 → (sig k i < 3 ↔ i < 3)) := by
  unfold goodSigB at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  rw [List.all_eq_true] at h1 h2 h3 h4
  refine ⟨fun i hi => of_decide_eq_true (h1 i (List.mem_range.mpr hi)), ?_, ?_,
    fun i hi => of_decide_eq_true (h4 i (List.mem_range.mpr hi))⟩
  · intro i j hi hj
    have h2i := h2 i (List.mem_range.mpr hi)
    rw [List.all_eq_true] at h2i
    exact of_decide_eq_true (h2i j (List.mem_range.mpr hj))
  · intro y hy
    have h3y := h3 y (List.mem_range.mpr hy)
    rw [List.any_eq_true] at h3y
    obtain ⟨i, hi, he⟩ := h3y
    exact ⟨i, List.mem_range.mp hi, of_decide_eq_true he⟩

/-! ## The relabelling of configuration k -/

def sigPerm (k : Nat) (hg : goodSigB k = true) : PermF where
  π := fun i => if i.val < 15 then ⟨sig k i.val % 35, Nat.mod_lt _ (by decide)⟩ else i
  inj := by
    obtain ⟨g1, g2, _, _⟩ := goodSig_spec hg
    intro a b hab
    if ha : a.val < 15 then
      if hb : b.val < 15 then
        rw [if_pos ha, if_pos hb] at hab
        have e := congrArg Fin.val hab
        change sig k a.val % 35 = sig k b.val % 35 at e
        rw [Nat.mod_eq_of_lt (by have := g1 _ ha; omega),
          Nat.mod_eq_of_lt (by have := g1 _ hb; omega)] at e
        exact Fin.ext (g2 _ _ ha hb e)
      else
        rw [if_pos ha, if_neg hb] at hab
        have e := congrArg Fin.val hab
        change sig k a.val % 35 = b.val at e
        have := g1 _ ha
        omega
    else
      if hb : b.val < 15 then
        rw [if_neg ha, if_pos hb] at hab
        have e := congrArg Fin.val hab
        change a.val = sig k b.val % 35 at e
        have := g1 _ hb
        omega
      else
        rw [if_neg ha, if_neg hb] at hab; exact hab
  surj := by
    obtain ⟨g1, _, g3, _⟩ := goodSig_spec hg
    intro y
    if hy : y.val < 15 then
      obtain ⟨i, hi, he⟩ := g3 y.val hy
      refine ⟨⟨i, by omega⟩, ?_⟩
      show (if (⟨i, _⟩ : Fin 35).val < 15 then _ else _) = y
      rw [if_pos hi]
      apply Fin.ext
      show sig k i % 35 = y.val
      rw [Nat.mod_eq_of_lt (by have := g1 _ hi; omega), he]
    else
      exact ⟨y, if_neg hy⟩
  pres := by
    obtain ⟨g1, _, _, g4⟩ := goodSig_spec hg
    intro i
    if hi : i.val < 15 then
      show (if i.val < 15 then (⟨sig k i.val % 35, _⟩ : Fin 35) else i).val < 3 ↔ i.val < 3
      rw [if_pos hi]
      show sig k i.val % 35 < 3 ↔ i.val < 3
      rw [Nat.mod_eq_of_lt (by have := g1 _ hi; omega)]
      exact g4 _ hi
    else
      show (if i.val < 15 then (⟨sig k i.val % 35, _⟩ : Fin 35) else i).val < 3 ↔ i.val < 3
      rw [if_neg hi]

theorem sigPerm_val (k : Nat) (hg : goodSigB k = true) (i : Fin 35) (hi : i.val < 15) :
    ((sigPerm k hg).π i).val = sig k i.val ∧ sig k i.val < 15 := by
  obtain ⟨g1, _, _, _⟩ := goodSig_spec hg
  refine ⟨?_, g1 _ hi⟩
  show (if i.val < 15 then (⟨sig k i.val % 35, _⟩ : Fin 35) else i).val = sig k i.val
  rw [if_pos hi]
  show sig k i.val % 35 = sig k i.val
  exact Nat.mod_eq_of_lt (by have := g1 _ hi; omega)

theorem perms4_len : perms4.length = 24 := rfl

/-- Every fixed-3 orbit matrix of trace 4 can be relabelled so that its 15 x 15 block is the
    table of one of the 24 representative configurations. -/
theorem exists_rep_table (M : Z3Fixed3OrbitMatrix) (htr : topologicalTrace35 M.B = 4) :
    ∃ M' : Z3Fixed3OrbitMatrix, topologicalTrace35 M'.B = 4 ∧
      ∃ r, r ∈ reps ∧ ∀ i j : Fin 35, i.val < 15 → j.val < 15 → M'.B i j = Tk r i.val j.val := by
  obtain ⟨M2, htr2, hN⟩ := exists_normalC M
  obtain ⟨n, hn, hget⟩ := List.getElem_of_mem (piOf_mem M2 hN)
  rw [perms4_len] at hn
  have h1 := m1Of_le M2
  have h2 := m2Of_le M2
  let k := n * 9 + m1Of M2 * 3 + m2Of M2
  have hk : k < 216 := by omega
  have cpi : cfgPi k = piOf M2 := by
    unfold cfgPi
    rw [show k / 9 = n by omega, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [perms4_len]; exact hn), Option.getD_some]
    exact hget
  have c1 : cfgM1 k = m1Of M2 := by unfold cfgM1; omega
  have c2 : cfgM2 k = m2Of M2 := by unfold cfgM2; omega
  obtain ⟨hs, hg⟩ := checks k hk
  refine ⟨M2.relabelF (sigPerm k hg), ?_, rep k, rep_mem k hk, ?_⟩
  · rw [trace_relabelF, htr2, htr]
  · intro i j hi hj
    obtain ⟨vi, bi⟩ := sigPerm_val k hg i hi
    obtain ⟨vj, bj⟩ := sigPerm_val k hg j hj
    show M2.B ((sigPerm k hg).π i) ((sigPerm k hg).π j) = Tk (rep k) i.val j.val
    rw [block15 M2 hN _ _ (by rw [vi]; exact bi) (by rw [vj]; exact bj), vi, vj,
      symOK_spec hs i.val j.val hi hj]
    unfold Tk
    rw [cpi, c1, c2]

#print axioms symOK_0
#print axioms checks
#print axioms rep_mem
#print axioms exists_rep_table

end Cases
end Z3Fixed3OrbitMatrix
end Matrix99
