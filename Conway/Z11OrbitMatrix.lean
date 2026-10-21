/-
  Conway/Z11OrbitMatrix.lean

  Orbit-matrix frame for a fixed-point-free automorphism of order 11 of a
  Conway 99-graph (hLit clause `no_order11_fpf`).

  * Generic prime period p (fixed-point-free not needed here): the fibre of
    the orbit label of u has size 1 if s u = u and p otherwise
    (`orbitP_fiber_size`), using `PrimeOrbits.orbit_inj`.
  * For a fixed-point-free map of prime period p on Fin 99, the number of
    orbit labels times p is 99 (`activePLabels_length_fpf`); for p = 11 there
    are 9 orbits (`enumerateZ11FpfOrbits`).
  * `Z11OrbitMatrix`: 9 x 9, symmetric (equal orbit sizes 11), row sums 14,
    B² + B = 12 I + 22 J, even diagonal, entries ≤ 11.
  * `order11_fpf_induces_orbit_matrix`: every fixed-point-free automorphism
    of order 11 of a Conway adjacency matrix yields a `Z11OrbitMatrix`.
  * Sanity bounds for every `Z11OrbitMatrix`: B i i ∈ {0, 2, 4}, B i j ≤ 5.

  Status: PROVED if `#print axioms` below lists only [propext, Quot.sound].
  This is a frame only; the non-existence of a `Z11OrbitMatrix` is NOT
  proved here.
-/
import Conway.PrimeOrbits
import Conway.Z3OrbitEnumeration

namespace ConwayOrbit

open Matrix99

/-! ## 1. Generic prime period: orbit sizes -/

def cycleP {n : Nat} (s : Fin n → Fin n) (p : Nat) (u : Fin n) : List (Fin n) :=
  (List.finRange p).map (fun k => s^[k.val] u)

theorem cycleP_length {n : Nat} (s : Fin n → Fin n) (p : Nat) (u : Fin n) :
    (cycleP s p u).length = p := by
  unfold cycleP
  rw [List.length_map, List.length_finRange]

theorem cycleP_nodup {n p : Nat} (s : Fin n → Fin n) (hpr : IsPrimeNat p)
    (hp : s^[p] = id) (u : Fin n) (hmove : s u ≠ u) : (cycleP s p u).Nodup := by
  unfold cycleP
  exact nodup_map_injective (fun k : Fin p => s^[k.val] u) (List.nodup_finRange p)
    (fun a b hab => PrimeOrbits.orbit_inj hpr hp hmove a b hab)

theorem mem_cycleP_iff_pre {n p : Nat} (s : Fin n → Fin n) (u v : Fin n) :
    v ∈ cycleP s p u ↔ SameOrbit p s u v := by
  unfold cycleP SameOrbit
  constructor
  · intro h
    obtain ⟨k, _, hkv⟩ := List.mem_map.mp h
    exact ⟨k, hkv⟩
  · intro h
    obtain ⟨k, hk⟩ := h
    exact List.mem_map.mpr ⟨k, List.mem_finRange k, hk⟩

theorem orbitP_fiber_size {n p : Nat} (s : Fin n → Fin n) (hpr : IsPrimeNat p)
    (hp : s^[p] = id) (u : Fin n) :
    fiberSize (orbitLabel p s) (orbitLabel p s u) = if s u = u then 1 else p := by
  have hp0 : 0 < p := by have := hpr.1; omega
  by_cases hfixed : s u = u
  · have hiter : ∀ k : Nat, s^[k] u = u := PrimeOrbits.iter_fixed hfixed
    have hsame : ∀ v : Fin n, SameOrbit p s u v ↔ u = v := by
      intro v
      constructor
      · intro hv
        obtain ⟨k, hk⟩ := hv
        rw [hiter k.val] at hk
        exact hk
      · intro hv
        subst v
        exact sameOrbit_refl hp0 u
    have hlabel : ∀ v : Fin n,
        decide (orbitLabel p s v = orbitLabel p s u) = decide (v = u) := by
      intro v
      have heq := orbitLabel_eq_iff (n := n) (p := p) hp0 s hp v u
      have hvu : SameOrbit p s v u ↔ v = u := by
        constructor
        · intro h
          exact ((hsame v).mp (sameOrbit_symm hp0 hp h)).symm
        · intro h
          subst v
          exact sameOrbit_refl hp0 u
      simp [heq, hvu]
    rw [if_pos hfixed]
    unfold fiberSize fiberSum
    calc
      sumFin (fun v => if orbitLabel p s v = orbitLabel p s u then 1 else 0) =
          sumFin (fun v => if v = u then 1 else 0) := by
            apply congrArg sumFin
            funext v
            have hv := hlabel v
            by_cases h1 : orbitLabel p s v = orbitLabel p s u <;>
              by_cases h2 : v = u <;>
              simp [h1, h2] at hv ⊢
      _ = 1 := by simpa [eq_comm] using sumFin_indicator_value u (fun _ => 1)
  · have hmove : s u ≠ u := hfixed
    have hpred : ∀ v : Fin n,
        decide (orbitLabel p s v = orbitLabel p s u) = decide (v ∈ cycleP s p u) := by
      intro v
      have heq := orbitLabel_eq_iff (n := n) (p := p) hp0 s hp v u
      have hmem := mem_cycleP_iff_pre (p := p) s u v
      have hiff : SameOrbit p s v u ↔ v ∈ cycleP s p u := by
        constructor
        · intro h
          exact hmem.mpr (sameOrbit_symm hp0 hp h)
        · intro h
          exact sameOrbit_symm hp0 hp (hmem.mp h)
      by_cases h1 : orbitLabel p s v = orbitLabel p s u
      · have hso := heq.mp h1
        have hm := hiff.mp hso
        simp [h1, hm]
      · by_cases h2 : v ∈ cycleP s p u
        · have hso := hiff.mpr h2
          have hl := heq.mpr hso
          exact False.elim (h1 hl)
        · simp [h1, h2]
    rw [if_neg hfixed]
    unfold fiberSize fiberSum
    calc
      sumFin (fun v => if orbitLabel p s v = orbitLabel p s u then 1 else 0) =
          sumFin (fun v => if v ∈ cycleP s p u then 1 else 0) := by
            apply congrArg sumFin
            funext v
            by_cases h1 : orbitLabel p s v = orbitLabel p s u
            · have hv' := hpred v
              have hb : decide (v ∈ cycleP s p u) = true := by simpa [h1] using hv'
              have h2 := of_decide_eq_true hb
              simp [h1, h2]
            · by_cases h2 : v ∈ cycleP s p u
              · have hv' := hpred v
                have hb : decide (orbitLabel p s v = orbitLabel p s u) = true := by
                  simpa [h2] using hv'
                exact False.elim (h1 (of_decide_eq_true hb))
              · simp [h1, h2]
      _ = p := by
        have hc := countSet_mem_list (cycleP s p u) (cycleP_nodup s hpr hp u hmove)
        rw [cycleP_length] at hc
        simpa [countSet] using hc

theorem orbitP_fiber_size_inactive {n p : Nat} (s : Fin n → Fin n) (hp0 : 0 < p)
    (hp : s^[p] = id) (j : Fin n) (hj : orbitLabel p s j ≠ j) :
    fiberSize (orbitLabel p s) j = 0 := by
  have hnone : ∀ v, orbitLabel p s v ≠ j := by
    intro v hv
    apply hj
    rw [← hv]
    exact orbitLabel_idempotent hp0 s hp v
  unfold fiberSize fiberSum sumFin
  simp only [hnone]
  exact sum_map_zero (List.finRange n)

def activePLabels (p : Nat) (s : Fin 99 → Fin 99) : List (Fin 99) :=
  (List.finRange 99).filter (fun v => decide (orbitLabel p s v = v))

theorem activePLabels_member_iff (p : Nat) (s : Fin 99 → Fin 99) (v : Fin 99) :
    v ∈ activePLabels p s ↔ orbitLabel p s v = v := by
  simp [activePLabels]

theorem activePLabels_nodup (p : Nat) (s : Fin 99 → Fin 99) : (activePLabels p s).Nodup :=
  List.Pairwise.filter _ (List.nodup_finRange 99)

/-- A fixed-point-free map of prime period p on Fin 99: (#orbits) * p = 99. -/
theorem activePLabels_length_fpf {p : Nat} (s : Fin 99 → Fin 99) (hpr : IsPrimeNat p)
    (hp : s^[p] = id) (hfpf : ∀ v, s v ≠ v) :
    p * (activePLabels p s).length = 99 := by
  have hp0 : 0 < p := by have := hpr.1; omega
  have htotal : sumFin (fiberSize (orbitLabel p s)) = 99 := by
    unfold fiberSize
    rw [fiber_sum_partition]
    decide
  have hpoint : ∀ j : Fin 99,
      fiberSize (orbitLabel p s) j = p * (if orbitLabel p s j = j then 1 else 0) := by
    intro j
    by_cases hj : orbitLabel p s j = j
    · have hsize : fiberSize (orbitLabel p s) j = p := by
        have h := orbitP_fiber_size s hpr hp j
        rw [hj] at h
        rw [h, if_neg (hfpf j)]
      rw [hsize, if_pos hj, Nat.mul_one]
    · rw [orbitP_fiber_size_inactive s hp0 hp j hj, if_neg hj, Nat.mul_zero]
  have hsums := congrArg sumFin (funext hpoint)
  have hcount : sumFin (fun j : Fin 99 => if orbitLabel p s j = j then 1 else 0) =
      (activePLabels p s).length := by
    simpa [countSet, activePLabels] using
      countSet_eq_length_filter (fun j : Fin 99 => decide (orbitLabel p s j = j))
  rw [htotal, sumFin_mul_left, hcount] at hsums
  omega

/-! ## 2. Order 11: nine orbits of size 11 -/

theorem isPrime_eleven : IsPrimeNat 11 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (by decide) hd
  have hd0 : d ≠ 0 := by
    intro e
    rw [e] at hd
    exact absurd (Nat.eq_zero_of_zero_dvd hd) (by decide)
  have hc : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 ∨
      d = 10 ∨ d = 11 := by omega
  rcases hc with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hd (by decide)

structure Z11FpfOrbitEnumeration (s : Fin 99 → Fin 99) where
  rep : Fin 9 → Fin 99
  injective : ∀ i j, rep i = rep j → i = j
  active : ∀ i, orbitLabel 11 s (rep i) = rep i
  complete : ∀ u, orbitLabel 11 s u = u → ∃ i, rep i = u

def enumerateZ11FpfOrbits (s : Fin 99 → Fin 99) (h11 : s^[11] = id)
    (hfpf : ∀ v, s v ≠ v) : Z11FpfOrbitEnumeration s := by
  let xs := activePLabels 11 s
  have hlen : xs.length = 9 := by
    have h : 11 * xs.length = 99 := activePLabels_length_fpf s isPrime_eleven h11 hfpf
    omega
  have hnd : xs.Nodup := activePLabels_nodup 11 s
  have hmem : ∀ v, v ∈ xs ↔ orbitLabel 11 s v = v := activePLabels_member_iff 11 s
  let rep : Fin 9 → Fin 99 := fun i => xs.get ⟨i.val, by rw [hlen]; exact i.isLt⟩
  refine ⟨rep, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (List.getElem_inj hnd).mp hij
  · intro i
    exact (hmem (rep i)).mp (List.get_mem xs _)
  · intro u hu
    obtain ⟨i, hi⟩ := List.get_of_mem ((hmem u).mpr hu)
    refine ⟨⟨i.val, by rw [← hlen]; exact i.isLt⟩, ?_⟩
    exact hi

def z11FpfOrbitIndexing (A : Matrix99 Nat) (s : Fin 99 → Fin 99)
    (h11 : s^[11] = id) (hpres : ∀ u v, A (s u) (s v) = A u v)
    (hfpf : ∀ v, s v ≠ v) :
    OrbitIndexing (cyclicEquitableData 11 (by decide) A s h11 hpres) 9 :=
  let e := enumerateZ11FpfOrbits s h11 hfpf
  { rep := e.rep
    injective := e.injective
    active := e.active
    complete := e.complete }

theorem z11Fpf_orbit_sizes (A : Matrix99 Nat) (s : Fin 99 → Fin 99)
    (h11 : s^[11] = id) (hpres : ∀ u v, A (s u) (s v) = A u v)
    (hfpf : ∀ v, s v ≠ v) (i : Fin 9) :
    (z11FpfOrbitIndexing A s h11 hpres hfpf).sizes i = 11 := by
  let e := enumerateZ11FpfOrbits s h11 hfpf
  change fiberSize (orbitLabel 11 s) (e.rep i) = 11
  have hact := e.active i
  have hsize := orbitP_fiber_size s isPrime_eleven h11 (e.rep i)
  rw [hact, if_neg (hfpf _)] at hsize
  exact hsize

end ConwayOrbit

namespace Matrix99
open ConwayOrbit
open Z3FpfOrbitMatrix (sumFin_congr sumFin_add sumFin_elem_le sq_ge_self)

/-! ## 3. The 9 x 9 orbit matrix -/

structure Z11OrbitMatrix where
  B : Fin 9 → Fin 9 → Nat
  row_sum : ∀ i, sumFin (fun j => B i j) = 14
  symm : ∀ i j, B i j = B j i
  srg_equation : ∀ i j,
    sumFin (fun k => B i k * B k j) + B i j = 12 * (if i = j then 1 else 0) + 22
  diag_even : ∀ i, B i i % 2 = 0
  entry_bound : ∀ i j, B i j ≤ 11

/-- A fixed-point-free automorphism of order 11 induces a `Z11OrbitMatrix`. -/
theorem order11_fpf_induces_orbit_matrix {A : Matrix99 Nat} (hA : ConwayAdj A)
    (g : Fin 99 → Fin 99) (_hbij : Function.CBijective g)
    (hiso : ∀ i j, A (g i) (g j) = A i j) (h11 : g^[11] = id) (hfpf : ∀ x, g x ≠ x) :
    Nonempty Z11OrbitMatrix := by
  let r := z11FpfOrbitIndexing A g h11 hiso hfpf
  have hw := z11Fpf_orbit_sizes A g h11 hiso hfpf
  have hpoly : ∀ u v, sumFin (fun w => A u w * A w v) + A u v =
      12 * (if u = v then 1 else 0) + 2 := by
    intro u v
    rw [sumFin_eq_foldl]
    exact (hA.2.2.2 u v).trans (conway_target_formula u v)
  refine ⟨{
    B := r.matrix
    row_sum := fun i => r.row_sum 14 (conway_row_sum A hA) i
    symm := ?_
    srg_equation := ?_
    diag_even := ?_
    entry_bound := ?_ }⟩
  · intro i j
    have h := r.weighted_symmetry hA.2.1 i j
    rw [hw i, hw j] at h
    omega
  · intro i j
    have h := r.quotient_equation 12 2 hpoly i j
    rw [hw j] at h
    exact h
  · intro i
    have hodd : r.sizes i % 2 = 1 := by rw [hw i]
    exact (cyclicEquitableData 11 (by decide) A g h11 hiso).diagonal_even_of_odd_size
      hA.2.1 hA.1 (r.rep i) hodd
  · intro i j
    have hle := (cyclicEquitableData 11 (by decide) A g h11 hiso).entry_le_size
      (fun u v => by rcases hA.2.2.1 u v with h0 | h1 <;> omega) (r.rep i) (r.rep j)
    change r.matrix i j ≤ r.sizes j at hle
    rw [hw j] at hle
    exact hle

/-! ## 4. Row-prototype bounds -/

namespace Z11OrbitMatrix

variable (M : Z11OrbitMatrix)

/-- Diagonal equation in squared form: Σ_k B i k ² + B i i = 34. -/
theorem sq_row (i : Fin 9) : sumFin (fun k => M.B i k * M.B i k) + M.B i i = 34 := by
  have h := M.srg_equation i i
  rw [if_pos rfl] at h
  have hpt : ∀ k, M.B i k * M.B k i = M.B i k * M.B i k := fun k => by rw [M.symm k i]
  rw [sumFin_congr hpt] at h
  exact h

/-- Σ_k B i k (B i k − 1) = 20 − B i i, in additive form. -/
theorem excess_row (i : Fin 9) :
    sumFin (fun k => M.B i k * M.B i k - M.B i k) + M.B i i = 20 := by
  have hpt : ∀ k, M.B i k * M.B i k = M.B i k + (M.B i k * M.B i k - M.B i k) := by
    intro k
    have := sq_ge_self (M.B i k)
    omega
  have hsq := sq_row M i
  rw [sumFin_congr hpt, sumFin_add, M.row_sum i] at hsq
  omega

/-- Every entry is at most 5. -/
theorem entry_le_five (i j : Fin 9) : M.B i j ≤ 5 := by
  have hex := excess_row M i
  have hel : M.B i j * M.B i j - M.B i j ≤ sumFin (fun k => M.B i k * M.B i k - M.B i k) :=
    sumFin_elem_le (fun k => M.B i k * M.B i k - M.B i k) j
  if h6 : 6 ≤ M.B i j then
    have hm : 6 * M.B i j ≤ M.B i j * M.B i j := Nat.mul_le_mul_right _ h6
    omega
  else
    omega

/-- The diagonal entries are 0, 2 or 4. -/
theorem diag_cases (i : Fin 9) : M.B i i = 0 ∨ M.B i i = 2 ∨ M.B i i = 4 := by
  have hsq := sq_row M i
  have hel : M.B i i * M.B i i ≤ sumFin (fun k => M.B i k * M.B i k) :=
    sumFin_elem_le (fun k => M.B i k * M.B i k) i
  have he := M.diag_even i
  if h6 : 6 ≤ M.B i i then
    have hm : 6 * M.B i i ≤ M.B i i * M.B i i := Nat.mul_le_mul_right _ h6
    omega
  else
    omega

end Z11OrbitMatrix

#print axioms ConwayOrbit.orbitP_fiber_size
#print axioms ConwayOrbit.activePLabels_length_fpf
#print axioms ConwayOrbit.enumerateZ11FpfOrbits
#print axioms ConwayOrbit.z11Fpf_orbit_sizes
#print axioms order11_fpf_induces_orbit_matrix
#print axioms Z11OrbitMatrix.entry_le_five
#print axioms Z11OrbitMatrix.diag_cases

end Matrix99
