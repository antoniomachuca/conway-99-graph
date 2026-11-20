/-
  Conway/Z2R06R07Hook.lean

  hZ2 from the K-type certificates with r06 and r07 removed (2026-11-20).

  `noInvolution_of_ktype_mixed_r06_r07`: hZ2 follows from
  * a refutation of the v1 file `cnfZ2K r` or of the v2 file `cnfZ2K2 r` for every K-type
    r ∉ {0, 6, 7} (so the v1 certificates of r08–r28, note 54, can be used);
  * refutations of the r06 cube CNFs `r06Cubes` (`R06Cert.no_r06`, Conway/Z2R06Cert.lean);
  * refutations of the r07 cube CNFs `r07Cubes` (`R07Sym.no_r07`, Conway/Z2R07Sym.lean);
  * refutations of the 12 K = ∅ subcase CNFs.
  An implication: no CNF is refuted here, and hZ2 stays PENDING (r00–r05 have no certificate).

  Status: PROVED (choice-free) as an implication where the `#print axioms` line is a subset of
  [propext, Quot.sound].
-/
import Conway.Z2R06Cert
import Conway.Z2R07Sym

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace R06Cert
open SymTree KTypeV2 KType R07Sym

theorem noInvolution_of_ktype_mixed_r06_r07
    (hK : ∀ r : Fin 29, r.val ≠ 0 → r.val ≠ 6 → r.val ≠ 7 →
      ¬ Satisfiable (KType.cnfZ2K r.val).2 ∨ ¬ Satisfiable (cnfZ2K2 r.val).2)
    (h6 : ∀ c ∈ r06Cubes, ¬ Satisfiable (F6 ++ units c))
    (h7 : ∀ c ∈ r07Cubes, ¬ Satisfiable (F7 ++ units c))
    (hE : ∀ c ∈ remainingSubcases10, ¬ Satisfiable (KEmpty.cnfKE tailKE c).2) :
    ¬ ∃ (A : Matrix99 Nat), ConwayAdj A ∧ ∃ t : Fin 99 → Fin 99,
      Function.CBijective t ∧ t^[2] = id ∧ HasExactlyOneFixedPoint t ∧
      (∀ i j, A (t i) (t j) = A i j) :=
  KEmpty.noInvolution_of_split
    (fun r => if r = 6 then [[]] else if r = 7 then [[]] else
      (KType.cnfZ2K r).2 ++ (cnfZ2K2 r).2)
    (fun Y r hC e => by
      rcases Nat.decEq r 6 with h6' | h6'
      · rw [if_neg h6']
        rcases Nat.decEq r 7 with h | h
        · rw [if_neg h]
          refine ⟨Cuts.tau Y, ?_⟩
          rw [evalCNF_append, Bool.and_eq_true]
          refine ⟨?_, good_cnfZ2K2 r Y hC e⟩
          show evalCNF (Cuts.tau Y) (baseNP ++ Cuts2.cutAll ++ kUnits (KType.repTab.getD r [])) = true
          rw [evalCNF_append, evalCNF_append, baseNP_eval hC, Cuts2.cutAll_eval hC, ← e,
            kUnits_eval hC]
          rfl
        · subst h; exact absurd ⟨Y, hC, e⟩ (no_r07 h7)
      · subst h6'; exact absurd ⟨Y, hC, e⟩ (no_r06 h6))
    tailKE (fun _ hC hE => tailKE_eval hC hE)
    (fun r hr => by
      rcases Nat.decEq r.val 6 with h6' | h6'
      · rw [if_neg h6']
        rcases Nat.decEq r.val 7 with h | h
        · rw [if_neg h]
          rcases hK r hr h6' h with h1 | h2
          · exact unsat_append _ _ h1
          · rintro ⟨τ, hτ⟩
            rw [evalCNF_append, Bool.and_eq_true] at hτ
            exact h2 ⟨τ, hτ.2⟩
        · rw [if_pos h]; exact empty_unsat
      · rw [if_pos h6']; exact empty_unsat)
    hE

end R06Cert
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.R06Cert.noInvolution_of_ktype_mixed_r06_r07
