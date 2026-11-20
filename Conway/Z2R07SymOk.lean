/- Kernel checks of the other r07 stages (generated). -/
import Conway.Z2R07SymData

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace R07Sym
open SymTree KTypeV2 KType

theorem ok_B : STree.check g7 [cA] bk0 tB = true := by decide +kernel

theorem ok_bk1 : STree.check g7 [] bk1 STree.drat = true := by decide +kernel

theorem ok_bk2 : STree.check g7 [] bk2 STree.drat = true := by decide +kernel

theorem ok_full0 : STree.check g7 [] full0 STree.drat = true := by decide +kernel

theorem ok_full1 : STree.check g7 [] full1 STree.drat = true := by decide +kernel

theorem ok_full2 : STree.check g7 [] full2 STree.drat = true := by decide +kernel

theorem ok_full3 : STree.check g7 [] full3 STree.drat = true := by decide +kernel

theorem ok_full4 : STree.check g7 [] full4 STree.drat = true := by decide +kernel

theorem ok_full5 : STree.check g7 [] full5 STree.drat = true := by decide +kernel

theorem ok_full6 : STree.check g7 [] full6 STree.drat = true := by decide +kernel

theorem ok_full7 : STree.check g7 [] full7 STree.drat = true := by decide +kernel

theorem ok_full8 : STree.check g7 [] full8 STree.drat = true := by decide +kernel

theorem ok_full9 : STree.check g7 [] full9 STree.drat = true := by decide +kernel

theorem ok_full10 : STree.check g7 [] full10 STree.drat = true := by decide +kernel

theorem ok_full11 : STree.check g7 [] full11 STree.drat = true := by decide +kernel

theorem ok_full12 : STree.check g7 [] full12 STree.drat = true := by decide +kernel

theorem ok_full13 : STree.check g7 [] full13 STree.drat = true := by decide +kernel

theorem ok_full14 : STree.check g7 [] full14 STree.drat = true := by decide +kernel

theorem ok_full15 : STree.check g7 [] full15 STree.drat = true := by decide +kernel

theorem ok_S10 : STree.check g7 [full0, full1] pS10 tS10 = true := by decide +kernel

theorem ok_S11 : STree.check g7 [full2, full3] pS11 tS11 = true := by decide +kernel

theorem ok_S12 : STree.check g7 [full4, full5] pS12 tS12 = true := by decide +kernel

theorem ok_S13 : STree.check g7 [full6, full7] pS13 tS13 = true := by decide +kernel

theorem ok_S14 : STree.check g7 [full8, full9] pS14 tS14 = true := by decide +kernel

theorem ok_S15 : STree.check g7 [full10, full11] pS15 tS15 = true := by decide +kernel

theorem ok_S16 : STree.check g7 [full12, full13] pS16 tS16 = true := by decide +kernel

theorem ok_S17 : STree.check g7 [bk0, bk1, full11] pS17 tS17 = true := by decide +kernel

theorem ok_S18 : STree.check g7 [bk1, bk2, full13] pS18 tS18 = true := by decide +kernel

theorem ok_S19 : STree.check g7 [full11, full13, full14, full15] pS19 tS19 = true := by decide +kernel

theorem ok_S6 : STree.check g7 [pS10, pS11, pS12] pS6 tS6 = true := by decide +kernel

theorem ok_S7 : STree.check g7 [pS13, pS14] pS7 tS7 = true := by decide +kernel

theorem ok_S8 : STree.check g7 [pS15, pS16] pS8 tS8 = true := by decide +kernel

theorem ok_S9 : STree.check g7 [pS17, pS18, pS19] pS9 tS9 = true := by decide +kernel

theorem ok_S4 : STree.check g7 [pS6, pS7, pS8] pS4 tS4 = true := by decide +kernel

theorem ok_S5 : STree.check g7 [pS8, pS9] pS5 tS5 = true := by decide +kernel

theorem ok_S2 : STree.check g7 [pS4] pS2 tS2 = true := by decide +kernel

theorem ok_S3 : STree.check g7 [pS5] pS3 tS3 = true := by decide +kernel

theorem ok_S1 : STree.check g7 [pS2, pS3] pS1 tS1 = true := by decide +kernel

theorem ok_S0 : STree.check g7 [pS1] pS0 tS0 = true := by decide +kernel

end R07Sym
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.R07Sym.ok_B
#print axioms Matrix99.Z2Block.R07Sym.ok_S0
