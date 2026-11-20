import Conway.Z2R06CertLevels
/-! Negative controls for the r06 levelled certificate (2026-11-20). Each mutated check must
    evaluate to `false` in the kernel; the unmutated one to `true`. -/
namespace Matrix99
open ConwayOrbit ConwayCNF
namespace Z2Block
namespace R06Cert
open SymTree SymCert KTypeV2 KType

-- sanity: the real check of level 0
example : c0_0.all (entryOK ps6 (pres lv1)) = true := by decide +kernel
-- (a) a permutation that breaks the matching (swap 1 and 2) is rejected by permGood
example : permGood g6 [0, 2, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] = false := by decide +kernel
-- (b) table entry 1 replaced by the identity: the level-0 folds no longer check
example : c0_0.all (entryOK (ps6.set 1 (ps6.headD [])) (pres lv1)) = false := by decide +kernel
-- (c) level 0 checked against the wrong next level
example : c0_0.all (entryOK ps6 (pres lv2)) = false := by decide +kernel
-- (d) level 12 with table entry 0 (the identity) replaced by entry 1
example : c12_0.all (entryOK (ps6.set 0 (ps6.getD 1 [])) (pres lv13)) = false := by decide +kernel

end R06Cert
end Z2Block
end Matrix99
