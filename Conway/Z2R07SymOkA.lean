/- Kernel check of the campaign subtree tA (generated). -/
import Conway.Z2R07SymData

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace R07Sym
open SymTree KTypeV2 KType

theorem ok_A : STree.check g7 [] cA tA = true := by decide +kernel

end R07Sym
end Z2Block
end Matrix99

#print axioms Matrix99.Z2Block.R07Sym.ok_A
