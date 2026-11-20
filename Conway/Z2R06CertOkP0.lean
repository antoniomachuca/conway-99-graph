/- Z2R06Cert: permutation checks part 0 (generated). -/
import Conway.Z2R06CertPerms

namespace Matrix99
open ConwayOrbit ConwayCNF

namespace Z2Block
namespace R06Cert
open SymTree SymCert KTypeV2 KType

theorem okP0 : pt0.all (permGood g6) = true := by decide +kernel

end R06Cert
end Z2Block
end Matrix99
