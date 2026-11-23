import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4059 : search 171 [2015584, 3986714, 4075274] 5 5299 5 7 5 9 [5, 3, 17] = [] := by
  decide +kernel
