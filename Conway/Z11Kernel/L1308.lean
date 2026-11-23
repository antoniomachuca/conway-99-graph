import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1308 : search 178 [345264, 2334364] 5 4112 7 19 5 9 [8, 7] = [] := by
  decide +kernel
