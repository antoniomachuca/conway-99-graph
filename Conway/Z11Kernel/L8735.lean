import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8735 : search 178 [2015584, 3704834] 5 3890 9 21 5 9 [9, 12] = [] := by
  decide +kernel
