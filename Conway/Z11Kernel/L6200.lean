import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6200 : search 174 [2015584, 4296674] 9 2085698 1 3 5 9 [1, 2] = [] := by
  decide +kernel
