import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_4139 : search 177 [2015584, 2353754] 6 8426 8 20 5 9 [8, 13] = [] := by
  decide +kernel
