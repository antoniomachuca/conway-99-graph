import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_1445 : search 179 [345264, 3694084] 4 512 7 19 5 9 [8, 5] = [] := by
  decide +kernel
