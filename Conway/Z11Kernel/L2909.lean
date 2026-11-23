import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_2909 : search 175 [2015584, 5483594] 8 618842 2 6 5 9 [2, 4] = [] := by
  decide +kernel
