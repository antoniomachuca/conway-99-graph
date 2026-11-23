import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_6856 : search 174 [2015584, 3706994] 9 2675378 1 3 5 9 [1, 2] = [] := by
  decide +kernel
