import Conway.Z11Kernel

namespace Matrix99.Z11Kernel

set_option maxHeartbeats 800000000
set_option maxRecDepth 10000
set_option Elab.async false
set_option linter.unusedVariables false
theorem leaf_8160 : search 176 [2015584, 4016954] 7 32618 6 12 5 9 [6, 12] = [] := by
  decide +kernel
