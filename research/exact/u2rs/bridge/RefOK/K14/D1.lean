import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_14_1_0 : cell 14 1 0 = true := by decide +kernel
theorem c_14_1_1 : cell 14 1 8 = true := by decide +kernel
theorem c_14_1_2 : cell 14 1 16 = true := by decide +kernel
theorem c_14_1_3 : cell 14 1 24 = true := by decide +kernel
theorem c_14_1_4 : cell 14 1 32 = true := by decide +kernel
theorem c_14_1_5 : cell 14 1 40 = true := by decide +kernel

end RefOK
