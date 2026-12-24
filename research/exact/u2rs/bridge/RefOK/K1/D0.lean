import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_1_0_0 : cell 1 0 0 = true := by decide +kernel
theorem c_1_0_1 : cell 1 0 8 = true := by decide +kernel
theorem c_1_0_2 : cell 1 0 16 = true := by decide +kernel
theorem c_1_0_3 : cell 1 0 24 = true := by decide +kernel
theorem c_1_0_4 : cell 1 0 32 = true := by decide +kernel
theorem c_1_0_5 : cell 1 0 40 = true := by decide +kernel

end RefOK
