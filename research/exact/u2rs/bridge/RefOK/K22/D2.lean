import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_22_2_0 : cell 22 2 0 = true := by decide +kernel
theorem c_22_2_1 : cell 22 2 8 = true := by decide +kernel
theorem c_22_2_2 : cell 22 2 16 = true := by decide +kernel
theorem c_22_2_3 : cell 22 2 24 = true := by decide +kernel
theorem c_22_2_4 : cell 22 2 32 = true := by decide +kernel
theorem c_22_2_5 : cell 22 2 40 = true := by decide +kernel

end RefOK
