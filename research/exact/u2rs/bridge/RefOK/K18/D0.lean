import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_18_0_0 : cell 18 0 0 = true := by decide +kernel
theorem c_18_0_1 : cell 18 0 8 = true := by decide +kernel
theorem c_18_0_2 : cell 18 0 16 = true := by decide +kernel
theorem c_18_0_3 : cell 18 0 24 = true := by decide +kernel
theorem c_18_0_4 : cell 18 0 32 = true := by decide +kernel
theorem c_18_0_5 : cell 18 0 40 = true := by decide +kernel

end RefOK
