import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_27_0_0 : cell 27 0 0 = true := by decide +kernel
theorem c_27_0_1 : cell 27 0 8 = true := by decide +kernel
theorem c_27_0_2 : cell 27 0 16 = true := by decide +kernel
theorem c_27_0_3 : cell 27 0 24 = true := by decide +kernel
theorem c_27_0_4 : cell 27 0 32 = true := by decide +kernel
theorem c_27_0_5 : cell 27 0 40 = true := by decide +kernel

end RefOK
