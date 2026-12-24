import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_16_5_0 : cell 16 5 0 = true := by decide +kernel
theorem c_16_5_1 : cell 16 5 8 = true := by decide +kernel
theorem c_16_5_2 : cell 16 5 16 = true := by decide +kernel
theorem c_16_5_3 : cell 16 5 24 = true := by decide +kernel
theorem c_16_5_4 : cell 16 5 32 = true := by decide +kernel
theorem c_16_5_5 : cell 16 5 40 = true := by decide +kernel

end RefOK
