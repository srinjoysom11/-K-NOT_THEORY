import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_16_3_0 : cell 16 3 0 = true := by decide +kernel
theorem c_16_3_1 : cell 16 3 8 = true := by decide +kernel
theorem c_16_3_2 : cell 16 3 16 = true := by decide +kernel
theorem c_16_3_3 : cell 16 3 24 = true := by decide +kernel
theorem c_16_3_4 : cell 16 3 32 = true := by decide +kernel
theorem c_16_3_5 : cell 16 3 40 = true := by decide +kernel

end RefOK
