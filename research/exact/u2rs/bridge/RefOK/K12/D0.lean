import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_12_0_0 : cell 12 0 0 = true := by decide +kernel
theorem c_12_0_1 : cell 12 0 8 = true := by decide +kernel
theorem c_12_0_2 : cell 12 0 16 = true := by decide +kernel
theorem c_12_0_3 : cell 12 0 24 = true := by decide +kernel
theorem c_12_0_4 : cell 12 0 32 = true := by decide +kernel
theorem c_12_0_5 : cell 12 0 40 = true := by decide +kernel

end RefOK
