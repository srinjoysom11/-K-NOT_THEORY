import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_24_5_0 : cell 24 5 0 = true := by decide +kernel
theorem c_24_5_1 : cell 24 5 8 = true := by decide +kernel
theorem c_24_5_2 : cell 24 5 16 = true := by decide +kernel
theorem c_24_5_3 : cell 24 5 24 = true := by decide +kernel
theorem c_24_5_4 : cell 24 5 32 = true := by decide +kernel
theorem c_24_5_5 : cell 24 5 40 = true := by decide +kernel

end RefOK
