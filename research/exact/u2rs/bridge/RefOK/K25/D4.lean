import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_25_4_0 : cell 25 4 0 = true := by decide +kernel
theorem c_25_4_1 : cell 25 4 8 = true := by decide +kernel
theorem c_25_4_2 : cell 25 4 16 = true := by decide +kernel
theorem c_25_4_3 : cell 25 4 24 = true := by decide +kernel
theorem c_25_4_4 : cell 25 4 32 = true := by decide +kernel
theorem c_25_4_5 : cell 25 4 40 = true := by decide +kernel

end RefOK
