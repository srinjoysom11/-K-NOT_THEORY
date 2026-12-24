import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_10_4_0 : cell 10 4 0 = true := by decide +kernel
theorem c_10_4_1 : cell 10 4 8 = true := by decide +kernel
theorem c_10_4_2 : cell 10 4 16 = true := by decide +kernel
theorem c_10_4_3 : cell 10 4 24 = true := by decide +kernel
theorem c_10_4_4 : cell 10 4 32 = true := by decide +kernel
theorem c_10_4_5 : cell 10 4 40 = true := by decide +kernel

end RefOK
