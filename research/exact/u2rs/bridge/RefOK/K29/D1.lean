import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_29_1_0 : cell 29 1 0 = true := by decide +kernel
theorem c_29_1_1 : cell 29 1 8 = true := by decide +kernel
theorem c_29_1_2 : cell 29 1 16 = true := by decide +kernel
theorem c_29_1_3 : cell 29 1 24 = true := by decide +kernel
theorem c_29_1_4 : cell 29 1 32 = true := by decide +kernel
theorem c_29_1_5 : cell 29 1 40 = true := by decide +kernel

end RefOK
