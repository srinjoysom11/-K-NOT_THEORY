import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_14_5_0 : cell 14 5 0 = true := by decide +kernel
theorem c_14_5_1 : cell 14 5 8 = true := by decide +kernel
theorem c_14_5_2 : cell 14 5 16 = true := by decide +kernel
theorem c_14_5_3 : cell 14 5 24 = true := by decide +kernel
theorem c_14_5_4 : cell 14 5 32 = true := by decide +kernel
theorem c_14_5_5 : cell 14 5 40 = true := by decide +kernel

end RefOK
