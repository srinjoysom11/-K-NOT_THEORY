import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_34_5_0 : cell 34 5 0 = true := by decide +kernel
theorem c_34_5_1 : cell 34 5 8 = true := by decide +kernel
theorem c_34_5_2 : cell 34 5 16 = true := by decide +kernel
theorem c_34_5_3 : cell 34 5 24 = true := by decide +kernel
theorem c_34_5_4 : cell 34 5 32 = true := by decide +kernel
theorem c_34_5_5 : cell 34 5 40 = true := by decide +kernel

end RefOK
