import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_41_0_0 : cell 41 0 0 = true := by decide +kernel
theorem c_41_0_1 : cell 41 0 8 = true := by decide +kernel
theorem c_41_0_2 : cell 41 0 16 = true := by decide +kernel
theorem c_41_0_3 : cell 41 0 24 = true := by decide +kernel
theorem c_41_0_4 : cell 41 0 32 = true := by decide +kernel
theorem c_41_0_5 : cell 41 0 40 = true := by decide +kernel

end RefOK
