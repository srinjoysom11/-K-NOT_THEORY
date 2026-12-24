import RefOK.Core

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RefOK
theorem c_41_2_0 : cell 41 2 0 = true := by decide +kernel
theorem c_41_2_1 : cell 41 2 8 = true := by decide +kernel
theorem c_41_2_2 : cell 41 2 16 = true := by decide +kernel
theorem c_41_2_3 : cell 41 2 24 = true := by decide +kernel
theorem c_41_2_4 : cell 41 2 32 = true := by decide +kernel
theorem c_41_2_5 : cell 41 2 40 = true := by decide +kernel

end RefOK
