import fhook,sys
from fractions import Fraction as F
# units: load 1/6 per straight vertex; hook adds (1/4)*(1/6)=1/24
fhook.run(int(sys.argv[1]),[F(1,3),F(2,5),F(1,2),F(6,11),F(3,5),F(2,3),F(3,4),F(1)],[F(1,6)])
