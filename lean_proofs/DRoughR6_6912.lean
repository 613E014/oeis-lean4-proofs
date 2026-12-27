import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert6912 : Cert := (node 77248099116 (node 839229648273 stop stop) (skip stop))
theorem rough6912 : Cover 6912 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] → Big [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304,27,54,108,216,432,864,1728,3456,6912] 7110412304 → Goal 6912 11 :=
 accept _ _ _ cert6912 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
