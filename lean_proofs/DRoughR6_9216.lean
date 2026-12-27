import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert9216 : Cert := stop
theorem rough9216 : Cover 9216 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] → Big [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072,9,18,36,72,144,288,576,1152,2304,4608,9216] 9283434585 → Goal 9216 11 :=
 accept _ _ _ cert9216 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
