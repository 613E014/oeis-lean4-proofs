import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert3072 : Cert := stop
theorem rough3072 : Cover 3072 [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072] → Big [1,2,4,8,16,32,64,128,256,512,1024,3,6,12,24,48,96,192,384,768,1536,3072] 3105312500 → Goal 3072 11 :=
 accept _ _ _ cert3072 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
