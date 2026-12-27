import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1536 : Cert := (node 16967314853 stop stop)
theorem rough1536 : Cover 1536 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536] → Big [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536] 1561780881 → Goal 1536 11 :=
 accept _ _ _ cert1536 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
