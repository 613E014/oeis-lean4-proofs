import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2304 : Cert := (node 26136361072 (node 283947558071 (node 3084829426417 stop stop) (skip stop)) (skip (node 30238864557 stop (skip stop))))
theorem rough2304 : Cover 2304 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] → Big [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,9,18,36,72,144,288,576,1152,2304] 2405758918 → Goal 2304 11 :=
 accept _ _ _ cert2304 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
