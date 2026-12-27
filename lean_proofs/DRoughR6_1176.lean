import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1176 : Cert := (node 13371748972 (node 145271771280 (node 1578244369900 stop stop) (skip stop)) (skip (node 15470650446 stop (skip stop))))
theorem rough1176 : Cover 1176 [1,2,4,8,3,6,12,24,7,14,28,56,21,42,84,168,49,98,196,392,147,294,588,1176] → Big [1,2,4,8,3,6,12,24,7,14,28,56,21,42,84,168,49,98,196,392,147,294,588,1176] 1230821852 → Goal 1176 11 :=
 accept _ _ _ cert1176 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
