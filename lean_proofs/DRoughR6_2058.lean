import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2058 : Cert := (node 23330979518 (node 253469664093 (node 2753715100810 stop stop) (skip stop)) (skip (node 26993135261 stop (skip stop))))
theorem rough2058 : Cover 2058 [1,2,3,6,7,14,21,42,49,98,147,294,343,686,1029,2058] → Big [1,2,3,6,7,14,21,42,49,98,147,294,343,686,1029,2058] 2147533541 → Goal 2058 11 :=
 accept _ _ _ cert2058 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
