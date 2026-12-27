import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2352 : Cert := (node 27270799505 (node 296272189719 (node 3218725229698 (node 34968493378059 (node 379900563691821 stop stop) (skip stop)) (skip (node 3723953613868 stop stop))) (skip (node 342776662454 stop (skip (skip stop))))) (skip (node 31551370534 stop (skip (skip (skip (node 40026849530 stop stop)))))))
theorem rough2352 : Cover 2352 [1,2,4,8,16,3,6,12,24,48,7,14,28,56,112,21,42,84,168,336,49,98,196,392,784,147,294,588,1176,2352] → Big [1,2,4,8,16,3,6,12,24,48,7,14,28,56,112,21,42,84,168,336,49,98,196,392,784,147,294,588,1176,2352] 2510179934 → Goal 2352 11 :=
 accept _ _ _ cert2352 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
