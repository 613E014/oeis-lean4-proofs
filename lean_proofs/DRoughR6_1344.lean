import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1344 : Cert := (node 15702949164 (node 170598120272 (node 1853391890678 (node 20135400641888 (node 218752634587728 stop stop) (skip (node 23295961175937 stop stop))) (skip (node 2144310227391 stop (skip stop)))) (skip (node 197376116683 stop (skip (skip (skip stop)))))) (skip (node 18167768328 (node 228357331092 stop stop) (skip (skip (skip (node 23048080539 stop (skip stop))))))))
theorem rough1344 : Cover 1344 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344] → Big [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344] 1445400524 → Goal 1344 11 :=
 accept _ _ _ cert1344 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
