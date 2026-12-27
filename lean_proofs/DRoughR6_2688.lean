import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2688 : Cert := (node 31703399184 (node 344428314104 (node 3741897292082 (node 40652277327762 (node 441649656026166 (node 4798117878990879 stop stop) (skip stop)) (skip (node 47033276922776 stop (skip stop)))) (skip (node 4329245570577 stop (skip (skip stop))))) (skip (node 398491630535 (node 5008787186656 stop stop) (skip (skip (skip (node 505536344836 stop stop))))))) (skip (node 36679734845 (node 461041015228 stop (skip stop)) (skip (skip (skip (node 46532819417 stop (skip (node 51418130313 stop (skip stop))))))))))
theorem rough2688 : Cover 2688 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688] → Big [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384,7,14,28,56,112,224,448,896,21,42,84,168,336,672,1344,2688] 2918184942 → Goal 2688 11 :=
 accept _ _ _ cert2688 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
