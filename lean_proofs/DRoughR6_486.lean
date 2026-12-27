import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert486 : Cert := (node 5902243341 (node 64122452977 (node 696631558241 (node 7568262058077 (node 82222216180321 (node 893268861691762 (node 9704545758267599 (node 105430976510191480 stop (skip stop)) (skip (node 11227823336397634 stop stop))) (skip (node 1033481135625097 stop (skip stop)))) (skip (node 95128256447578 stop (skip (skip (skip stop)))))) (skip (node 8756217083036 (node 110060098050748 stop stop) (skip (skip (skip (node 11108353700689 stop (skip stop)))))))) (skip (node 805978585842 (node 10130639903439 stop (skip (skip stop))) (skip (skip (skip (node 1022484381304 stop (skip (node 1129831285075 stop (skip (skip stop))))))))))) (skip (node 74187457286 (node 932489309665 stop (skip (skip (skip (node 1182979016582 stop stop))))) (skip (skip (skip (node 94116044391 stop (skip (node 103996944428 stop (skip (skip (skip (node 123621694077 stop (skip stop)))))))))))))) (skip (node 6828691128 (node 85832318681 (node 1078857835567 stop (skip stop)) (skip (skip (skip (node 108889003758 stop (skip (node 120320862886 stop stop))))))) (skip (skip (skip (node 8663046570 stop (skip (node 9572548214 stop (skip (skip (skip (node 11378936500 stop (skip (skip (skip (skip (skip stop))))))))))))))))))
theorem rough486 : Cover 486 [1,2,3,6,9,18,27,54,81,162,243,486] → Big [1,2,3,6,9,18,27,54,81,162,243,486] 543280471 → Goal 486 11 :=
 accept _ _ _ cert486 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
