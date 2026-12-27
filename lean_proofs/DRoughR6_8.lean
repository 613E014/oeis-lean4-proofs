import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert8 : Cert := (node 97305353 (node 1057133291 (node 11484782282 (node 124771611280 (node 1355528959900 (node 14726577161878 (node 159990735218776 (node 1738152394441409 (node 18883429357150967 stop stop) (skip stop)) (skip (node 185103739550759 stop stop))) (skip (node 17038139738022 stop (skip (skip stop))))) (skip (node 1568300059398 stop (skip (skip (skip stop)))))) (skip (node 144356432928 (node 1814468852434 stop stop) (skip (skip (skip (node 183134143515 stop (skip (node 202360728919 stop stop))))))))) (skip (node 13287495337 (node 167015393266 stop (skip (skip stop))) (skip (skip (skip (node 16856845440 stop (skip (node 18626584125 stop (skip (skip stop))))))))))) (skip (node 1223066605 (node 15373171907 stop (skip (skip (skip (node 19502786355 stop stop))))) (skip (skip (skip (node 1551612564 stop (skip (node 1714510705 stop (skip (skip (skip (node 2038047550 stop (skip (skip stop))))))))))))))) (skip (node 112578923 (node 1415045697 (node 17786227395 stop (skip stop)) (skip (skip (skip (node 1795161993 stop (skip (node 1983629499 stop stop))))))) (skip (skip (skip (node 142820408 stop (skip (node 157814601 stop (skip (skip (skip (node 187595015 stop (skip (skip (skip (skip (skip (node 231835572 stop (skip (node 246485392 stop (skip (skip (skip (skip (skip (node 290187837 stop stop)))))))))))))))))))))))))))
theorem rough8 : Cover 8 [1,2,4,8] → Big [1,2,4,8] 8956611 → Goal 8 11 :=
 accept _ _ _ cert8 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
