import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert1764 : Cert := (node 21079679247 (node 229011354359 (node 2487998029318 (node 27029813483332 (node 293654097927069 (node 3190282066967876 (node 34659484538658034 stop stop) (skip stop)) (skip (node 339747620925528 stop (skip stop)))) (skip (node 31272558053331 stop (skip (skip (skip stop)))))) (skip (node 2878527550935 (node 36181266578174 stop stop) (skip (skip (skip (node 3651771292299 stop (skip stop)))))))) (skip (node 264958205445 (node 3330356681897 stop (skip stop)) (skip (skip (skip (node 336132536924 stop (skip (node 371421865305 stop (skip stop)))))))))) (skip (node 24388458819 (node 306547467185 stop (skip (skip (skip stop)))) (skip (skip (skip (node 30939802451 stop (skip (node 34188059400 stop (skip (skip (skip (node 40639519204 stop stop)))))))))))))
theorem rough1764 : Cover 1764 [1,2,4,3,6,12,9,18,36,7,14,28,21,42,84,63,126,252,49,98,196,147,294,588,441,882,1764] → Big [1,2,4,3,6,12,9,18,36,7,14,28,21,42,84,63,126,252,49,98,196,147,294,588,441,882,1764] 1940309372 → Goal 1764 11 :=
 accept _ _ _ cert1764 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
