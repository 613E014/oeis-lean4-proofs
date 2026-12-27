import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert2646 : Cert := (node 31548275071 (node 342743033090 (node 3723588261714 (node 40453366528768 (node 439488672884992 (node 4774640781919958 (node 51872086820173707 stop stop) (skip stop)) (skip (node 508473173337010 stop (skip stop)))) (skip (node 46803144017390 stop (skip (skip stop))))) (skip (node 4308062656553 (node 54149616654387 stop stop) (skip (skip (skip (node 5465314907100 stop stop))))))) (skip (node 396541818770 (node 4984279288782 stop (skip stop)) (skip (skip (skip (node 503062765374 stop (skip (node 555877489250 stop (skip stop)))))))))) (skip (node 36500261618 (node 458785150535 stop (skip (skip (skip stop)))) (skip (skip (skip (node 46305135240 stop (skip (node 51166542404 stop (skip (skip (skip stop))))))))))))
theorem rough2646 : Cover 2646 [1,2,3,6,9,18,27,54,7,14,21,42,63,126,189,378,49,98,147,294,441,882,1323,2646] → Big [1,2,3,6,9,18,27,54,7,14,21,42,63,126,189,378,49,98,147,294,441,882,1323,2646] 2903906320 → Goal 2646 11 :=
 accept _ _ _ cert2646 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
