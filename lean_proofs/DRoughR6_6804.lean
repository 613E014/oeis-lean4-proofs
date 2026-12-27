import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert6804 : Cert := (node 80620776641 (node 875870691942 (node 9515530623310 (node 103377500670088 (node 1123101597572973 (node 12201467343424890 stop (skip stop)) (skip (node 1299389651043940 stop stop))) (skip (node 119604187912993 stop (skip stop)))) (skip (node 11009139371576 stop (skip (skip (skip stop)))))) (skip (node 1013352055790 (node 12737192963872 stop stop) (skip (skip (skip (node 1285563497603 stop (skip stop)))))))) (skip (node 93275446364 (node 1172413232244 stop (skip (skip stop))) (skip (skip (skip (node 118331539748 stop (skip (node 130754736270 stop (skip (skip stop)))))))))))
theorem rough6804 : Cover 6804 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804] → Big [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324,243,486,972,7,14,28,21,42,84,63,126,252,189,378,756,567,1134,2268,1701,3402,6804] 7420855254 → Goal 6804 11 :=
 accept _ _ _ cert6804 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
