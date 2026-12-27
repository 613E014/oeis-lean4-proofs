import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert4608 : Cert := (node 52994704960 (node 575738796331 (node 6254873234048 (node 67953452891016 stop stop) (skip stop)) (skip (node 666109847296 stop (skip stop)))) (skip (node 61313038227 stop (skip (skip stop)))))
theorem rough4608 : Cover 4608 [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] → Big [1,2,4,8,16,32,64,128,256,512,3,6,12,24,48,96,192,384,768,1536,9,18,36,72,144,288,576,1152,2304,4608] 4877973782 → Goal 4608 11 :=
 accept _ _ _ cert4608 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
