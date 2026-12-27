import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert7056 : Cert := (node 79492351444 (node 863611388580 stop (skip stop)) (skip (node 91969897493 stop stop)))
theorem rough7056 : Cover 7056 [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056] → Big [1,2,4,8,16,3,6,12,24,48,9,18,36,72,144,7,14,28,56,112,21,42,84,168,336,63,126,252,504,1008,49,98,196,392,784,147,294,588,1176,2352,441,882,1764,3528,7056] 7316987735 → Goal 7056 11 :=
 accept _ _ _ cert7056 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
