import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert9408 : Cert := stop
theorem rough9408 : Cover 9408 [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408] → Big [1,2,4,8,16,32,64,3,6,12,24,48,96,192,7,14,28,56,112,224,448,21,42,84,168,336,672,1344,49,98,196,392,784,1568,3136,147,294,588,1176,2352,4704,9408] 9477128650 → Goal 9408 11 :=
 accept _ _ _ cert9408 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
