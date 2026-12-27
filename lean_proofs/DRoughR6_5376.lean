import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert5376 : Cert := (node 65191081704 (node 708241227876 (node 7694390455744 (node 83592485378173 (node 908155578000796 (node 9866276258240204 (node 107188029850793911 (node 1164499497335580186 stop stop) (skip (node 124012838201720227 stop stop))) (skip (node 11414939923513798 stop (skip stop)))) (skip (node 1050704550810141 stop (skip (skip (skip stop)))))) (skip (node 96713610451776 (node 1215628775328815 stop stop) (skip (skip (skip (node 122693279801198 stop (skip stop)))))))) (skip (node 8902143270824 (node 111894297726683 stop (skip (skip stop))) (skip (skip (skip (node 11293479274069 stop (skip (node 12479140448997 stop (skip stop)))))))))) (skip (node 819410571522 (node 10299471448721 stop (skip (skip (skip stop)))) (skip (skip (skip (node 1039524530768 stop (skip (node 1148660417647 stop (skip (skip (skip (node 1365418450805 stop (skip stop)))))))))))))) (skip (node 75423823712 (node 948029651891 (node 11916131755606 stop (skip stop)) (skip (skip (skip (node 1202693879340 stop (skip (node 1328960320660 stop stop))))))) (skip (skip (skip (node 95684529439 stop (skip (node 105730098996 stop (skip (skip (skip (node 125681903683 stop (skip (skip (skip (skip stop)))))))))))))))))
theorem rough5376 : Cover 5376 [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376] → Big [1,2,4,8,16,32,64,128,256,3,6,12,24,48,96,192,384,768,7,14,28,56,112,224,448,896,1792,21,42,84,168,336,672,1344,2688,5376] 6000606808 → Goal 5376 11 :=
 accept _ _ _ cert5376 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
