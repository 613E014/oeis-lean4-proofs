import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert324 : Cert := (node 3946085510 (node 42870594779 (node 465749637718 (node 5059942045412 (node 54971623012678 (node 597216195270059 (node 6488205447574055 (node 70488393086683817 (node 765791650725336286 stop stop) (skip stop)) (skip (node 7506628991218103 stop stop))) (skip (node 690958454022972 stop (skip (skip stop))))) (skip (node 63600263945953 stop (skip (skip (skip (node 80684868895902 stop stop))))))) (skip (node 5854177701197 (node 73583302662575 stop (skip stop)) (skip (skip (skip (node 7426754717807 stop (skip (node 8206462592672 stop stop))))))))) (skip (node 538856200130 (node 6773080847489 stop (skip (skip stop))) (skip (skip (skip (node 683606311731 stop (skip (node 755375643669 stop (skip (skip stop))))))))))) (skip (node 49599793385 (node 623437960878 (node 7836219962583 stop stop) (skip (skip (skip (node 790908826745 stop stop))))) (skip (skip (skip (node 62923525442 stop (skip (node 69529636747 stop (skip (skip (skip (node 82650231029 stop (skip (skip stop))))))))))))))) (skip (node 4565484266 (node 57385243103 (node 721296128533 stop (skip stop)) (skip (skip (skip (node 72800339637 stop (skip (node 80443381621 stop (skip stop)))))))) (skip (skip (skip (node 5791886332 stop (skip (node 6399955341 stop (skip (skip (skip (node 7607659299 stop (skip (skip (skip (skip (skip (node 9401774607 stop stop)))))))))))))))))))
theorem rough324 : Cover 324 [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] → Big [1,2,4,3,6,12,9,18,36,27,54,108,81,162,324] 363223112 → Goal 324 11 :=
 accept _ _ _ cert324 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
