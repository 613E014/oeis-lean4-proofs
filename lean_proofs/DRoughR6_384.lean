import DigProdCoreR6
namespace DigProd
open Cert
set_option maxRecDepth 12000
set_option maxHeartbeats 80000000
def cert384 : Cert := (node 4682602382 (node 50872174138 (node 552679448392 (node 6004354597581 (node 65231797994988 (node 708683572981046 (node 7699196129037711 (node 83644694604731116 (node 908722783295713832 stop stop) (skip stop)) (skip (node 8907703268384985 stop stop))) (skip (node 819922349488585 stop (skip (skip stop))))) (skip (node 75470931050981 stop (skip (skip (skip (node 95744290974558 stop stop))))))) (skip (node 6946830315400 (node 87317253376014 stop (skip stop)) (skip (skip (skip (node 8812920866436 stop (skip (node 9738157266616 stop stop))))))))) (skip (node 639430980364 (node 8037242079333 stop (skip (skip stop))) (skip (skip (skip (node 811197967079 stop (skip (node 896362681283 stop (skip (skip (skip stop)))))))))))) (skip (node 58857343578 (node 739799498319 (node 9298810725083 stop stop) (skip (skip (skip (node 938527952995 stop stop))))) (skip (skip (skip (node 74667882734 stop (skip (node 82506991251 stop (skip (skip (skip (node 98076477995 stop (skip (skip stop))))))))))))))) (skip (node 5417608779 (node 68095908058 (node 855922397384 stop (skip stop)) (skip (skip (skip (node 86388154280 stop (skip (node 95457731335 stop (skip stop)))))))) (skip (skip (skip (node 6872912578 stop (skip (node 7594474588 stop (skip (skip (skip (node 9027590371 stop (skip (skip (skip (skip (skip (node 11156568214 stop stop)))))))))))))))))))
theorem rough384 : Cover 384 [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] → Big [1,2,4,8,16,32,64,128,3,6,12,24,48,96,192,384] 431016866 → Goal 384 11 :=
 accept _ _ _ cert384 (by decide) (by decide +kernel) (by decide +kernel)
end DigProd
