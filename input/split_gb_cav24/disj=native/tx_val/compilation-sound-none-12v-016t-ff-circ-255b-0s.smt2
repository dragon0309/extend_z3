; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-12v-016t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/0/1/0 other 56/0/56/0; selectors 12
; field elements are Int constants in [0, p) with p = 52435875175126190479447740508185965837690552500527637822603658699938581184513
(set-info :smt-lib-version 2.6)
(set-logic ALL)
(declare-datatype Poly
  (par (T)
    ((PConst (const_c T))
     (PVar   (var_name String))
     (PNeg   (neg_p (Poly T)))
     (PAdd   (add_l (Poly T)) (add_r (Poly T)))
     (PSub   (sub_l (Poly T)) (sub_r (Poly T)))
     (PMul   (mul_l (Poly T)) (mul_r (Poly T)))
     (PPow   (pow_base (Poly T)) (pow_k Int)))))
(declare-fun eqP ((Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP1 ((Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP2 ((Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP3 ((Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun eqmodP4 ((Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int) (Poly Int)) Bool)
(declare-fun j () Bool)
(declare-fun b () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun a () Bool)
(declare-fun l () Bool)
(declare-fun e () Bool)
(declare-fun f () Bool)
(declare-fun i () Bool)
(declare-fun k () Bool)
(declare-fun g () Bool)
(declare-fun h () Bool)
(declare-fun return_n10 () Int)
(declare-fun is_zero_n18 () Int)
(declare-fun mul_n26 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n24 () Int)
(declare-fun is_zero_inv_n27 () Int)
(declare-fun k_n3 () Int)
(declare-fun mul_n25 () Int)
(declare-fun j_n5 () Int)
(declare-fun c_n8 () Int)
(declare-fun i_n7 () Int)
(declare-fun mul_n23 () Int)
(declare-fun is_zero_n22 () Int)
(declare-fun mul_n19 () Int)
(declare-fun d_n6 () Int)
(declare-fun h_n9 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n20 () Int)
(declare-fun g_n0 () Int)
(declare-fun mul_n16 () Int)
(declare-fun is_zero_inv_n21 () Int)
(declare-fun l_n1 () Int)
(declare-fun a_n12 () Int)
(declare-fun is_zero_inv_n17 () Int)
(declare-fun e_n4 () Int)
(declare-fun f_n2 () Int)
(declare-fun b_n11 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(define-fun let0 () Bool j)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool b)
(define-fun let3 () Bool (=> let2 let1))
(define-fun let4 () Bool (not let3))
(define-fun let5 () Bool d)
(define-fun let6 () Bool c)
(define-fun let7 () Bool a)
(define-fun let8 () Bool (ite let5 let7 let6))
(define-fun let9 () Bool (ite let8 let2 let5))
(define-fun let10 () Bool l)
(define-fun let11 () Bool e)
(define-fun let12 () Bool f)
(define-fun let13 () Bool (=> let12 let11))
(define-fun let14 () Bool (or let13 let3 let7 let10 let9))
(define-fun let15 () Bool (not let14))
(define-fun let16 () Bool i)
(define-fun let17 () Bool k)
(define-fun let18 () Bool g)
(define-fun let19 () Bool h)
(define-fun let20 () Bool (= let19 let9))
(define-fun let21 () Bool (ite let19 let16 let20))
(define-fun let22 () Bool (or let13 let21 let18 let8 let0))
(define-fun let23 () Bool (=> let22 let17))
(define-fun let24 () Bool (=> let23 let16))
(define-fun let25 () Bool (=> let6 let1))
(define-fun let26 () Bool (or let25 let17))
(define-fun let27 () Bool (or let26 let24 let15 let4))
(define-fun let28 () Int return_n10)
(define-fun let29 () Int 1)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (= let30 let27))
(define-fun let32 () Int 0)
(define-fun let33 () Bool (= (mod (- let32 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (or let30 let33))
(define-fun let35 () Bool (and let34 let31))
(define-fun let36 () Int 2)
(define-fun let37 () Int is_zero_n18)
(define-fun let38 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let39 () Int mul_n26)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int mul_n13)
(define-fun let42 () Int mul_n24)
(define-fun let43 () Int (* let42 let38))
(define-fun let44 () Int (+ let43 let41 let40 let37 let36))
(define-fun let45 () Int (* let28 let38))
(define-fun let46 () Int (+ let45 let29))
(define-fun let47 () Int (* let46 let44))
(define-fun let48 () Bool (= (mod (- let47 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int is_zero_inv_n27)
(define-fun let50 () Int (* let49 let44))
(define-fun let51 () Bool (= (mod (- let50 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int k_n3)
(define-fun let53 () Int (* let52 let38))
(define-fun let54 () Int (+ let53 let29))
(define-fun let55 () Int mul_n25)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Bool (= (mod (- let56 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int j_n5)
(define-fun let59 () Int c_n8)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Bool (= (mod (- let60 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int i_n7)
(define-fun let63 () Int (* let62 let38))
(define-fun let64 () Int (+ let63 let29))
(define-fun let65 () Int mul_n23)
(define-fun let66 () Int (* let65 let38))
(define-fun let67 () Int (+ let66 let29))
(define-fun let68 () Int (* let67 let64))
(define-fun let69 () Bool (= (mod (- let68 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int is_zero_n22)
(define-fun let71 () Int (* let70 let38))
(define-fun let72 () Int (+ let71 let29))
(define-fun let73 () Int (* let72 let54))
(define-fun let74 () Bool (= (mod (- let73 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int mul_n19)
(define-fun let76 () Int d_n6)
(define-fun let77 () Int (* let76 let38))
(define-fun let78 () Int h_n9)
(define-fun let79 () Int (* let78 let38))
(define-fun let80 () Int mul_n15)
(define-fun let81 () Int (* let80 let38))
(define-fun let82 () Int mul_n14)
(define-fun let83 () Int mul_n20)
(define-fun let84 () Int g_n0)
(define-fun let85 () Int mul_n16)
(define-fun let86 () Int (* let85 let38))
(define-fun let87 () Int (+ let86 let84 let83 let82 let59 let58 let81 let79 let77 let75 let36))
(define-fun let88 () Int (* let70 let87))
(define-fun let89 () Bool (= (mod (- let88 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int is_zero_inv_n21)
(define-fun let91 () Int (* let90 let87))
(define-fun let92 () Bool (= (mod (- let91 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let75 let38))
(define-fun let94 () Int (+ let80 let62 let78 let76 let93 let38))
(define-fun let95 () Int (* let78 let94))
(define-fun let96 () Bool (= (mod (- let95 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (+ let76 let80))
(define-fun let98 () Int (* let78 let36))
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Bool (= (mod (- let99 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int l_n1)
(define-fun let102 () Int a_n12)
(define-fun let103 () Int (* let41 let38))
(define-fun let104 () Int (+ let86 let103 let80 let102 let101 let76 let36))
(define-fun let105 () Int (* let37 let104))
(define-fun let106 () Bool (= (mod (- let105 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let37 let38))
(define-fun let108 () Int (+ let107 let29))
(define-fun let109 () Int is_zero_inv_n17)
(define-fun let110 () Int (* let109 let104))
(define-fun let111 () Bool (= (mod (- let110 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int e_n4)
(define-fun let113 () Int (* let112 let38))
(define-fun let114 () Int (+ let113 let29))
(define-fun let115 () Int f_n2)
(define-fun let116 () Int (* let115 let114))
(define-fun let117 () Bool (= (mod (- let116 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int b_n11)
(define-fun let119 () Int (+ let77 let118))
(define-fun let120 () Int (+ let59 let82))
(define-fun let121 () Int (* let120 let119))
(define-fun let122 () Bool (= (mod (- let121 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let59 let38))
(define-fun let124 () Int (+ let102 let123))
(define-fun let125 () Int (* let76 let124))
(define-fun let126 () Bool (= (mod (- let125 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let118 let58))
(define-fun let128 () Bool (= (mod (- let127 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Bool (and let128 let126 let122 let117 let111 let106 let100 let96 let92 let89 let74 let69 let61 let57 let51 let48))
(define-fun let130 () Int (ite let2 let29 let32))
(define-fun let131 () Bool (= (mod (- let118 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (ite let6 let29 let32))
(define-fun let133 () Bool (= (mod (- let59 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (ite let7 let29 let32))
(define-fun let135 () Bool (= (mod (- let102 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (ite let16 let29 let32))
(define-fun let137 () Bool (= (mod (- let62 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (ite let12 let29 let32))
(define-fun let139 () Bool (= (mod (- let115 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (ite let19 let29 let32))
(define-fun let141 () Bool (= (mod (- let78 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (ite let18 let29 let32))
(define-fun let143 () Bool (= (mod (- let84 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (ite let0 let29 let32))
(define-fun let145 () Bool (= (mod (- let58 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (ite let10 let29 let32))
(define-fun let147 () Bool (= (mod (- let101 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (ite let11 let29 let32))
(define-fun let149 () Bool (= (mod (- let112 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (ite let17 let29 let32))
(define-fun let151 () Bool (= (mod (- let52 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (ite let5 let29 let32))
(define-fun let153 () Bool (= (mod (- let76 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Bool (and let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131))
(define-fun let155 () Bool (and let154 let129))
(define-fun let156 () Bool (=> let155 let35))
(define-fun let157 () Bool (not let156))
(define-fun let76!p () (Poly Int) (PConst d_n6))
(define-fun let29!p () (Poly Int) (PConst 1))
(define-fun let32!p () (Poly Int) (PConst 0))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_1) let29!p) (PMul (PSub (PConst 1) (PConst sel_1)) let32!p)))
(define-fun let52!p () (Poly Int) (PConst k_n3))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_2) let29!p) (PMul (PSub (PConst 1) (PConst sel_2)) let32!p)))
(define-fun let112!p () (Poly Int) (PConst e_n4))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_3) let29!p) (PMul (PSub (PConst 1) (PConst sel_3)) let32!p)))
(define-fun let101!p () (Poly Int) (PConst l_n1))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_4) let29!p) (PMul (PSub (PConst 1) (PConst sel_4)) let32!p)))
(define-fun let58!p () (Poly Int) (PConst j_n5))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_5) let29!p) (PMul (PSub (PConst 1) (PConst sel_5)) let32!p)))
(define-fun let84!p () (Poly Int) (PConst g_n0))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_6) let29!p) (PMul (PSub (PConst 1) (PConst sel_6)) let32!p)))
(define-fun let78!p () (Poly Int) (PConst h_n9))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_7) let29!p) (PMul (PSub (PConst 1) (PConst sel_7)) let32!p)))
(define-fun let115!p () (Poly Int) (PConst f_n2))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_8) let29!p) (PMul (PSub (PConst 1) (PConst sel_8)) let32!p)))
(define-fun let62!p () (Poly Int) (PConst i_n7))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_9) let29!p) (PMul (PSub (PConst 1) (PConst sel_9)) let32!p)))
(define-fun let102!p () (Poly Int) (PConst a_n12))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_10) let29!p) (PMul (PSub (PConst 1) (PConst sel_10)) let32!p)))
(define-fun let59!p () (Poly Int) (PConst c_n8))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_11) let29!p) (PMul (PSub (PConst 1) (PConst sel_11)) let32!p)))
(define-fun let118!p () (Poly Int) (PConst b_n11))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_12) let29!p) (PMul (PSub (PConst 1) (PConst sel_12)) let32!p)))
(define-fun let127!p () (Poly Int) (PMul let118!p let58!p))
(define-fun let41!p () (Poly Int) (PConst mul_n13))
(define-fun let38!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let123!p () (Poly Int) (PMul let59!p let38!p))
(define-fun let124!p () (Poly Int) (PAdd let102!p let123!p))
(define-fun let125!p () (Poly Int) (PMul let76!p let124!p))
(define-fun let82!p () (Poly Int) (PConst mul_n14))
(define-fun let120!p () (Poly Int) (PAdd let59!p let82!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let38!p))
(define-fun let119!p () (Poly Int) (PAdd let77!p let118!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let119!p))
(define-fun let80!p () (Poly Int) (PConst mul_n15))
(define-fun let113!p () (Poly Int) (PMul let112!p let38!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let29!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let114!p))
(define-fun let85!p () (Poly Int) (PConst mul_n16))
(define-fun let109!p () (Poly Int) (PConst is_zero_inv_n17))
(define-fun let86!p () (Poly Int) (PMul let85!p let38!p))
(define-fun let103!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PConst 2))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let86!p let103!p) let80!p) let102!p) let101!p) let76!p) let36!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let104!p))
(define-fun let37!p () (Poly Int) (PConst is_zero_n18))
(define-fun let107!p () (Poly Int) (PMul let37!p let38!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let29!p))
(define-fun let105!p () (Poly Int) (PMul let37!p let104!p))
(define-fun let98!p () (Poly Int) (PMul let78!p let36!p))
(define-fun let97!p () (Poly Int) (PAdd let76!p let80!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let75!p () (Poly Int) (PConst mul_n19))
(define-fun let93!p () (Poly Int) (PMul let75!p let38!p))
(define-fun let94!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let80!p let62!p) let78!p) let76!p) let93!p) let38!p))
(define-fun let95!p () (Poly Int) (PMul let78!p let94!p))
(define-fun let83!p () (Poly Int) (PConst mul_n20))
(define-fun let90!p () (Poly Int) (PConst is_zero_inv_n21))
(define-fun let81!p () (Poly Int) (PMul let80!p let38!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let38!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let86!p let84!p) let83!p) let82!p) let59!p) let58!p) let81!p) let79!p) let77!p) let75!p) let36!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let87!p))
(define-fun let70!p () (Poly Int) (PConst is_zero_n22))
(define-fun let71!p () (Poly Int) (PMul let70!p let38!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let29!p))
(define-fun let88!p () (Poly Int) (PMul let70!p let87!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let38!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let29!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let54!p))
(define-fun let65!p () (Poly Int) (PConst mul_n23))
(define-fun let66!p () (Poly Int) (PMul let65!p let38!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let29!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let38!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let29!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let64!p))
(define-fun let42!p () (Poly Int) (PConst mul_n24))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let55!p () (Poly Int) (PConst mul_n25))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let39!p () (Poly Int) (PConst mul_n26))
(define-fun let49!p () (Poly Int) (PConst is_zero_inv_n27))
(define-fun let43!p () (Poly Int) (PMul let42!p let38!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let44!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let43!p let41!p) let40!p) let37!p) let36!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let44!p))
(define-fun let28!p () (Poly Int) (PConst return_n10))
(define-fun let45!p () (Poly Int) (PMul let28!p let38!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let29!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let44!p))
; native part
(assert (>= return_n10 0)) ; native 0
(assert (< return_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= is_zero_n18 0)) ; native 2
(assert (< is_zero_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n26 0)) ; native 4
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n13 0)) ; native 6
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n24 0)) ; native 8
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= is_zero_inv_n27 0)) ; native 10
(assert (< is_zero_inv_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= k_n3 0)) ; native 12
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n25 0)) ; native 14
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= j_n5 0)) ; native 16
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= c_n8 0)) ; native 18
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= i_n7 0)) ; native 20
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n23 0)) ; native 22
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= is_zero_n22 0)) ; native 24
(assert (< is_zero_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n19 0)) ; native 26
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= d_n6 0)) ; native 28
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= h_n9 0)) ; native 30
(assert (< h_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n15 0)) ; native 32
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n14 0)) ; native 34
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n20 0)) ; native 36
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= g_n0 0)) ; native 38
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n16 0)) ; native 40
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= is_zero_inv_n21 0)) ; native 42
(assert (< is_zero_inv_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= l_n1 0)) ; native 44
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_n12 0)) ; native 46
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_inv_n17 0)) ; native 48
(assert (< is_zero_inv_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= e_n4 0)) ; native 50
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= f_n2 0)) ; native 52
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_n11 0)) ; native 54
(assert (< b_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let153) ; native 56
(assert let151) ; native 57
(assert let149) ; native 58
(assert let147) ; native 59
(assert let145) ; native 60
(assert let143) ; native 61
(assert let141) ; native 62
(assert let139) ; native 63
(assert let137) ; native 64
(assert let135) ; native 65
(assert let133) ; native 66
(assert let131) ; native 67
(assert let128) ; native 68
(assert let126) ; native 69
(assert let122) ; native 70
(assert let117) ; native 71
(assert let111) ; native 72
(assert let106) ; native 73
(assert let100) ; native 74
(assert let96) ; native 75
(assert let92) ; native 76
(assert let89) ; native 77
(assert let74) ; native 78
(assert let69) ; native 79
(assert let61) ; native 80
(assert let57) ; native 81
(assert let51) ; native 82
(assert let48) ; native 83
(assert (not let35)) ; native 84
; selector definitions
(assert (= sel_1 (ite let5 1 0))) ; def sel_1
(assert (= sel_2 (ite let17 1 0))) ; def sel_2
(assert (= sel_3 (ite let11 1 0))) ; def sel_3
(assert (= sel_4 (ite let10 1 0))) ; def sel_4
(assert (= sel_5 (ite let0 1 0))) ; def sel_5
(assert (= sel_6 (ite let18 1 0))) ; def sel_6
(assert (= sel_7 (ite let19 1 0))) ; def sel_7
(assert (= sel_8 (ite let12 1 0))) ; def sel_8
(assert (= sel_9 (ite let16 1 0))) ; def sel_9
(assert (= sel_10 (ite let7 1 0))) ; def sel_10
(assert (= sel_11 (ite let6 1 0))) ; def sel_11
(assert (= sel_12 (ite let2 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let76!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let52!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let112!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let101!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let58!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let84!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let78!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let115!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let62!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let102!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let59!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let118!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let127!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let125!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let121!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let116!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let110!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let105!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let99!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let95!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let91!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let88!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let73!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let68!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let60!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let56!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let50!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let47!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(assert (eqP (PMul (PConst sel_9) (PSub (PConst sel_9) (PConst 1))) (PConst 0))) ; selfact sel_9
(assert (eqP (PMul (PConst sel_10) (PSub (PConst sel_10) (PConst 1))) (PConst 0))) ; selfact sel_10
(assert (eqP (PMul (PConst sel_11) (PSub (PConst sel_11) (PConst 1))) (PConst 0))) ; selfact sel_11
(assert (eqP (PMul (PConst sel_12) (PSub (PConst sel_12) (PConst 1))) (PConst 0))) ; selfact sel_12
(check-sat)
(exit)
