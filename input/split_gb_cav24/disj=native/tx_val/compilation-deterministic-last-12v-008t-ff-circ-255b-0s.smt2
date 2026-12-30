; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-12v-008t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/1/1/1 other 92/0/92/0; selectors 0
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
(declare-fun return_n9_alt () Int)
(declare-fun mul_n19_alt () Int)
(declare-fun i_n7_alt () Int)
(declare-fun is_zero_n18_alt () Int)
(declare-fun mul_n21_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun is_zero_inv_n22_alt () Int)
(declare-fun mul_n20_alt () Int)
(declare-fun a_n12_alt () Int)
(declare-fun b_n0_alt () Int)
(declare-fun d_n6_alt () Int)
(declare-fun e_n4_alt () Int)
(declare-fun g_n11_alt () Int)
(declare-fun f_n2_alt () Int)
(declare-fun k_n3_alt () Int)
(declare-fun is_zero_inv_n17_alt () Int)
(declare-fun c_n8_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun is_zero_n14_alt () Int)
(declare-fun j_n5_alt () Int)
(declare-fun l_n1_alt () Int)
(declare-fun h_n10_alt () Int)
(declare-fun is_zero_inv_n13_alt () Int)
(declare-fun return_n9 () Int)
(declare-fun mul_n19 () Int)
(declare-fun i_n7 () Int)
(declare-fun is_zero_n18 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n16 () Int)
(declare-fun is_zero_inv_n22 () Int)
(declare-fun mul_n20 () Int)
(declare-fun a_n12 () Int)
(declare-fun b_n0 () Int)
(declare-fun d_n6 () Int)
(declare-fun e_n4 () Int)
(declare-fun g_n11 () Int)
(declare-fun f_n2 () Int)
(declare-fun k_n3 () Int)
(declare-fun is_zero_inv_n17 () Int)
(declare-fun c_n8 () Int)
(declare-fun mul_n15 () Int)
(declare-fun is_zero_n14 () Int)
(declare-fun j_n5 () Int)
(declare-fun l_n1 () Int)
(declare-fun h_n10 () Int)
(declare-fun is_zero_inv_n13 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n9_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int 2)
(define-fun let6 () Int mul_n19_alt)
(define-fun let7 () Int i_n7_alt)
(define-fun let8 () Int (* let7 let1))
(define-fun let9 () Int is_zero_n18_alt)
(define-fun let10 () Int (* let9 let1))
(define-fun let11 () Int mul_n21_alt)
(define-fun let12 () Int (* let11 let1))
(define-fun let13 () Int mul_n16_alt)
(define-fun let14 () Int (+ let13 let12 let10 let8 let6 let5))
(define-fun let15 () Int is_zero_inv_n22_alt)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Bool (= (mod (- let16 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int mul_n20_alt)
(define-fun let19 () Int (* let18 let1))
(define-fun let20 () Int (+ let19 let8 let0))
(define-fun let21 () Int a_n12_alt)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Bool (= (mod (- let22 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_n0_alt)
(define-fun let25 () Int (* let24 let1))
(define-fun let26 () Int (+ let25 let0))
(define-fun let27 () Int d_n6_alt)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Bool (= (mod (- let28 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let27 let1))
(define-fun let31 () Int (+ let30 let0))
(define-fun let32 () Int e_n4_alt)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int 0)
(define-fun let36 () Int 4)
(define-fun let37 () Int g_n11_alt)
(define-fun let38 () Int (* let37 let1))
(define-fun let39 () Int f_n2_alt)
(define-fun let40 () Int (* let39 let1))
(define-fun let41 () Int k_n3_alt)
(define-fun let42 () Int (* let41 let1))
(define-fun let43 () Int (+ let25 let42 let40 let38 let36))
(define-fun let44 () Int (* let9 let43))
(define-fun let45 () Bool (= (mod (- let44 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (+ let10 let0))
(define-fun let47 () Int is_zero_inv_n17_alt)
(define-fun let48 () Int (* let47 let43))
(define-fun let49 () Bool (= (mod (- let48 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int c_n8_alt)
(define-fun let51 () Int (* let50 let1))
(define-fun let52 () Int (+ let51 let0))
(define-fun let53 () Int mul_n15_alt)
(define-fun let54 () Int (* let53 let52))
(define-fun let55 () Bool (= (mod (- let54 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int is_zero_n14_alt)
(define-fun let57 () Int (* let56 let1))
(define-fun let58 () Int (+ let57 let0))
(define-fun let59 () Int j_n5_alt)
(define-fun let60 () Int (* let59 let1))
(define-fun let61 () Int (+ let60 let0))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Bool (= (mod (- let62 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int l_n1_alt)
(define-fun let65 () Int h_n10_alt)
(define-fun let66 () Int (+ let59 let39 let65 let7 let64 let41))
(define-fun let67 () Int (* let56 let66))
(define-fun let68 () Bool (= (mod (- let67 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int is_zero_inv_n13_alt)
(define-fun let70 () Int (* let69 let66))
(define-fun let71 () Bool (= (mod (- let70 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Bool (and let71 let68 let63 let55 let49 let45 let34 let29 let23 let17))
(define-fun let73 () Int return_n9)
(define-fun let74 () Int (* let73 let1))
(define-fun let75 () Int (+ let74 let0))
(define-fun let76 () Int mul_n19)
(define-fun let77 () Int i_n7)
(define-fun let78 () Int (* let77 let1))
(define-fun let79 () Int is_zero_n18)
(define-fun let80 () Int (* let79 let1))
(define-fun let81 () Int mul_n21)
(define-fun let82 () Int (* let81 let1))
(define-fun let83 () Int mul_n16)
(define-fun let84 () Int (+ let83 let82 let80 let78 let76 let5))
(define-fun let85 () Int is_zero_inv_n22)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Bool (= (mod (- let86 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int mul_n20)
(define-fun let89 () Int (* let88 let1))
(define-fun let90 () Int (+ let89 let78 let0))
(define-fun let91 () Int a_n12)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Bool (= (mod (- let92 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int b_n0)
(define-fun let95 () Int (* let94 let1))
(define-fun let96 () Int (+ let95 let0))
(define-fun let97 () Int d_n6)
(define-fun let98 () Int (* let97 let96))
(define-fun let99 () Bool (= (mod (- let98 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let97 let1))
(define-fun let101 () Int (+ let100 let0))
(define-fun let102 () Int e_n4)
(define-fun let103 () Int (* let102 let101))
(define-fun let104 () Bool (= (mod (- let103 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int g_n11)
(define-fun let106 () Int (* let105 let1))
(define-fun let107 () Int f_n2)
(define-fun let108 () Int (* let107 let1))
(define-fun let109 () Int k_n3)
(define-fun let110 () Int (* let109 let1))
(define-fun let111 () Int (+ let95 let110 let108 let106 let36))
(define-fun let112 () Int (* let79 let111))
(define-fun let113 () Bool (= (mod (- let112 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (+ let80 let0))
(define-fun let115 () Int is_zero_inv_n17)
(define-fun let116 () Int (* let115 let111))
(define-fun let117 () Bool (= (mod (- let116 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int c_n8)
(define-fun let119 () Int (* let118 let1))
(define-fun let120 () Int (+ let119 let0))
(define-fun let121 () Int mul_n15)
(define-fun let122 () Int (* let121 let120))
(define-fun let123 () Bool (= (mod (- let122 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int is_zero_n14)
(define-fun let125 () Int (* let124 let1))
(define-fun let126 () Int (+ let125 let0))
(define-fun let127 () Int j_n5)
(define-fun let128 () Int (* let127 let1))
(define-fun let129 () Int (+ let128 let0))
(define-fun let130 () Int (* let129 let126))
(define-fun let131 () Bool (= (mod (- let130 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int l_n1)
(define-fun let133 () Int h_n10)
(define-fun let134 () Int (+ let127 let107 let133 let77 let132 let109))
(define-fun let135 () Int (* let124 let134))
(define-fun let136 () Bool (= (mod (- let135 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int is_zero_inv_n13)
(define-fun let138 () Int (* let137 let134))
(define-fun let139 () Bool (= (mod (- let138 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Bool (and let139 let136 let131 let123 let117 let113 let104 let99 let93 let87))
(define-fun let141 () Bool (= (mod (- let73 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Bool (not let141))
(define-fun let143 () Bool (= (mod (- let97 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Bool (= (mod (- let94 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Bool (= (mod (- let102 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Bool (= (mod (- let133 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Bool (= (mod (- let77 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Bool (= (mod (- let109 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Bool (= (mod (- let127 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Bool (= (mod (- let118 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (= (mod (- let105 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Bool (= (mod (- let132 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Bool (= (mod (- let107 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Bool (= (mod (- let91 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Bool (and let154 let153 let152 let151 let150 let149 let148 let147 let146 let145 let144 let143))
(define-fun let156 () Bool (and let155 let142 let140 let72))
(define-fun let91!p () (Poly Int) (PConst a_n12))
(define-fun let21!p () (Poly Int) (PConst a_n12_alt))
(define-fun let107!p () (Poly Int) (PConst f_n2))
(define-fun let39!p () (Poly Int) (PConst f_n2_alt))
(define-fun let132!p () (Poly Int) (PConst l_n1))
(define-fun let64!p () (Poly Int) (PConst l_n1_alt))
(define-fun let105!p () (Poly Int) (PConst g_n11))
(define-fun let37!p () (Poly Int) (PConst g_n11_alt))
(define-fun let118!p () (Poly Int) (PConst c_n8))
(define-fun let50!p () (Poly Int) (PConst c_n8_alt))
(define-fun let127!p () (Poly Int) (PConst j_n5))
(define-fun let59!p () (Poly Int) (PConst j_n5_alt))
(define-fun let109!p () (Poly Int) (PConst k_n3))
(define-fun let41!p () (Poly Int) (PConst k_n3_alt))
(define-fun let77!p () (Poly Int) (PConst i_n7))
(define-fun let7!p () (Poly Int) (PConst i_n7_alt))
(define-fun let133!p () (Poly Int) (PConst h_n10))
(define-fun let65!p () (Poly Int) (PConst h_n10_alt))
(define-fun let102!p () (Poly Int) (PConst e_n4))
(define-fun let32!p () (Poly Int) (PConst e_n4_alt))
(define-fun let94!p () (Poly Int) (PConst b_n0))
(define-fun let24!p () (Poly Int) (PConst b_n0_alt))
(define-fun let97!p () (Poly Int) (PConst d_n6))
(define-fun let27!p () (Poly Int) (PConst d_n6_alt))
(define-fun let73!p () (Poly Int) (PConst return_n9))
(define-fun let2!p () (Poly Int) (PConst return_n9_alt))
(define-fun let137!p () (Poly Int) (PConst is_zero_inv_n13))
(define-fun let134!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let127!p let107!p) let133!p) let77!p) let132!p) let109!p))
(define-fun let138!p () (Poly Int) (PMul let137!p let134!p))
(define-fun let124!p () (Poly Int) (PConst is_zero_n14))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let125!p () (Poly Int) (PMul let124!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let126!p () (Poly Int) (PAdd let125!p let0!p))
(define-fun let135!p () (Poly Int) (PMul let124!p let134!p))
(define-fun let35!p () (Poly Int) (PConst 0))
(define-fun let128!p () (Poly Int) (PMul let127!p let1!p))
(define-fun let129!p () (Poly Int) (PAdd let128!p let0!p))
(define-fun let130!p () (Poly Int) (PMul let129!p let126!p))
(define-fun let121!p () (Poly Int) (PConst mul_n15))
(define-fun let119!p () (Poly Int) (PMul let118!p let1!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let0!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let120!p))
(define-fun let83!p () (Poly Int) (PConst mul_n16))
(define-fun let115!p () (Poly Int) (PConst is_zero_inv_n17))
(define-fun let95!p () (Poly Int) (PMul let94!p let1!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let1!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let1!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let1!p))
(define-fun let36!p () (Poly Int) (PConst 4))
(define-fun let111!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let95!p let110!p) let108!p) let106!p) let36!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let111!p))
(define-fun let79!p () (Poly Int) (PConst is_zero_n18))
(define-fun let80!p () (Poly Int) (PMul let79!p let1!p))
(define-fun let114!p () (Poly Int) (PAdd let80!p let0!p))
(define-fun let112!p () (Poly Int) (PMul let79!p let111!p))
(define-fun let100!p () (Poly Int) (PMul let97!p let1!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let0!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let76!p () (Poly Int) (PConst mul_n19))
(define-fun let96!p () (Poly Int) (PAdd let95!p let0!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let96!p))
(define-fun let88!p () (Poly Int) (PConst mul_n20))
(define-fun let89!p () (Poly Int) (PMul let88!p let1!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let1!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd let89!p let78!p) let0!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let81!p () (Poly Int) (PConst mul_n21))
(define-fun let85!p () (Poly Int) (PConst is_zero_inv_n22))
(define-fun let82!p () (Poly Int) (PMul let81!p let1!p))
(define-fun let5!p () (Poly Int) (PConst 2))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let83!p let82!p) let80!p) let78!p) let76!p) let5!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let1!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let0!p))
(define-fun let69!p () (Poly Int) (PConst is_zero_inv_n13_alt))
(define-fun let66!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let59!p let39!p) let65!p) let7!p) let64!p) let41!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let66!p))
(define-fun let56!p () (Poly Int) (PConst is_zero_n14_alt))
(define-fun let57!p () (Poly Int) (PMul let56!p let1!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let0!p))
(define-fun let67!p () (Poly Int) (PMul let56!p let66!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let1!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let0!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let53!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let51!p () (Poly Int) (PMul let50!p let1!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let0!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let52!p))
(define-fun let13!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let47!p () (Poly Int) (PConst is_zero_inv_n17_alt))
(define-fun let25!p () (Poly Int) (PMul let24!p let1!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let1!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let1!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let1!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let25!p let42!p) let40!p) let38!p) let36!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let43!p))
(define-fun let9!p () (Poly Int) (PConst is_zero_n18_alt))
(define-fun let10!p () (Poly Int) (PMul let9!p let1!p))
(define-fun let46!p () (Poly Int) (PAdd let10!p let0!p))
(define-fun let44!p () (Poly Int) (PMul let9!p let43!p))
(define-fun let30!p () (Poly Int) (PMul let27!p let1!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let0!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let6!p () (Poly Int) (PConst mul_n19_alt))
(define-fun let26!p () (Poly Int) (PAdd let25!p let0!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let18!p () (Poly Int) (PConst mul_n20_alt))
(define-fun let19!p () (Poly Int) (PMul let18!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let1!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let19!p let8!p) let0!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let11!p () (Poly Int) (PConst mul_n21_alt))
(define-fun let15!p () (Poly Int) (PConst is_zero_inv_n22_alt))
(define-fun let12!p () (Poly Int) (PMul let11!p let1!p))
(define-fun let14!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let13!p let12!p) let10!p) let8!p) let6!p) let5!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n9_alt 0)) ; native 0
(assert (< return_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n19_alt 0)) ; native 2
(assert (< mul_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= i_n7_alt 0)) ; native 4
(assert (< i_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= is_zero_n18_alt 0)) ; native 6
(assert (< is_zero_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n21_alt 0)) ; native 8
(assert (< mul_n21_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n16_alt 0)) ; native 10
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= is_zero_inv_n22_alt 0)) ; native 12
(assert (< is_zero_inv_n22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n20_alt 0)) ; native 14
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_n12_alt 0)) ; native 16
(assert (< a_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_n0_alt 0)) ; native 18
(assert (< b_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= d_n6_alt 0)) ; native 20
(assert (< d_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= e_n4_alt 0)) ; native 22
(assert (< e_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= g_n11_alt 0)) ; native 24
(assert (< g_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= f_n2_alt 0)) ; native 26
(assert (< f_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= k_n3_alt 0)) ; native 28
(assert (< k_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= is_zero_inv_n17_alt 0)) ; native 30
(assert (< is_zero_inv_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= c_n8_alt 0)) ; native 32
(assert (< c_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n15_alt 0)) ; native 34
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= is_zero_n14_alt 0)) ; native 36
(assert (< is_zero_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= j_n5_alt 0)) ; native 38
(assert (< j_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= l_n1_alt 0)) ; native 40
(assert (< l_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= h_n10_alt 0)) ; native 42
(assert (< h_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= is_zero_inv_n13_alt 0)) ; native 44
(assert (< is_zero_inv_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= return_n9 0)) ; native 46
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n19 0)) ; native 48
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= i_n7 0)) ; native 50
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= is_zero_n18 0)) ; native 52
(assert (< is_zero_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n21 0)) ; native 54
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n16 0)) ; native 56
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= is_zero_inv_n22 0)) ; native 58
(assert (< is_zero_inv_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n20 0)) ; native 60
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_n12 0)) ; native 62
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_n0 0)) ; native 64
(assert (< b_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= d_n6 0)) ; native 66
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= e_n4 0)) ; native 68
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= g_n11 0)) ; native 70
(assert (< g_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= f_n2 0)) ; native 72
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= k_n3 0)) ; native 74
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= is_zero_inv_n17 0)) ; native 76
(assert (< is_zero_inv_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= c_n8 0)) ; native 78
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n15 0)) ; native 80
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= is_zero_n14 0)) ; native 82
(assert (< is_zero_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= j_n5 0)) ; native 84
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= l_n1 0)) ; native 86
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= h_n10 0)) ; native 88
(assert (< h_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= is_zero_inv_n13 0)) ; native 90
(assert (< is_zero_inv_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert let154) ; native 92
(assert let153) ; native 93
(assert let152) ; native 94
(assert let151) ; native 95
(assert let150) ; native 96
(assert let149) ; native 97
(assert let148) ; native 98
(assert let147) ; native 99
(assert let146) ; native 100
(assert let145) ; native 101
(assert let144) ; native 102
(assert let143) ; native 103
(assert let142) ; native 104
(assert let139) ; native 105
(assert let136) ; native 106
(assert let131) ; native 107
(assert let123) ; native 108
(assert let117) ; native 109
(assert let113) ; native 110
(assert let104) ; native 111
(assert let99) ; native 112
(assert let93) ; native 113
(assert let87) ; native 114
(assert let71) ; native 115
(assert let68) ; native 116
(assert let63) ; native 117
(assert let55) ; native 118
(assert let49) ; native 119
(assert let45) ; native 120
(assert let34) ; native 121
(assert let29) ; native 122
(assert let23) ; native 123
(assert let17) ; native 124
; algebraic part
(assert (eqmodP1 let91!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let107!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let132!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let105!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let118!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let127!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let109!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let77!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let133!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let102!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let94!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let97!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (not (eqmodP1 let73!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 104
(assert (eqmodP1 let138!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let135!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let130!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let122!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let116!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let112!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let103!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let98!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let92!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let86!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let70!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let67!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let62!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let54!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let48!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let44!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let33!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let28!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let22!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let16!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(check-sat)
(exit)
