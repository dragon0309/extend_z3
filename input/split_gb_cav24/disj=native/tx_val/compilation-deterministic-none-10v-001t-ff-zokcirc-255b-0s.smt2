; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-10v-001t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/1/1/1 other 76/0/76/0; selectors 0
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
(declare-fun return_n0_alt () Int)
(declare-fun j_n3_alt () Int)
(declare-fun mul_n18_alt () Int)
(declare-fun i_n5_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun h_n7_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun g_n9_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun f_n1_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun e_n2_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun d_n4_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun c_n6_alt () Int)
(declare-fun mul_n11_alt () Int)
(declare-fun b_n8_alt () Int)
(declare-fun a_n10_alt () Int)
(declare-fun return_n0 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n18 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n17 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n16 () Int)
(declare-fun g_n9 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n14 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n13 () Int)
(declare-fun d_n4 () Int)
(declare-fun mul_n12 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n11 () Int)
(declare-fun b_n8 () Int)
(declare-fun a_n10 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n0_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int j_n3_alt)
(define-fun let6 () Int (* let5 let1))
(define-fun let7 () Int (+ let6 let0))
(define-fun let8 () Int mul_n18_alt)
(define-fun let9 () Int (* let8 let7))
(define-fun let10 () Bool (= (mod (- let9 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int i_n5_alt)
(define-fun let12 () Int (* let11 let1))
(define-fun let13 () Int (+ let12 let0))
(define-fun let14 () Int mul_n17_alt)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int h_n7_alt)
(define-fun let18 () Int (* let17 let1))
(define-fun let19 () Int (+ let18 let0))
(define-fun let20 () Int mul_n16_alt)
(define-fun let21 () Int (* let20 let19))
(define-fun let22 () Bool (= (mod (- let21 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int g_n9_alt)
(define-fun let24 () Int (* let23 let1))
(define-fun let25 () Int (+ let24 let0))
(define-fun let26 () Int mul_n15_alt)
(define-fun let27 () Int (* let26 let25))
(define-fun let28 () Bool (= (mod (- let27 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int f_n1_alt)
(define-fun let30 () Int (* let29 let1))
(define-fun let31 () Int (+ let30 let0))
(define-fun let32 () Int mul_n14_alt)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int e_n2_alt)
(define-fun let36 () Int (* let35 let1))
(define-fun let37 () Int (+ let36 let0))
(define-fun let38 () Int mul_n13_alt)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int d_n4_alt)
(define-fun let42 () Int (* let41 let1))
(define-fun let43 () Int (+ let42 let0))
(define-fun let44 () Int mul_n12_alt)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int c_n6_alt)
(define-fun let48 () Int (* let47 let1))
(define-fun let49 () Int (+ let48 let0))
(define-fun let50 () Int mul_n11_alt)
(define-fun let51 () Int (* let50 let49))
(define-fun let52 () Bool (= (mod (- let51 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int b_n8_alt)
(define-fun let54 () Int (* let53 let1))
(define-fun let55 () Int (+ let54 let0))
(define-fun let56 () Int a_n10_alt)
(define-fun let57 () Int (* let56 let1))
(define-fun let58 () Int (+ let57 let0))
(define-fun let59 () Int (* let58 let55))
(define-fun let60 () Bool (= (mod (- let59 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let52 let46 let40 let34 let28 let22 let16 let10))
(define-fun let62 () Int return_n0)
(define-fun let63 () Int (* let62 let1))
(define-fun let64 () Int (+ let63 let0))
(define-fun let65 () Int j_n3)
(define-fun let66 () Int (* let65 let1))
(define-fun let67 () Int (+ let66 let0))
(define-fun let68 () Int mul_n18)
(define-fun let69 () Int (* let68 let67))
(define-fun let70 () Bool (= (mod (- let69 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int i_n5)
(define-fun let72 () Int (* let71 let1))
(define-fun let73 () Int (+ let72 let0))
(define-fun let74 () Int mul_n17)
(define-fun let75 () Int (* let74 let73))
(define-fun let76 () Bool (= (mod (- let75 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int h_n7)
(define-fun let78 () Int (* let77 let1))
(define-fun let79 () Int (+ let78 let0))
(define-fun let80 () Int mul_n16)
(define-fun let81 () Int (* let80 let79))
(define-fun let82 () Bool (= (mod (- let81 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int g_n9)
(define-fun let84 () Int (* let83 let1))
(define-fun let85 () Int (+ let84 let0))
(define-fun let86 () Int mul_n15)
(define-fun let87 () Int (* let86 let85))
(define-fun let88 () Bool (= (mod (- let87 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int f_n1)
(define-fun let90 () Int (* let89 let1))
(define-fun let91 () Int (+ let90 let0))
(define-fun let92 () Int mul_n14)
(define-fun let93 () Int (* let92 let91))
(define-fun let94 () Bool (= (mod (- let93 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int e_n2)
(define-fun let96 () Int (* let95 let1))
(define-fun let97 () Int (+ let96 let0))
(define-fun let98 () Int mul_n13)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Bool (= (mod (- let99 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int d_n4)
(define-fun let102 () Int (* let101 let1))
(define-fun let103 () Int (+ let102 let0))
(define-fun let104 () Int mul_n12)
(define-fun let105 () Int (* let104 let103))
(define-fun let106 () Bool (= (mod (- let105 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int c_n6)
(define-fun let108 () Int (* let107 let1))
(define-fun let109 () Int (+ let108 let0))
(define-fun let110 () Int mul_n11)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Bool (= (mod (- let111 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int b_n8)
(define-fun let114 () Int (* let113 let1))
(define-fun let115 () Int (+ let114 let0))
(define-fun let116 () Int a_n10)
(define-fun let117 () Int (* let116 let1))
(define-fun let118 () Int (+ let117 let0))
(define-fun let119 () Int (* let118 let115))
(define-fun let120 () Bool (= (mod (- let119 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (and let120 let112 let106 let100 let94 let88 let82 let76 let70))
(define-fun let122 () Bool (= (mod (- let62 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Bool (not let122))
(define-fun let124 () Bool (= (mod (- let71 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Bool (= (mod (- let77 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Bool (= (mod (- let116 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Bool (= (mod (- let101 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Bool (= (mod (- let65 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Bool (= (mod (- let95 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (= (mod (- let89 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (= (mod (- let107 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Bool (= (mod (- let113 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (= (mod (- let83 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Bool (and let133 let132 let131 let130 let129 let128 let127 let126 let125 let124))
(define-fun let135 () Bool (and let134 let123 let121 let61))
(define-fun let83!p () (Poly Int) (PConst g_n9))
(define-fun let23!p () (Poly Int) (PConst g_n9_alt))
(define-fun let113!p () (Poly Int) (PConst b_n8))
(define-fun let53!p () (Poly Int) (PConst b_n8_alt))
(define-fun let107!p () (Poly Int) (PConst c_n6))
(define-fun let47!p () (Poly Int) (PConst c_n6_alt))
(define-fun let89!p () (Poly Int) (PConst f_n1))
(define-fun let29!p () (Poly Int) (PConst f_n1_alt))
(define-fun let95!p () (Poly Int) (PConst e_n2))
(define-fun let35!p () (Poly Int) (PConst e_n2_alt))
(define-fun let65!p () (Poly Int) (PConst j_n3))
(define-fun let5!p () (Poly Int) (PConst j_n3_alt))
(define-fun let101!p () (Poly Int) (PConst d_n4))
(define-fun let41!p () (Poly Int) (PConst d_n4_alt))
(define-fun let116!p () (Poly Int) (PConst a_n10))
(define-fun let56!p () (Poly Int) (PConst a_n10_alt))
(define-fun let77!p () (Poly Int) (PConst h_n7))
(define-fun let17!p () (Poly Int) (PConst h_n7_alt))
(define-fun let71!p () (Poly Int) (PConst i_n5))
(define-fun let11!p () (Poly Int) (PConst i_n5_alt))
(define-fun let62!p () (Poly Int) (PConst return_n0))
(define-fun let2!p () (Poly Int) (PConst return_n0_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let117!p () (Poly Int) (PMul let116!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let118!p () (Poly Int) (PAdd let117!p let0!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let1!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let0!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let115!p))
(define-fun let110!p () (Poly Int) (PConst mul_n11))
(define-fun let108!p () (Poly Int) (PMul let107!p let1!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let0!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let104!p () (Poly Int) (PConst mul_n12))
(define-fun let102!p () (Poly Int) (PMul let101!p let1!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let0!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let103!p))
(define-fun let98!p () (Poly Int) (PConst mul_n13))
(define-fun let96!p () (Poly Int) (PMul let95!p let1!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let0!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let92!p () (Poly Int) (PConst mul_n14))
(define-fun let90!p () (Poly Int) (PMul let89!p let1!p))
(define-fun let91!p () (Poly Int) (PAdd let90!p let0!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let91!p))
(define-fun let86!p () (Poly Int) (PConst mul_n15))
(define-fun let84!p () (Poly Int) (PMul let83!p let1!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let0!p))
(define-fun let87!p () (Poly Int) (PMul let86!p let85!p))
(define-fun let80!p () (Poly Int) (PConst mul_n16))
(define-fun let78!p () (Poly Int) (PMul let77!p let1!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let0!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let79!p))
(define-fun let74!p () (Poly Int) (PConst mul_n17))
(define-fun let72!p () (Poly Int) (PMul let71!p let1!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let0!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let73!p))
(define-fun let68!p () (Poly Int) (PConst mul_n18))
(define-fun let66!p () (Poly Int) (PMul let65!p let1!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let0!p))
(define-fun let69!p () (Poly Int) (PMul let68!p let67!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let1!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let0!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let1!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let0!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let1!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let0!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let55!p))
(define-fun let50!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let48!p () (Poly Int) (PMul let47!p let1!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let0!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let49!p))
(define-fun let44!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let42!p () (Poly Int) (PMul let41!p let1!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let0!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let38!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let36!p () (Poly Int) (PMul let35!p let1!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let0!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let32!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let30!p () (Poly Int) (PMul let29!p let1!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let0!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let26!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let24!p () (Poly Int) (PMul let23!p let1!p))
(define-fun let25!p () (Poly Int) (PAdd let24!p let0!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let25!p))
(define-fun let20!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let18!p () (Poly Int) (PMul let17!p let1!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let0!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let19!p))
(define-fun let14!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let12!p () (Poly Int) (PMul let11!p let1!p))
(define-fun let13!p () (Poly Int) (PAdd let12!p let0!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
(define-fun let8!p () (Poly Int) (PConst mul_n18_alt))
(define-fun let6!p () (Poly Int) (PMul let5!p let1!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let0!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let7!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n0_alt 0)) ; native 0
(assert (< return_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= j_n3_alt 0)) ; native 2
(assert (< j_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n18_alt 0)) ; native 4
(assert (< mul_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= i_n5_alt 0)) ; native 6
(assert (< i_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n17_alt 0)) ; native 8
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= h_n7_alt 0)) ; native 10
(assert (< h_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n16_alt 0)) ; native 12
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= g_n9_alt 0)) ; native 14
(assert (< g_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n15_alt 0)) ; native 16
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= f_n1_alt 0)) ; native 18
(assert (< f_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n14_alt 0)) ; native 20
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= e_n2_alt 0)) ; native 22
(assert (< e_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n13_alt 0)) ; native 24
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= d_n4_alt 0)) ; native 26
(assert (< d_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n12_alt 0)) ; native 28
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n6_alt 0)) ; native 30
(assert (< c_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n11_alt 0)) ; native 32
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n8_alt 0)) ; native 34
(assert (< b_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_n10_alt 0)) ; native 36
(assert (< a_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= return_n0 0)) ; native 38
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= j_n3 0)) ; native 40
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n18 0)) ; native 42
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= i_n5 0)) ; native 44
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n17 0)) ; native 46
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= h_n7 0)) ; native 48
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n16 0)) ; native 50
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= g_n9 0)) ; native 52
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n15 0)) ; native 54
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= f_n1 0)) ; native 56
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n14 0)) ; native 58
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= e_n2 0)) ; native 60
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n13 0)) ; native 62
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= d_n4 0)) ; native 64
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n12 0)) ; native 66
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= c_n6 0)) ; native 68
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= mul_n11 0)) ; native 70
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_n8 0)) ; native 72
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_n10 0)) ; native 74
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert let133) ; native 76
(assert let132) ; native 77
(assert let131) ; native 78
(assert let130) ; native 79
(assert let129) ; native 80
(assert let128) ; native 81
(assert let127) ; native 82
(assert let126) ; native 83
(assert let125) ; native 84
(assert let124) ; native 85
(assert let123) ; native 86
(assert let120) ; native 87
(assert let112) ; native 88
(assert let106) ; native 89
(assert let100) ; native 90
(assert let94) ; native 91
(assert let88) ; native 92
(assert let82) ; native 93
(assert let76) ; native 94
(assert let70) ; native 95
(assert let60) ; native 96
(assert let52) ; native 97
(assert let46) ; native 98
(assert let40) ; native 99
(assert let34) ; native 100
(assert let28) ; native 101
(assert let22) ; native 102
(assert let16) ; native 103
(assert let10) ; native 104
; algebraic part
(assert (eqmodP1 let83!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let113!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let107!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let89!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let95!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let65!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let101!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let116!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let77!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let71!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (not (eqmodP1 let62!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 86
(assert (eqmodP1 let119!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let111!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let105!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let99!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let93!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let87!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let81!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let75!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let69!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let59!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let51!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let45!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let39!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let33!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let27!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let21!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let15!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let9!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(check-sat)
(exit)
