; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-10v-002t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 26/26/26/26 disj 0/0/0/0 neg 1/1/1/1 other 76/0/76/0; selectors 0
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
(declare-fun mul_n11_alt () Int)
(declare-fun mul_n18_alt () Int)
(declare-fun j_n3_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun i_n5_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun h_n7_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun f_n1_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun e_n2_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun d_n4_alt () Int)
(declare-fun a_n10_alt () Int)
(declare-fun c_n6_alt () Int)
(declare-fun b_n8_alt () Int)
(declare-fun return_n0 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n18 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n17 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n16 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n14 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n13 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n12 () Int)
(declare-fun d_n4 () Int)
(declare-fun a_n10 () Int)
(declare-fun c_n6 () Int)
(declare-fun b_n8 () Int)
(declare-fun g_n9_alt () Int)
(declare-fun g_n9 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n0_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int mul_n11_alt)
(define-fun let6 () Int mul_n18_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int j_n3_alt)
(define-fun let10 () Int (* let9 let1))
(define-fun let11 () Int (+ let10 let0))
(define-fun let12 () Int mul_n17_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int i_n5_alt)
(define-fun let16 () Int (* let15 let1))
(define-fun let17 () Int (+ let16 let0))
(define-fun let18 () Int mul_n16_alt)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int h_n7_alt)
(define-fun let22 () Int (* let21 let1))
(define-fun let23 () Int (+ let22 let0))
(define-fun let24 () Int mul_n15_alt)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Bool (= (mod (- let25 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int mul_n14_alt)
(define-fun let28 () Int f_n1_alt)
(define-fun let29 () Int (* let28 let1))
(define-fun let30 () Int (+ let29 let0))
(define-fun let31 () Int mul_n13_alt)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Bool (= (mod (- let32 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int e_n2_alt)
(define-fun let35 () Int (* let34 let1))
(define-fun let36 () Int (+ let35 let0))
(define-fun let37 () Int mul_n12_alt)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Bool (= (mod (- let38 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int d_n4_alt)
(define-fun let41 () Int (* let40 let1))
(define-fun let42 () Int (+ let41 let0))
(define-fun let43 () Int a_n10_alt)
(define-fun let44 () Int (* let43 let1))
(define-fun let45 () Int (+ let44 let0))
(define-fun let46 () Int (* let45 let42))
(define-fun let47 () Bool (= (mod (- let46 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int c_n6_alt)
(define-fun let49 () Int (* let48 let1))
(define-fun let50 () Int (+ let49 let0))
(define-fun let51 () Int b_n8_alt)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Bool (= (mod (- let52 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (and let53 let47 let39 let33 let26 let20 let14 let8))
(define-fun let55 () Int return_n0)
(define-fun let56 () Int (* let55 let1))
(define-fun let57 () Int (+ let56 let0))
(define-fun let58 () Int mul_n11)
(define-fun let59 () Int mul_n18)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Bool (= (mod (- let60 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int j_n3)
(define-fun let63 () Int (* let62 let1))
(define-fun let64 () Int (+ let63 let0))
(define-fun let65 () Int mul_n17)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Bool (= (mod (- let66 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int i_n5)
(define-fun let69 () Int (* let68 let1))
(define-fun let70 () Int (+ let69 let0))
(define-fun let71 () Int mul_n16)
(define-fun let72 () Int (* let71 let70))
(define-fun let73 () Bool (= (mod (- let72 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int h_n7)
(define-fun let75 () Int (* let74 let1))
(define-fun let76 () Int (+ let75 let0))
(define-fun let77 () Int mul_n15)
(define-fun let78 () Int (* let77 let76))
(define-fun let79 () Bool (= (mod (- let78 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int mul_n14)
(define-fun let81 () Int f_n1)
(define-fun let82 () Int (* let81 let1))
(define-fun let83 () Int (+ let82 let0))
(define-fun let84 () Int mul_n13)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Bool (= (mod (- let85 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int e_n2)
(define-fun let88 () Int (* let87 let1))
(define-fun let89 () Int (+ let88 let0))
(define-fun let90 () Int mul_n12)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Bool (= (mod (- let91 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int d_n4)
(define-fun let94 () Int (* let93 let1))
(define-fun let95 () Int (+ let94 let0))
(define-fun let96 () Int a_n10)
(define-fun let97 () Int (* let96 let1))
(define-fun let98 () Int (+ let97 let0))
(define-fun let99 () Int (* let98 let95))
(define-fun let100 () Bool (= (mod (- let99 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int c_n6)
(define-fun let102 () Int (* let101 let1))
(define-fun let103 () Int (+ let102 let0))
(define-fun let104 () Int b_n8)
(define-fun let105 () Int (* let104 let103))
(define-fun let106 () Bool (= (mod (- let105 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (and let106 let100 let92 let86 let79 let73 let67 let61))
(define-fun let108 () Bool (= (mod (- let55 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (not let108))
(define-fun let110 () Bool (= (mod (- let101 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (= (mod (- let81 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Bool (= (mod (- let96 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Bool (= (mod (- let62 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (= (mod (- let104 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Bool (= (mod (- let74 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Bool (= (mod (- let68 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Bool (= (mod (- let87 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int g_n9_alt)
(define-fun let119 () Int g_n9)
(define-fun let120 () Bool (= (mod (- let119 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (= (mod (- let93 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Bool (and let121 let120 let117 let116 let115 let114 let113 let112 let111 let110))
(define-fun let123 () Bool (and let122 let109 let107 let54))
(define-fun let93!p () (Poly Int) (PConst d_n4))
(define-fun let40!p () (Poly Int) (PConst d_n4_alt))
(define-fun let119!p () (Poly Int) (PConst g_n9))
(define-fun let118!p () (Poly Int) (PConst g_n9_alt))
(define-fun let87!p () (Poly Int) (PConst e_n2))
(define-fun let34!p () (Poly Int) (PConst e_n2_alt))
(define-fun let68!p () (Poly Int) (PConst i_n5))
(define-fun let15!p () (Poly Int) (PConst i_n5_alt))
(define-fun let74!p () (Poly Int) (PConst h_n7))
(define-fun let21!p () (Poly Int) (PConst h_n7_alt))
(define-fun let104!p () (Poly Int) (PConst b_n8))
(define-fun let51!p () (Poly Int) (PConst b_n8_alt))
(define-fun let62!p () (Poly Int) (PConst j_n3))
(define-fun let9!p () (Poly Int) (PConst j_n3_alt))
(define-fun let96!p () (Poly Int) (PConst a_n10))
(define-fun let43!p () (Poly Int) (PConst a_n10_alt))
(define-fun let81!p () (Poly Int) (PConst f_n1))
(define-fun let28!p () (Poly Int) (PConst f_n1_alt))
(define-fun let101!p () (Poly Int) (PConst c_n6))
(define-fun let48!p () (Poly Int) (PConst c_n6_alt))
(define-fun let55!p () (Poly Int) (PConst return_n0))
(define-fun let2!p () (Poly Int) (PConst return_n0_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let102!p () (Poly Int) (PMul let101!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let103!p () (Poly Int) (PAdd let102!p let0!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let103!p))
(define-fun let58!p () (Poly Int) (PConst mul_n11))
(define-fun let97!p () (Poly Int) (PMul let96!p let1!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let0!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let1!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let0!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let95!p))
(define-fun let90!p () (Poly Int) (PConst mul_n12))
(define-fun let88!p () (Poly Int) (PMul let87!p let1!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let0!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let84!p () (Poly Int) (PConst mul_n13))
(define-fun let82!p () (Poly Int) (PMul let81!p let1!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let0!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let80!p () (Poly Int) (PConst mul_n14))
(define-fun let77!p () (Poly Int) (PConst mul_n15))
(define-fun let75!p () (Poly Int) (PMul let74!p let1!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let0!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let76!p))
(define-fun let71!p () (Poly Int) (PConst mul_n16))
(define-fun let69!p () (Poly Int) (PMul let68!p let1!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let0!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let70!p))
(define-fun let65!p () (Poly Int) (PConst mul_n17))
(define-fun let63!p () (Poly Int) (PMul let62!p let1!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let0!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let59!p () (Poly Int) (PConst mul_n18))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let1!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let0!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let1!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let0!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let50!p))
(define-fun let5!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let44!p () (Poly Int) (PMul let43!p let1!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let0!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let1!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let0!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let42!p))
(define-fun let37!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let35!p () (Poly Int) (PMul let34!p let1!p))
(define-fun let36!p () (Poly Int) (PAdd let35!p let0!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let31!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let29!p () (Poly Int) (PMul let28!p let1!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let0!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let27!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let24!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let22!p () (Poly Int) (PMul let21!p let1!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let0!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let18!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let1!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let0!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let12!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let10!p () (Poly Int) (PMul let9!p let1!p))
(define-fun let11!p () (Poly Int) (PAdd let10!p let0!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let6!p () (Poly Int) (PConst mul_n18_alt))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n0_alt 0)) ; native 0
(assert (< return_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n11_alt 0)) ; native 2
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n18_alt 0)) ; native 4
(assert (< mul_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= j_n3_alt 0)) ; native 6
(assert (< j_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n17_alt 0)) ; native 8
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= i_n5_alt 0)) ; native 10
(assert (< i_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n16_alt 0)) ; native 12
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= h_n7_alt 0)) ; native 14
(assert (< h_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n15_alt 0)) ; native 16
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n14_alt 0)) ; native 18
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= f_n1_alt 0)) ; native 20
(assert (< f_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n13_alt 0)) ; native 22
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= e_n2_alt 0)) ; native 24
(assert (< e_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n12_alt 0)) ; native 26
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= d_n4_alt 0)) ; native 28
(assert (< d_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_n10_alt 0)) ; native 30
(assert (< a_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= c_n6_alt 0)) ; native 32
(assert (< c_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n8_alt 0)) ; native 34
(assert (< b_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= return_n0 0)) ; native 36
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n11 0)) ; native 38
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n18 0)) ; native 40
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= j_n3 0)) ; native 42
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n17 0)) ; native 44
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= i_n5 0)) ; native 46
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n16 0)) ; native 48
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= h_n7 0)) ; native 50
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n15 0)) ; native 52
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n14 0)) ; native 54
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= f_n1 0)) ; native 56
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n13 0)) ; native 58
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= e_n2 0)) ; native 60
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n12 0)) ; native 62
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= d_n4 0)) ; native 64
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_n10 0)) ; native 66
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= c_n6 0)) ; native 68
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_n8 0)) ; native 70
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= g_n9_alt 0)) ; native 72
(assert (< g_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= g_n9 0)) ; native 74
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert let121) ; native 76
(assert let120) ; native 77
(assert let117) ; native 78
(assert let116) ; native 79
(assert let115) ; native 80
(assert let114) ; native 81
(assert let113) ; native 82
(assert let112) ; native 83
(assert let111) ; native 84
(assert let110) ; native 85
(assert let109) ; native 86
(assert let106) ; native 87
(assert let100) ; native 88
(assert let92) ; native 89
(assert let86) ; native 90
(assert let79) ; native 91
(assert let73) ; native 92
(assert let67) ; native 93
(assert let61) ; native 94
(assert let53) ; native 95
(assert let47) ; native 96
(assert let39) ; native 97
(assert let33) ; native 98
(assert let26) ; native 99
(assert let20) ; native 100
(assert let14) ; native 101
(assert let8) ; native 102
; algebraic part
(assert (eqmodP1 let93!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let119!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let87!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let68!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let74!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let104!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let62!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let96!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let81!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let101!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (not (eqmodP1 let55!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 86
(assert (eqmodP1 let105!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let99!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let91!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let85!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let78!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let72!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let66!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let60!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let52!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let46!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let38!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let32!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let25!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let19!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let13!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let7!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(check-sat)
(exit)
