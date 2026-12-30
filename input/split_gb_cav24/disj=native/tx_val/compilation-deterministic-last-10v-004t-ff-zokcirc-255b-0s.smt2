; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-10v-004t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/1/1/1 other 84/0/84/0; selectors 0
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
(declare-fun mul_n20_alt () Int)
(declare-fun g_n9_alt () Int)
(declare-fun mul_n19_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun mul_n18_alt () Int)
(declare-fun j_n3_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun i_n5_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun h_n7_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun f_n1_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun e_n2_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun c_n6_alt () Int)
(declare-fun a_n10_alt () Int)
(declare-fun b_n8_alt () Int)
(declare-fun mul_n11_alt () Int)
(declare-fun d_n4_alt () Int)
(declare-fun mul_n20 () Int)
(declare-fun g_n9 () Int)
(declare-fun mul_n19 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n18 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n17 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n16 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n14 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n13 () Int)
(declare-fun c_n6 () Int)
(declare-fun a_n10 () Int)
(declare-fun b_n8 () Int)
(declare-fun mul_n11 () Int)
(declare-fun d_n4 () Int)
(declare-fun return_n0_alt () Int)
(declare-fun return_n0 () Int)
(define-fun let0 () Int mul_n20_alt)
(define-fun let1 () Int 1)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int g_n9_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int (+ let4 let1))
(define-fun let6 () Int mul_n19_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int mul_n12_alt)
(define-fun let10 () Int mul_n18_alt)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Bool (= (mod (- let11 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int j_n3_alt)
(define-fun let14 () Int mul_n17_alt)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int i_n5_alt)
(define-fun let18 () Int mul_n16_alt)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int h_n7_alt)
(define-fun let22 () Int mul_n15_alt)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Bool (= (mod (- let23 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int f_n1_alt)
(define-fun let26 () Int mul_n14_alt)
(define-fun let27 () Int (* let26 let25))
(define-fun let28 () Bool (= (mod (- let27 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Int e_n2_alt)
(define-fun let30 () Int mul_n13_alt)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Bool (= (mod (- let31 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int c_n6_alt)
(define-fun let34 () Int a_n10_alt)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Bool (= (mod (- let35 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int b_n8_alt)
(define-fun let38 () Int mul_n11_alt)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int d_n4_alt)
(define-fun let42 () Int (* let37 let41))
(define-fun let43 () Bool (= (mod (- let42 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (and let43 let40 let36 let32 let28 let24 let20 let16 let12 let8))
(define-fun let45 () Int mul_n20)
(define-fun let46 () Int g_n9)
(define-fun let47 () Int (* let46 let2))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int mul_n19)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Bool (= (mod (- let50 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int mul_n12)
(define-fun let53 () Int mul_n18)
(define-fun let54 () Int (* let53 let52))
(define-fun let55 () Bool (= (mod (- let54 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int j_n3)
(define-fun let57 () Int mul_n17)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Bool (= (mod (- let58 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int i_n5)
(define-fun let61 () Int mul_n16)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Bool (= (mod (- let62 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int h_n7)
(define-fun let65 () Int mul_n15)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Bool (= (mod (- let66 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int f_n1)
(define-fun let69 () Int mul_n14)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Bool (= (mod (- let70 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int e_n2)
(define-fun let73 () Int mul_n13)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Bool (= (mod (- let74 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int c_n6)
(define-fun let77 () Int a_n10)
(define-fun let78 () Int (* let77 let76))
(define-fun let79 () Bool (= (mod (- let78 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int b_n8)
(define-fun let81 () Int mul_n11)
(define-fun let82 () Int (* let81 let80))
(define-fun let83 () Bool (= (mod (- let82 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int d_n4)
(define-fun let85 () Int (* let80 let84))
(define-fun let86 () Bool (= (mod (- let85 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Bool (and let86 let83 let79 let75 let71 let67 let63 let59 let55 let51))
(define-fun let88 () Int return_n0_alt)
(define-fun let89 () Int return_n0)
(define-fun let90 () Bool (= (mod (- let89 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (not let90))
(define-fun let92 () Bool (= (mod (- let80 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (= (mod (- let56 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (= (mod (- let60 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (= (mod (- let72 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (= (mod (- let64 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Bool (= (mod (- let76 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Bool (= (mod (- let84 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Bool (= (mod (- let77 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (= (mod (- let68 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (= (mod (- let46 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Bool (and let101 let100 let99 let98 let97 let96 let95 let94 let93 let92))
(define-fun let103 () Bool (and let102 let91 let87 let44))
(define-fun let46!p () (Poly Int) (PConst g_n9))
(define-fun let3!p () (Poly Int) (PConst g_n9_alt))
(define-fun let68!p () (Poly Int) (PConst f_n1))
(define-fun let25!p () (Poly Int) (PConst f_n1_alt))
(define-fun let77!p () (Poly Int) (PConst a_n10))
(define-fun let34!p () (Poly Int) (PConst a_n10_alt))
(define-fun let84!p () (Poly Int) (PConst d_n4))
(define-fun let41!p () (Poly Int) (PConst d_n4_alt))
(define-fun let76!p () (Poly Int) (PConst c_n6))
(define-fun let33!p () (Poly Int) (PConst c_n6_alt))
(define-fun let64!p () (Poly Int) (PConst h_n7))
(define-fun let21!p () (Poly Int) (PConst h_n7_alt))
(define-fun let72!p () (Poly Int) (PConst e_n2))
(define-fun let29!p () (Poly Int) (PConst e_n2_alt))
(define-fun let60!p () (Poly Int) (PConst i_n5))
(define-fun let17!p () (Poly Int) (PConst i_n5_alt))
(define-fun let56!p () (Poly Int) (PConst j_n3))
(define-fun let13!p () (Poly Int) (PConst j_n3_alt))
(define-fun let80!p () (Poly Int) (PConst b_n8))
(define-fun let37!p () (Poly Int) (PConst b_n8_alt))
(define-fun let89!p () (Poly Int) (PConst return_n0))
(define-fun let88!p () (Poly Int) (PConst return_n0_alt))
(define-fun let85!p () (Poly Int) (PMul let80!p let84!p))
(define-fun let81!p () (Poly Int) (PConst mul_n11))
(define-fun let82!p () (Poly Int) (PMul let81!p let80!p))
(define-fun let52!p () (Poly Int) (PConst mul_n12))
(define-fun let78!p () (Poly Int) (PMul let77!p let76!p))
(define-fun let73!p () (Poly Int) (PConst mul_n13))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let69!p () (Poly Int) (PConst mul_n14))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let65!p () (Poly Int) (PConst mul_n15))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let61!p () (Poly Int) (PConst mul_n16))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let57!p () (Poly Int) (PConst mul_n17))
(define-fun let58!p () (Poly Int) (PMul let57!p let56!p))
(define-fun let53!p () (Poly Int) (PConst mul_n18))
(define-fun let54!p () (Poly Int) (PMul let53!p let52!p))
(define-fun let49!p () (Poly Int) (PConst mul_n19))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let47!p () (Poly Int) (PMul let46!p let2!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let45!p () (Poly Int) (PConst mul_n20))
(define-fun let42!p () (Poly Int) (PMul let37!p let41!p))
(define-fun let38!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let9!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
(define-fun let30!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let26!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let27!p () (Poly Int) (PMul let26!p let25!p))
(define-fun let22!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let18!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let14!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
(define-fun let10!p () (Poly Int) (PConst mul_n18_alt))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let6!p () (Poly Int) (PConst mul_n19_alt))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let5!p () (Poly Int) (PAdd let4!p let1!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let0!p () (Poly Int) (PConst mul_n20_alt))
; native part
(assert (>= mul_n20_alt 0)) ; native 0
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= g_n9_alt 0)) ; native 2
(assert (< g_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n19_alt 0)) ; native 4
(assert (< mul_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n12_alt 0)) ; native 6
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n18_alt 0)) ; native 8
(assert (< mul_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= j_n3_alt 0)) ; native 10
(assert (< j_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n17_alt 0)) ; native 12
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= i_n5_alt 0)) ; native 14
(assert (< i_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n16_alt 0)) ; native 16
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= h_n7_alt 0)) ; native 18
(assert (< h_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n15_alt 0)) ; native 20
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= f_n1_alt 0)) ; native 22
(assert (< f_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n14_alt 0)) ; native 24
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= e_n2_alt 0)) ; native 26
(assert (< e_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n13_alt 0)) ; native 28
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n6_alt 0)) ; native 30
(assert (< c_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_n10_alt 0)) ; native 32
(assert (< a_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n8_alt 0)) ; native 34
(assert (< b_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n11_alt 0)) ; native 36
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= d_n4_alt 0)) ; native 38
(assert (< d_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n20 0)) ; native 40
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= g_n9 0)) ; native 42
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n19 0)) ; native 44
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n12 0)) ; native 46
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n18 0)) ; native 48
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= j_n3 0)) ; native 50
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n17 0)) ; native 52
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= i_n5 0)) ; native 54
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n16 0)) ; native 56
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= h_n7 0)) ; native 58
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n15 0)) ; native 60
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= f_n1 0)) ; native 62
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= mul_n14 0)) ; native 64
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= e_n2 0)) ; native 66
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n13 0)) ; native 68
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= c_n6 0)) ; native 70
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_n10 0)) ; native 72
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_n8 0)) ; native 74
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n11 0)) ; native 76
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= d_n4 0)) ; native 78
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= return_n0_alt 0)) ; native 80
(assert (< return_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= return_n0 0)) ; native 82
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert let101) ; native 84
(assert let100) ; native 85
(assert let99) ; native 86
(assert let98) ; native 87
(assert let97) ; native 88
(assert let96) ; native 89
(assert let95) ; native 90
(assert let94) ; native 91
(assert let93) ; native 92
(assert let92) ; native 93
(assert let91) ; native 94
(assert let86) ; native 95
(assert let83) ; native 96
(assert let79) ; native 97
(assert let75) ; native 98
(assert let71) ; native 99
(assert let67) ; native 100
(assert let63) ; native 101
(assert let59) ; native 102
(assert let55) ; native 103
(assert let51) ; native 104
(assert let43) ; native 105
(assert let40) ; native 106
(assert let36) ; native 107
(assert let32) ; native 108
(assert let28) ; native 109
(assert let24) ; native 110
(assert let20) ; native 111
(assert let16) ; native 112
(assert let12) ; native 113
(assert let8) ; native 114
; algebraic part
(assert (eqmodP1 let46!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let68!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let77!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let84!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let76!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let64!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let72!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let60!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let56!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let80!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (not (eqmodP1 let89!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 94
(assert (eqmodP1 let85!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let82!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let78!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let74!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let70!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let66!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let62!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let58!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let54!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let50!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let42!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let39!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let35!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let31!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let27!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let23!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let19!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let15!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let11!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let7!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(check-sat)
(exit)
