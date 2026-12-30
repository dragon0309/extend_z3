; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-12v-004t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 68/0/68/0; selectors 0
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
(declare-fun k_n3_alt () Int)
(declare-fun l_n12_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun f_n2_alt () Int)
(declare-fun j_n5_alt () Int)
(declare-fun c_n8_alt () Int)
(declare-fun g_n11_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun e_n4_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun b_n0_alt () Int)
(declare-fun return_n9_alt () Int)
(declare-fun is_zero_inv_n16_alt () Int)
(declare-fun d_n6_alt () Int)
(declare-fun a_n1_alt () Int)
(declare-fun i_n7_alt () Int)
(declare-fun h_n10_alt () Int)
(declare-fun k_n3 () Int)
(declare-fun l_n12 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n2 () Int)
(declare-fun j_n5 () Int)
(declare-fun c_n8 () Int)
(declare-fun g_n11 () Int)
(declare-fun mul_n14 () Int)
(declare-fun e_n4 () Int)
(declare-fun mul_n13 () Int)
(declare-fun b_n0 () Int)
(declare-fun return_n9 () Int)
(declare-fun is_zero_inv_n16 () Int)
(declare-fun d_n6 () Int)
(declare-fun a_n1 () Int)
(declare-fun i_n7 () Int)
(declare-fun h_n10 () Int)
(define-fun let0 () Int 0)
(define-fun let1 () Int 6)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int k_n3_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int l_n12_alt)
(define-fun let6 () Int (* let5 let2))
(define-fun let7 () Int mul_n15_alt)
(define-fun let8 () Int (* let7 let2))
(define-fun let9 () Int f_n2_alt)
(define-fun let10 () Int (* let9 let2))
(define-fun let11 () Int j_n5_alt)
(define-fun let12 () Int (* let11 let2))
(define-fun let13 () Int c_n8_alt)
(define-fun let14 () Int (* let13 let2))
(define-fun let15 () Int g_n11_alt)
(define-fun let16 () Int (* let15 let2))
(define-fun let17 () Int mul_n14_alt)
(define-fun let18 () Int (* let17 let2))
(define-fun let19 () Int e_n4_alt)
(define-fun let20 () Int mul_n13_alt)
(define-fun let21 () Int b_n0_alt)
(define-fun let22 () Int (+ let21 let20 let19 let18 let16 let14 let12 let10 let8 let6 let4 let1))
(define-fun let23 () Int return_n9_alt)
(define-fun let24 () Int (* let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int 1)
(define-fun let27 () Int (* let23 let2))
(define-fun let28 () Int (+ let27 let26))
(define-fun let29 () Int is_zero_inv_n16_alt)
(define-fun let30 () Int (* let29 let22))
(define-fun let31 () Bool (= (mod (- let30 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int d_n6_alt)
(define-fun let33 () Int (+ let32 let4))
(define-fun let34 () Int a_n1_alt)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Bool (= (mod (- let35 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int i_n7_alt)
(define-fun let38 () Int (* let37 let2))
(define-fun let39 () Int (+ let38 let26))
(define-fun let40 () Int h_n10_alt)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Bool (= (mod (- let41 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (and let42 let36 let31 let25))
(define-fun let44 () Int k_n3)
(define-fun let45 () Int (* let44 let2))
(define-fun let46 () Int l_n12)
(define-fun let47 () Int (* let46 let2))
(define-fun let48 () Int mul_n15)
(define-fun let49 () Int (* let48 let2))
(define-fun let50 () Int f_n2)
(define-fun let51 () Int (* let50 let2))
(define-fun let52 () Int j_n5)
(define-fun let53 () Int (* let52 let2))
(define-fun let54 () Int c_n8)
(define-fun let55 () Int (* let54 let2))
(define-fun let56 () Int g_n11)
(define-fun let57 () Int (* let56 let2))
(define-fun let58 () Int mul_n14)
(define-fun let59 () Int (* let58 let2))
(define-fun let60 () Int e_n4)
(define-fun let61 () Int mul_n13)
(define-fun let62 () Int b_n0)
(define-fun let63 () Int (+ let62 let61 let60 let59 let57 let55 let53 let51 let49 let47 let45 let1))
(define-fun let64 () Int return_n9)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Bool (= (mod (- let65 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let64 let2))
(define-fun let68 () Int (+ let67 let26))
(define-fun let69 () Int is_zero_inv_n16)
(define-fun let70 () Int (* let69 let63))
(define-fun let71 () Bool (= (mod (- let70 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int d_n6)
(define-fun let73 () Int (+ let72 let45))
(define-fun let74 () Int a_n1)
(define-fun let75 () Int (* let74 let73))
(define-fun let76 () Bool (= (mod (- let75 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int i_n7)
(define-fun let78 () Int (* let77 let2))
(define-fun let79 () Int (+ let78 let26))
(define-fun let80 () Int h_n10)
(define-fun let81 () Int (* let80 let79))
(define-fun let82 () Bool (= (mod (- let81 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Bool (and let82 let76 let71 let66))
(define-fun let84 () Bool (= (mod (- let64 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (not let84))
(define-fun let86 () Bool (= (mod (- let80 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Bool (= (mod (- let44 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (= (mod (- let50 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Bool (= (mod (- let54 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Bool (= (mod (- let46 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (= (mod (- let74 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (= (mod (- let60 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (= (mod (- let62 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (= (mod (- let77 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (= (mod (- let56 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (= (mod (- let52 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Bool (= (mod (- let72 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Bool (and let97 let96 let95 let94 let93 let92 let91 let90 let89 let88 let87 let86))
(define-fun let99 () Bool (and let98 let85 let83 let43))
(define-fun let72!p () (Poly Int) (PConst d_n6))
(define-fun let32!p () (Poly Int) (PConst d_n6_alt))
(define-fun let52!p () (Poly Int) (PConst j_n5))
(define-fun let11!p () (Poly Int) (PConst j_n5_alt))
(define-fun let56!p () (Poly Int) (PConst g_n11))
(define-fun let15!p () (Poly Int) (PConst g_n11_alt))
(define-fun let77!p () (Poly Int) (PConst i_n7))
(define-fun let37!p () (Poly Int) (PConst i_n7_alt))
(define-fun let62!p () (Poly Int) (PConst b_n0))
(define-fun let21!p () (Poly Int) (PConst b_n0_alt))
(define-fun let60!p () (Poly Int) (PConst e_n4))
(define-fun let19!p () (Poly Int) (PConst e_n4_alt))
(define-fun let74!p () (Poly Int) (PConst a_n1))
(define-fun let34!p () (Poly Int) (PConst a_n1_alt))
(define-fun let46!p () (Poly Int) (PConst l_n12))
(define-fun let5!p () (Poly Int) (PConst l_n12_alt))
(define-fun let54!p () (Poly Int) (PConst c_n8))
(define-fun let13!p () (Poly Int) (PConst c_n8_alt))
(define-fun let50!p () (Poly Int) (PConst f_n2))
(define-fun let9!p () (Poly Int) (PConst f_n2_alt))
(define-fun let44!p () (Poly Int) (PConst k_n3))
(define-fun let3!p () (Poly Int) (PConst k_n3_alt))
(define-fun let80!p () (Poly Int) (PConst h_n10))
(define-fun let40!p () (Poly Int) (PConst h_n10_alt))
(define-fun let64!p () (Poly Int) (PConst return_n9))
(define-fun let23!p () (Poly Int) (PConst return_n9_alt))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let78!p () (Poly Int) (PMul let77!p let2!p))
(define-fun let26!p () (Poly Int) (PConst 1))
(define-fun let79!p () (Poly Int) (PAdd let78!p let26!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let79!p))
(define-fun let61!p () (Poly Int) (PConst mul_n13))
(define-fun let45!p () (Poly Int) (PMul let44!p let2!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let45!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let73!p))
(define-fun let58!p () (Poly Int) (PConst mul_n14))
(define-fun let69!p () (Poly Int) (PConst is_zero_inv_n16))
(define-fun let59!p () (Poly Int) (PMul let58!p let2!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let2!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let2!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let2!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let2!p))
(define-fun let48!p () (Poly Int) (PConst mul_n15))
(define-fun let49!p () (Poly Int) (PMul let48!p let2!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let2!p))
(define-fun let1!p () (Poly Int) (PConst 6))
(define-fun let63!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let62!p let61!p) let60!p) let59!p) let57!p) let55!p) let53!p) let51!p) let49!p) let47!p) let45!p) let1!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let63!p))
(define-fun let67!p () (Poly Int) (PMul let64!p let2!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let26!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let0!p () (Poly Int) (PConst 0))
(define-fun let38!p () (Poly Int) (PMul let37!p let2!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let26!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let20!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let33!p () (Poly Int) (PAdd let32!p let4!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
(define-fun let17!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let29!p () (Poly Int) (PConst is_zero_inv_n16_alt))
(define-fun let18!p () (Poly Int) (PMul let17!p let2!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let2!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let2!p))
(define-fun let12!p () (Poly Int) (PMul let11!p let2!p))
(define-fun let10!p () (Poly Int) (PMul let9!p let2!p))
(define-fun let7!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let8!p () (Poly Int) (PMul let7!p let2!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let2!p))
(define-fun let22!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let20!p) let19!p) let18!p) let16!p) let14!p) let12!p) let10!p) let8!p) let6!p) let4!p) let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let22!p))
(define-fun let27!p () (Poly Int) (PMul let23!p let2!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let26!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let22!p))
; native part
(assert (>= k_n3_alt 0)) ; native 0
(assert (< k_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= l_n12_alt 0)) ; native 2
(assert (< l_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n15_alt 0)) ; native 4
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= f_n2_alt 0)) ; native 6
(assert (< f_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= j_n5_alt 0)) ; native 8
(assert (< j_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= c_n8_alt 0)) ; native 10
(assert (< c_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= g_n11_alt 0)) ; native 12
(assert (< g_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n14_alt 0)) ; native 14
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= e_n4_alt 0)) ; native 16
(assert (< e_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n13_alt 0)) ; native 18
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_n0_alt 0)) ; native 20
(assert (< b_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= return_n9_alt 0)) ; native 22
(assert (< return_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= is_zero_inv_n16_alt 0)) ; native 24
(assert (< is_zero_inv_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= d_n6_alt 0)) ; native 26
(assert (< d_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_n1_alt 0)) ; native 28
(assert (< a_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= i_n7_alt 0)) ; native 30
(assert (< i_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= h_n10_alt 0)) ; native 32
(assert (< h_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= k_n3 0)) ; native 34
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= l_n12 0)) ; native 36
(assert (< l_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n15 0)) ; native 38
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= f_n2 0)) ; native 40
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= j_n5 0)) ; native 42
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= c_n8 0)) ; native 44
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= g_n11 0)) ; native 46
(assert (< g_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n14 0)) ; native 48
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= e_n4 0)) ; native 50
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n13 0)) ; native 52
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_n0 0)) ; native 54
(assert (< b_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= return_n9 0)) ; native 56
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= is_zero_inv_n16 0)) ; native 58
(assert (< is_zero_inv_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= d_n6 0)) ; native 60
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_n1 0)) ; native 62
(assert (< a_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= i_n7 0)) ; native 64
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= h_n10 0)) ; native 66
(assert (< h_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert let97) ; native 68
(assert let96) ; native 69
(assert let95) ; native 70
(assert let94) ; native 71
(assert let93) ; native 72
(assert let92) ; native 73
(assert let91) ; native 74
(assert let90) ; native 75
(assert let89) ; native 76
(assert let88) ; native 77
(assert let87) ; native 78
(assert let86) ; native 79
(assert let85) ; native 80
(assert let82) ; native 81
(assert let76) ; native 82
(assert let71) ; native 83
(assert let66) ; native 84
(assert let42) ; native 85
(assert let36) ; native 86
(assert let31) ; native 87
(assert let25) ; native 88
; algebraic part
(assert (eqmodP1 let72!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let52!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let56!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let77!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let62!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let60!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let74!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let46!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let54!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let50!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let44!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let80!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (not (eqmodP1 let64!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 80
(assert (eqmodP1 let81!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let75!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let70!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let65!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let41!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let35!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let30!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let24!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(check-sat)
(exit)
