; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-12v-002t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun is_zero_n14_alt () Int)
(declare-fun h_n9_alt () Int)
(declare-fun i_n7_alt () Int)
(declare-fun f_n2_alt () Int)
(declare-fun j_n5_alt () Int)
(declare-fun c_n8_alt () Int)
(declare-fun return_n10_alt () Int)
(declare-fun is_zero_inv_n15_alt () Int)
(declare-fun a_n12_alt () Int)
(declare-fun d_n6_alt () Int)
(declare-fun l_n1_alt () Int)
(declare-fun e_n4_alt () Int)
(declare-fun b_n11_alt () Int)
(declare-fun g_n0_alt () Int)
(declare-fun is_zero_inv_n13_alt () Int)
(declare-fun k_n3 () Int)
(declare-fun is_zero_n14 () Int)
(declare-fun h_n9 () Int)
(declare-fun i_n7 () Int)
(declare-fun f_n2 () Int)
(declare-fun j_n5 () Int)
(declare-fun c_n8 () Int)
(declare-fun return_n10 () Int)
(declare-fun is_zero_inv_n15 () Int)
(declare-fun a_n12 () Int)
(declare-fun d_n6 () Int)
(declare-fun l_n1 () Int)
(declare-fun e_n4 () Int)
(declare-fun b_n11 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n13 () Int)
(define-fun let0 () Int 0)
(define-fun let1 () Int 7)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int k_n3_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int is_zero_n14_alt)
(define-fun let6 () Int (* let5 let2))
(define-fun let7 () Int h_n9_alt)
(define-fun let8 () Int (* let7 let2))
(define-fun let9 () Int i_n7_alt)
(define-fun let10 () Int (* let9 let2))
(define-fun let11 () Int f_n2_alt)
(define-fun let12 () Int (* let11 let2))
(define-fun let13 () Int j_n5_alt)
(define-fun let14 () Int (* let13 let2))
(define-fun let15 () Int c_n8_alt)
(define-fun let16 () Int (* let15 let2))
(define-fun let17 () Int (+ let16 let14 let12 let10 let8 let6 let4 let1))
(define-fun let18 () Int return_n10_alt)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int 1)
(define-fun let22 () Int (* let18 let2))
(define-fun let23 () Int (+ let22 let21))
(define-fun let24 () Int is_zero_inv_n15_alt)
(define-fun let25 () Int (* let24 let17))
(define-fun let26 () Bool (= (mod (- let25 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int 6)
(define-fun let28 () Int a_n12_alt)
(define-fun let29 () Int (* let28 let2))
(define-fun let30 () Int d_n6_alt)
(define-fun let31 () Int (* let30 let2))
(define-fun let32 () Int l_n1_alt)
(define-fun let33 () Int (* let32 let2))
(define-fun let34 () Int e_n4_alt)
(define-fun let35 () Int (* let34 let2))
(define-fun let36 () Int b_n11_alt)
(define-fun let37 () Int (* let36 let2))
(define-fun let38 () Int g_n0_alt)
(define-fun let39 () Int (* let38 let2))
(define-fun let40 () Int (+ let39 let37 let35 let33 let31 let29 let27))
(define-fun let41 () Int (* let5 let40))
(define-fun let42 () Bool (= (mod (- let41 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (+ let6 let21))
(define-fun let44 () Int is_zero_inv_n13_alt)
(define-fun let45 () Int (* let44 let40))
(define-fun let46 () Bool (= (mod (- let45 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (and let46 let42 let26 let20))
(define-fun let48 () Int k_n3)
(define-fun let49 () Int (* let48 let2))
(define-fun let50 () Int is_zero_n14)
(define-fun let51 () Int (* let50 let2))
(define-fun let52 () Int h_n9)
(define-fun let53 () Int (* let52 let2))
(define-fun let54 () Int i_n7)
(define-fun let55 () Int (* let54 let2))
(define-fun let56 () Int f_n2)
(define-fun let57 () Int (* let56 let2))
(define-fun let58 () Int j_n5)
(define-fun let59 () Int (* let58 let2))
(define-fun let60 () Int c_n8)
(define-fun let61 () Int (* let60 let2))
(define-fun let62 () Int (+ let61 let59 let57 let55 let53 let51 let49 let1))
(define-fun let63 () Int return_n10)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Bool (= (mod (- let64 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let63 let2))
(define-fun let67 () Int (+ let66 let21))
(define-fun let68 () Int is_zero_inv_n15)
(define-fun let69 () Int (* let68 let62))
(define-fun let70 () Bool (= (mod (- let69 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int a_n12)
(define-fun let72 () Int (* let71 let2))
(define-fun let73 () Int d_n6)
(define-fun let74 () Int (* let73 let2))
(define-fun let75 () Int l_n1)
(define-fun let76 () Int (* let75 let2))
(define-fun let77 () Int e_n4)
(define-fun let78 () Int (* let77 let2))
(define-fun let79 () Int b_n11)
(define-fun let80 () Int (* let79 let2))
(define-fun let81 () Int g_n0)
(define-fun let82 () Int (* let81 let2))
(define-fun let83 () Int (+ let82 let80 let78 let76 let74 let72 let27))
(define-fun let84 () Int (* let50 let83))
(define-fun let85 () Bool (= (mod (- let84 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (+ let51 let21))
(define-fun let87 () Int is_zero_inv_n13)
(define-fun let88 () Int (* let87 let83))
(define-fun let89 () Bool (= (mod (- let88 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Bool (and let89 let85 let70 let65))
(define-fun let91 () Bool (= (mod (- let63 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (not let91))
(define-fun let93 () Bool (= (mod (- let75 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (= (mod (- let48 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Bool (= (mod (- let73 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (= (mod (- let54 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Bool (= (mod (- let60 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Bool (= (mod (- let71 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Bool (= (mod (- let58 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (= (mod (- let79 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (= (mod (- let56 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Bool (= (mod (- let81 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Bool (= (mod (- let77 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Bool (= (mod (- let52 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let103 let102 let101 let100 let99 let98 let97 let96 let95 let94 let93))
(define-fun let106 () Bool (and let105 let92 let90 let47))
(define-fun let52!p () (Poly Int) (PConst h_n9))
(define-fun let7!p () (Poly Int) (PConst h_n9_alt))
(define-fun let77!p () (Poly Int) (PConst e_n4))
(define-fun let34!p () (Poly Int) (PConst e_n4_alt))
(define-fun let81!p () (Poly Int) (PConst g_n0))
(define-fun let38!p () (Poly Int) (PConst g_n0_alt))
(define-fun let56!p () (Poly Int) (PConst f_n2))
(define-fun let11!p () (Poly Int) (PConst f_n2_alt))
(define-fun let79!p () (Poly Int) (PConst b_n11))
(define-fun let36!p () (Poly Int) (PConst b_n11_alt))
(define-fun let58!p () (Poly Int) (PConst j_n5))
(define-fun let13!p () (Poly Int) (PConst j_n5_alt))
(define-fun let71!p () (Poly Int) (PConst a_n12))
(define-fun let28!p () (Poly Int) (PConst a_n12_alt))
(define-fun let60!p () (Poly Int) (PConst c_n8))
(define-fun let15!p () (Poly Int) (PConst c_n8_alt))
(define-fun let54!p () (Poly Int) (PConst i_n7))
(define-fun let9!p () (Poly Int) (PConst i_n7_alt))
(define-fun let73!p () (Poly Int) (PConst d_n6))
(define-fun let30!p () (Poly Int) (PConst d_n6_alt))
(define-fun let48!p () (Poly Int) (PConst k_n3))
(define-fun let3!p () (Poly Int) (PConst k_n3_alt))
(define-fun let75!p () (Poly Int) (PConst l_n1))
(define-fun let32!p () (Poly Int) (PConst l_n1_alt))
(define-fun let63!p () (Poly Int) (PConst return_n10))
(define-fun let18!p () (Poly Int) (PConst return_n10_alt))
(define-fun let87!p () (Poly Int) (PConst is_zero_inv_n13))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let82!p () (Poly Int) (PMul let81!p let2!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let2!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let2!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let2!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let2!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let2!p))
(define-fun let27!p () (Poly Int) (PConst 6))
(define-fun let83!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let82!p let80!p) let78!p) let76!p) let74!p) let72!p) let27!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let83!p))
(define-fun let50!p () (Poly Int) (PConst is_zero_n14))
(define-fun let51!p () (Poly Int) (PMul let50!p let2!p))
(define-fun let21!p () (Poly Int) (PConst 1))
(define-fun let86!p () (Poly Int) (PAdd let51!p let21!p))
(define-fun let84!p () (Poly Int) (PMul let50!p let83!p))
(define-fun let0!p () (Poly Int) (PConst 0))
(define-fun let68!p () (Poly Int) (PConst is_zero_inv_n15))
(define-fun let61!p () (Poly Int) (PMul let60!p let2!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let2!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let2!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let2!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let2!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let2!p))
(define-fun let1!p () (Poly Int) (PConst 7))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let59!p) let57!p) let55!p) let53!p) let51!p) let49!p) let1!p))
(define-fun let69!p () (Poly Int) (PMul let68!p let62!p))
(define-fun let66!p () (Poly Int) (PMul let63!p let2!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let21!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let44!p () (Poly Int) (PConst is_zero_inv_n13_alt))
(define-fun let39!p () (Poly Int) (PMul let38!p let2!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let2!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let2!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let2!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let2!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let2!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let39!p let37!p) let35!p) let33!p) let31!p) let29!p) let27!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let40!p))
(define-fun let5!p () (Poly Int) (PConst is_zero_n14_alt))
(define-fun let6!p () (Poly Int) (PMul let5!p let2!p))
(define-fun let43!p () (Poly Int) (PAdd let6!p let21!p))
(define-fun let41!p () (Poly Int) (PMul let5!p let40!p))
(define-fun let24!p () (Poly Int) (PConst is_zero_inv_n15_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let2!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let2!p))
(define-fun let12!p () (Poly Int) (PMul let11!p let2!p))
(define-fun let10!p () (Poly Int) (PMul let9!p let2!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let2!p))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let17!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let16!p let14!p) let12!p) let10!p) let8!p) let6!p) let4!p) let1!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let17!p))
(define-fun let22!p () (Poly Int) (PMul let18!p let2!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let21!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
; native part
(assert (>= k_n3_alt 0)) ; native 0
(assert (< k_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= is_zero_n14_alt 0)) ; native 2
(assert (< is_zero_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= h_n9_alt 0)) ; native 4
(assert (< h_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= i_n7_alt 0)) ; native 6
(assert (< i_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= f_n2_alt 0)) ; native 8
(assert (< f_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= j_n5_alt 0)) ; native 10
(assert (< j_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n8_alt 0)) ; native 12
(assert (< c_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= return_n10_alt 0)) ; native 14
(assert (< return_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= is_zero_inv_n15_alt 0)) ; native 16
(assert (< is_zero_inv_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_n12_alt 0)) ; native 18
(assert (< a_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= d_n6_alt 0)) ; native 20
(assert (< d_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= l_n1_alt 0)) ; native 22
(assert (< l_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= e_n4_alt 0)) ; native 24
(assert (< e_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_n11_alt 0)) ; native 26
(assert (< b_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= g_n0_alt 0)) ; native 28
(assert (< g_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= is_zero_inv_n13_alt 0)) ; native 30
(assert (< is_zero_inv_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= k_n3 0)) ; native 32
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= is_zero_n14 0)) ; native 34
(assert (< is_zero_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= h_n9 0)) ; native 36
(assert (< h_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= i_n7 0)) ; native 38
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= f_n2 0)) ; native 40
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= j_n5 0)) ; native 42
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= c_n8 0)) ; native 44
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= return_n10 0)) ; native 46
(assert (< return_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_inv_n15 0)) ; native 48
(assert (< is_zero_inv_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_n12 0)) ; native 50
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= d_n6 0)) ; native 52
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= l_n1 0)) ; native 54
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= e_n4 0)) ; native 56
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_n11 0)) ; native 58
(assert (< b_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= g_n0 0)) ; native 60
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= is_zero_inv_n13 0)) ; native 62
(assert (< is_zero_inv_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let104) ; native 64
(assert let103) ; native 65
(assert let102) ; native 66
(assert let101) ; native 67
(assert let100) ; native 68
(assert let99) ; native 69
(assert let98) ; native 70
(assert let97) ; native 71
(assert let96) ; native 72
(assert let95) ; native 73
(assert let94) ; native 74
(assert let93) ; native 75
(assert let92) ; native 76
(assert let89) ; native 77
(assert let85) ; native 78
(assert let70) ; native 79
(assert let65) ; native 80
(assert let46) ; native 81
(assert let42) ; native 82
(assert let26) ; native 83
(assert let20) ; native 84
; algebraic part
(assert (eqmodP1 let52!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let77!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let81!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let56!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let79!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let58!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let71!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let60!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let54!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let73!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let48!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let75!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (not (eqmodP1 let63!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 76
(assert (eqmodP1 let88!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let84!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let69!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let64!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let45!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let41!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let25!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let19!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(check-sat)
(exit)
