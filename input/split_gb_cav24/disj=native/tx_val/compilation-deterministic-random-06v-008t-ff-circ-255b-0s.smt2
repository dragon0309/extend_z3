; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-06v-008t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 22/22/22/22 disj 0/0/0/0 neg 1/1/1/1 other 60/0/60/0; selectors 0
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
(declare-fun return_n3_alt () Int)
(declare-fun d_n1_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun f_n5_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun b_n4_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun e_n0_alt () Int)
(declare-fun is_zero_n11_alt () Int)
(declare-fun a_n6_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun c_n2_alt () Int)
(declare-fun is_zero_inv_n10_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun return_n3 () Int)
(declare-fun d_n1 () Int)
(declare-fun mul_n12 () Int)
(declare-fun f_n5 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n14 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n7 () Int)
(declare-fun e_n0 () Int)
(declare-fun is_zero_n11 () Int)
(declare-fun a_n6 () Int)
(declare-fun mul_n9 () Int)
(declare-fun c_n2 () Int)
(declare-fun is_zero_inv_n10 () Int)
(declare-fun mul_n8 () Int)
(define-fun let0 () Int return_n3_alt)
(define-fun let1 () Int 1)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int d_n1_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int mul_n12_alt)
(define-fun let6 () Int (* let5 let2))
(define-fun let7 () Int f_n5_alt)
(define-fun let8 () Int (* let7 let2))
(define-fun let9 () Int mul_n13_alt)
(define-fun let10 () Int (+ let9 let8 let6 let4 let1))
(define-fun let11 () Int mul_n14_alt)
(define-fun let12 () Int b_n4_alt)
(define-fun let13 () Int (+ let12 let8 let11))
(define-fun let14 () Int (* let13 let10))
(define-fun let15 () Bool (= (mod (- let14 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int (* let12 let2))
(define-fun let17 () Int (+ let16 let1))
(define-fun let18 () Int 2)
(define-fun let19 () Int (* let7 let18))
(define-fun let20 () Int (* let19 let17))
(define-fun let21 () Bool (= (mod (- let20 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int (+ let5 let3))
(define-fun let23 () Int (* let19 let22))
(define-fun let24 () Bool (= (mod (- let23 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int mul_n7_alt)
(define-fun let26 () Int e_n0_alt)
(define-fun let27 () Int (+ let26 let4 let25))
(define-fun let28 () Int is_zero_n11_alt)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Bool (= (mod (- let29 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (* let28 let2))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int 4)
(define-fun let34 () Int a_n6_alt)
(define-fun let35 () Int (* let34 let2))
(define-fun let36 () Int mul_n9_alt)
(define-fun let37 () Int (* let36 let2))
(define-fun let38 () Int (* let25 let2))
(define-fun let39 () Int c_n2_alt)
(define-fun let40 () Int (* let39 let2))
(define-fun let41 () Int (* let26 let2))
(define-fun let42 () Int (+ let41 let40 let38 let37 let35 let33))
(define-fun let43 () Int is_zero_inv_n10_alt)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Bool (= (mod (- let44 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int mul_n8_alt)
(define-fun let47 () Int (* let46 let3))
(define-fun let48 () Bool (= (mod (- let47 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let34 let12))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (+ let41 let39))
(define-fun let52 () Int (* let26 let51))
(define-fun let53 () Bool (= (mod (- let52 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (and let53 let50 let48 let45 let30 let24 let21 let15))
(define-fun let55 () Int return_n3)
(define-fun let56 () Int d_n1)
(define-fun let57 () Int (* let56 let2))
(define-fun let58 () Int mul_n12)
(define-fun let59 () Int (* let58 let2))
(define-fun let60 () Int f_n5)
(define-fun let61 () Int (* let60 let2))
(define-fun let62 () Int mul_n13)
(define-fun let63 () Int (+ let62 let61 let59 let57 let1))
(define-fun let64 () Int mul_n14)
(define-fun let65 () Int b_n4)
(define-fun let66 () Int (+ let65 let61 let64))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Bool (= (mod (- let67 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let65 let2))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int (* let60 let18))
(define-fun let72 () Int (* let71 let70))
(define-fun let73 () Bool (= (mod (- let72 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (+ let58 let56))
(define-fun let75 () Int (* let71 let74))
(define-fun let76 () Bool (= (mod (- let75 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int mul_n7)
(define-fun let78 () Int e_n0)
(define-fun let79 () Int (+ let78 let57 let77))
(define-fun let80 () Int is_zero_n11)
(define-fun let81 () Int (* let80 let79))
(define-fun let82 () Bool (= (mod (- let81 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let80 let2))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int a_n6)
(define-fun let86 () Int (* let85 let2))
(define-fun let87 () Int mul_n9)
(define-fun let88 () Int (* let87 let2))
(define-fun let89 () Int (* let77 let2))
(define-fun let90 () Int c_n2)
(define-fun let91 () Int (* let90 let2))
(define-fun let92 () Int (* let78 let2))
(define-fun let93 () Int (+ let92 let91 let89 let88 let86 let33))
(define-fun let94 () Int is_zero_inv_n10)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Bool (= (mod (- let95 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int mul_n8)
(define-fun let98 () Int (* let97 let56))
(define-fun let99 () Bool (= (mod (- let98 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let85 let65))
(define-fun let101 () Bool (= (mod (- let100 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (+ let92 let90))
(define-fun let103 () Int (* let78 let102))
(define-fun let104 () Bool (= (mod (- let103 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let101 let99 let96 let82 let76 let73 let68))
(define-fun let106 () Bool (= (mod (- let55 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (not let106))
(define-fun let108 () Bool (= (mod (- let56 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let65 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (= (mod (- let85 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (= (mod (- let78 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Bool (= (mod (- let60 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Bool (= (mod (- let90 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let112 let111 let110 let109 let108))
(define-fun let115 () Bool (and let114 let107 let105 let54))
(define-fun let90!p () (Poly Int) (PConst c_n2))
(define-fun let39!p () (Poly Int) (PConst c_n2_alt))
(define-fun let60!p () (Poly Int) (PConst f_n5))
(define-fun let7!p () (Poly Int) (PConst f_n5_alt))
(define-fun let78!p () (Poly Int) (PConst e_n0))
(define-fun let26!p () (Poly Int) (PConst e_n0_alt))
(define-fun let85!p () (Poly Int) (PConst a_n6))
(define-fun let34!p () (Poly Int) (PConst a_n6_alt))
(define-fun let65!p () (Poly Int) (PConst b_n4))
(define-fun let12!p () (Poly Int) (PConst b_n4_alt))
(define-fun let56!p () (Poly Int) (PConst d_n1))
(define-fun let3!p () (Poly Int) (PConst d_n1_alt))
(define-fun let55!p () (Poly Int) (PConst return_n3))
(define-fun let0!p () (Poly Int) (PConst return_n3_alt))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let92!p () (Poly Int) (PMul let78!p let2!p))
(define-fun let102!p () (Poly Int) (PAdd let92!p let90!p))
(define-fun let103!p () (Poly Int) (PMul let78!p let102!p))
(define-fun let77!p () (Poly Int) (PConst mul_n7))
(define-fun let100!p () (Poly Int) (PMul let85!p let65!p))
(define-fun let97!p () (Poly Int) (PConst mul_n8))
(define-fun let98!p () (Poly Int) (PMul let97!p let56!p))
(define-fun let87!p () (Poly Int) (PConst mul_n9))
(define-fun let94!p () (Poly Int) (PConst is_zero_inv_n10))
(define-fun let91!p () (Poly Int) (PMul let90!p let2!p))
(define-fun let89!p () (Poly Int) (PMul let77!p let2!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let2!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let2!p))
(define-fun let33!p () (Poly Int) (PConst 4))
(define-fun let93!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let92!p let91!p) let89!p) let88!p) let86!p) let33!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let93!p))
(define-fun let80!p () (Poly Int) (PConst is_zero_n11))
(define-fun let83!p () (Poly Int) (PMul let80!p let2!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let84!p () (Poly Int) (PAdd let83!p let1!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let2!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let57!p) let77!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let79!p))
(define-fun let58!p () (Poly Int) (PConst mul_n12))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let71!p () (Poly Int) (PMul let60!p let18!p))
(define-fun let74!p () (Poly Int) (PAdd let58!p let56!p))
(define-fun let75!p () (Poly Int) (PMul let71!p let74!p))
(define-fun let62!p () (Poly Int) (PConst mul_n13))
(define-fun let69!p () (Poly Int) (PMul let65!p let2!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let1!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let70!p))
(define-fun let64!p () (Poly Int) (PConst mul_n14))
(define-fun let61!p () (Poly Int) (PMul let60!p let2!p))
(define-fun let66!p () (Poly Int) (PAdd (PAdd let65!p let61!p) let64!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let2!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let62!p let61!p) let59!p) let57!p) let1!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let41!p () (Poly Int) (PMul let26!p let2!p))
(define-fun let51!p () (Poly Int) (PAdd let41!p let39!p))
(define-fun let52!p () (Poly Int) (PMul let26!p let51!p))
(define-fun let25!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let49!p () (Poly Int) (PMul let34!p let12!p))
(define-fun let46!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let47!p () (Poly Int) (PMul let46!p let3!p))
(define-fun let36!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let43!p () (Poly Int) (PConst is_zero_inv_n10_alt))
(define-fun let40!p () (Poly Int) (PMul let39!p let2!p))
(define-fun let38!p () (Poly Int) (PMul let25!p let2!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let2!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let2!p))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let41!p let40!p) let38!p) let37!p) let35!p) let33!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let28!p () (Poly Int) (PConst is_zero_n11_alt))
(define-fun let31!p () (Poly Int) (PMul let28!p let2!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let26!p let4!p) let25!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let5!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let19!p () (Poly Int) (PMul let7!p let18!p))
(define-fun let22!p () (Poly Int) (PAdd let5!p let3!p))
(define-fun let23!p () (Poly Int) (PMul let19!p let22!p))
(define-fun let9!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let16!p () (Poly Int) (PMul let12!p let2!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let1!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let17!p))
(define-fun let11!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let8!p () (Poly Int) (PMul let7!p let2!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let8!p) let11!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let2!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let9!p let8!p) let6!p) let4!p) let1!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let10!p))
; native part
(assert (>= return_n3_alt 0)) ; native 0
(assert (< return_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= d_n1_alt 0)) ; native 2
(assert (< d_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n12_alt 0)) ; native 4
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= f_n5_alt 0)) ; native 6
(assert (< f_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n13_alt 0)) ; native 8
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n14_alt 0)) ; native 10
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_n4_alt 0)) ; native 12
(assert (< b_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n7_alt 0)) ; native 14
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= e_n0_alt 0)) ; native 16
(assert (< e_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= is_zero_n11_alt 0)) ; native 18
(assert (< is_zero_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_n6_alt 0)) ; native 20
(assert (< a_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n9_alt 0)) ; native 22
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= c_n2_alt 0)) ; native 24
(assert (< c_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= is_zero_inv_n10_alt 0)) ; native 26
(assert (< is_zero_inv_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n8_alt 0)) ; native 28
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= return_n3 0)) ; native 30
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= d_n1 0)) ; native 32
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n12 0)) ; native 34
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= f_n5 0)) ; native 36
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n13 0)) ; native 38
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n14 0)) ; native 40
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_n4 0)) ; native 42
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n7 0)) ; native 44
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= e_n0 0)) ; native 46
(assert (< e_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_n11 0)) ; native 48
(assert (< is_zero_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_n6 0)) ; native 50
(assert (< a_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n9 0)) ; native 52
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= c_n2 0)) ; native 54
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= is_zero_inv_n10 0)) ; native 56
(assert (< is_zero_inv_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n8 0)) ; native 58
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let113) ; native 60
(assert let112) ; native 61
(assert let111) ; native 62
(assert let110) ; native 63
(assert let109) ; native 64
(assert let108) ; native 65
(assert let107) ; native 66
(assert let104) ; native 67
(assert let101) ; native 68
(assert let99) ; native 69
(assert let96) ; native 70
(assert let82) ; native 71
(assert let76) ; native 72
(assert let73) ; native 73
(assert let68) ; native 74
(assert let53) ; native 75
(assert let50) ; native 76
(assert let48) ; native 77
(assert let45) ; native 78
(assert let30) ; native 79
(assert let24) ; native 80
(assert let21) ; native 81
(assert let15) ; native 82
; algebraic part
(assert (eqmodP1 let90!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let60!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let78!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let85!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let65!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let56!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (not (eqmodP1 let55!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 66
(assert (eqmodP1 let103!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let100!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let98!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let95!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let81!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let75!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let72!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let67!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let52!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let49!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let47!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let44!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let29!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let23!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let20!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let14!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(check-sat)
(exit)
