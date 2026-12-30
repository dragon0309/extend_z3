; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun fresh_pf11_div_r_bit0 () Int)
(declare-fun fresh_pf3_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf15_cmp_bit1 () Int)
(declare-fun fresh_pf13_is_zero () Int)
(declare-fun fresh_pf9_div_r () Int)
(declare-fun fresh_pf14_cmp_bit0 () Int)
(declare-fun fresh_pf8_div_q () Int)
(declare-fun fresh_pf12_is_zero_inv () Int)
(declare-fun fresh_pf10_div_q_bit0 () Int)
(declare-fun fresh_pf7_cmp_bit1 () Int)
(declare-fun fresh_pf5_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf6_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf4_is_zero_inv () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int fresh_pf11_div_r_bit0)
(define-fun let1 () Int fresh_pf3_div_r_bit0)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 0)
(define-fun let11 () Int fresh_pf15_cmp_bit1)
(define-fun let12 () Int 1)
(define-fun let13 () Int fresh_pf13_is_zero)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let12))
(define-fun let16 () Int (* let15 let11))
(define-fun let17 () Bool (= (mod (- let16 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int 2)
(define-fun let19 () Int (- let3))
(define-fun let20 () Int fresh_pf9_div_r)
(define-fun let21 () Int (+ let20 let19 let18))
(define-fun let22 () Int (* let11 let18))
(define-fun let23 () Int fresh_pf14_cmp_bit0)
(define-fun let24 () Int (+ let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let11 let11))
(define-fun let27 () Bool (= (mod (- let26 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let23 let23))
(define-fun let29 () Bool (= (mod (- let28 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let31 () Int fresh_pf8_div_q)
(define-fun let32 () Int (+ let31 let30))
(define-fun let33 () Int (* let13 let32))
(define-fun let34 () Bool (= (mod (- let33 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int fresh_pf12_is_zero_inv)
(define-fun let36 () Int (* let35 let32))
(define-fun let37 () Bool (= (mod (- let36 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (- let20))
(define-fun let39 () Int (+ let6 let38))
(define-fun let40 () Int (* let31 let3))
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (= (mod (- let0 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let0 let0))
(define-fun let44 () Bool (= (mod (- let43 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int fresh_pf10_div_q_bit0)
(define-fun let46 () Bool (= (mod (- let45 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let45 let45))
(define-fun let48 () Bool (= (mod (- let47 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Bool (and let48 let46 let44 let42 let41 let37 let34 let29 let27 let25 let17))
(define-fun let50 () Int fresh_pf7_cmp_bit1)
(define-fun let51 () Int fresh_pf5_is_zero)
(define-fun let52 () Int (- let51))
(define-fun let53 () Int (+ let52 let12))
(define-fun let54 () Int (* let53 let50))
(define-fun let55 () Bool (= (mod (- let54 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (- let4))
(define-fun let57 () Int fresh_pf1_div_r)
(define-fun let58 () Int (+ let57 let56 let18))
(define-fun let59 () Int (* let50 let18))
(define-fun let60 () Int fresh_pf6_cmp_bit0)
(define-fun let61 () Int (+ let60 let59))
(define-fun let62 () Bool (= (mod (- let61 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let50 let50))
(define-fun let64 () Bool (= (mod (- let63 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let60 let60))
(define-fun let66 () Bool (= (mod (- let65 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int fresh_pf0_div_q)
(define-fun let68 () Int (+ let67 let30))
(define-fun let69 () Int (* let51 let68))
(define-fun let70 () Bool (= (mod (- let69 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf4_is_zero_inv)
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Bool (= (mod (- let72 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (- let57))
(define-fun let75 () Int (+ let7 let74))
(define-fun let76 () Int (* let67 let4))
(define-fun let77 () Bool (= (mod (- let76 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (= (mod (- let1 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let1 let1))
(define-fun let80 () Bool (= (mod (- let79 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf2_div_q_bit0)
(define-fun let82 () Bool (= (mod (- let81 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let81 let81))
(define-fun let84 () Bool (= (mod (- let83 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let82 let80 let78 let77 let73 let70 let66 let64 let62 let55))
(define-fun let86 () Bool (and let85 let49 let9))
(define-fun let87 () Bool (=> let86 let2))
(define-fun let88 () Bool (not let87))
(define-fun let81!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let83!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let1!p () (Poly Int) (PConst fresh_pf3_div_r_bit0))
(define-fun let79!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let76!p () (Poly Int) (PMul let67!p let4!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let74!p () (Poly Int) (PNeg let57!p))
(define-fun let75!p () (Poly Int) (PAdd let7!p let74!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf4_is_zero_inv))
(define-fun let30!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let68!p () (Poly Int) (PAdd let67!p let30!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf5_is_zero))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let12!p () (Poly Int) (PConst 1))
(define-fun let53!p () (Poly Int) (PAdd let52!p let12!p))
(define-fun let69!p () (Poly Int) (PMul let51!p let68!p))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let60!p () (Poly Int) (PConst fresh_pf6_cmp_bit0))
(define-fun let65!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf7_cmp_bit1))
(define-fun let63!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let59!p () (Poly Int) (PMul let50!p let18!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let59!p))
(define-fun let56!p () (Poly Int) (PNeg let4!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let57!p let56!p) let18!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let50!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf10_div_q_bit0))
(define-fun let47!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf8_div_q))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_div_r_bit0))
(define-fun let43!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf9_div_r))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let40!p () (Poly Int) (PMul let31!p let3!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let38!p () (Poly Int) (PNeg let20!p))
(define-fun let39!p () (Poly Int) (PAdd let6!p let38!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf12_is_zero_inv))
(define-fun let32!p () (Poly Int) (PAdd let31!p let30!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let32!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf13_is_zero))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let12!p))
(define-fun let33!p () (Poly Int) (PMul let13!p let32!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf14_cmp_bit0))
(define-fun let28!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf15_cmp_bit1))
(define-fun let26!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let22!p () (Poly Int) (PMul let11!p let18!p))
(define-fun let24!p () (Poly Int) (PAdd let23!p let22!p))
(define-fun let19!p () (Poly Int) (PNeg let3!p))
(define-fun let21!p () (Poly Int) (PAdd (PAdd let20!p let19!p) let18!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let11!p))
; native part
(assert (>= fresh_pf11_div_r_bit0 0)) ; native 0
(assert (< fresh_pf11_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_div_r_bit0 0)) ; native 2
(assert (< fresh_pf3_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf15_cmp_bit1 0)) ; native 12
(assert (< fresh_pf15_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf13_is_zero 0)) ; native 14
(assert (< fresh_pf13_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_div_r 0)) ; native 16
(assert (< fresh_pf9_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf14_cmp_bit0 0)) ; native 18
(assert (< fresh_pf14_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf8_div_q 0)) ; native 20
(assert (< fresh_pf8_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf12_is_zero_inv 0)) ; native 22
(assert (< fresh_pf12_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_div_q_bit0 0)) ; native 24
(assert (< fresh_pf10_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf7_cmp_bit1 0)) ; native 26
(assert (< fresh_pf7_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf5_is_zero 0)) ; native 28
(assert (< fresh_pf5_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf1_div_r 0)) ; native 30
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf6_cmp_bit0 0)) ; native 32
(assert (< fresh_pf6_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_div_q 0)) ; native 34
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf4_is_zero_inv 0)) ; native 36
(assert (< fresh_pf4_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 38
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let84) ; native 40
(assert let82) ; native 41
(assert let80) ; native 42
(assert let78) ; native 43
(assert let77) ; native 44
(assert let73) ; native 45
(assert let70) ; native 46
(assert let66) ; native 47
(assert let64) ; native 48
(assert let62) ; native 49
(assert let55) ; native 50
(assert let48) ; native 51
(assert let46) ; native 52
(assert let44) ; native 53
(assert let42) ; native 54
(assert let41) ; native 55
(assert let37) ; native 56
(assert let34) ; native 57
(assert let29) ; native 58
(assert let27) ; native 59
(assert let25) ; native 60
(assert let17) ; native 61
(assert let8) ; native 62
(assert let5) ; native 63
(assert (not let2)) ; native 64
; algebraic part
(assert (eqmodP1 let83!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let81!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let79!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let1!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let76!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let72!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let69!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let65!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let63!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let61!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let54!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let47!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let45!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let43!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let0!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let36!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let33!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let28!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let26!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let24!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let16!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 64
(check-sat)
(exit)
