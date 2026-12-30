; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 11/11/11/11 disj 0/0/0/0 neg 1/1/1/1 other 16/0/16/0; selectors 3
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
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun b () (_ BitVec 1))
(declare-fun a () (_ BitVec 1))
(declare-fun fresh_pf7_cmp_bit1 () Int)
(declare-fun fresh_pf5_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf6_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf4_is_zero_inv () Int)
(declare-fun fresh_pf3_div_r_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(define-fun let0 () Int fresh_pf2_div_q_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 1) b)
(define-fun let5 () (_ BitVec 1) a)
(define-fun let6 () (_ BitVec 1) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf7_cmp_bit1)
(define-fun let12 () Int fresh_pf5_is_zero)
(define-fun let13 () Int (- let12))
(define-fun let14 () Int (+ let13 let2))
(define-fun let15 () Int (* let14 let11))
(define-fun let16 () Bool (= (mod (- let15 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int 2)
(define-fun let18 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let19 () Bool (= let18 let3))
(define-fun let20 () Int (ite let19 let2 let1))
(define-fun let21 () Int (- let20))
(define-fun let22 () Int fresh_pf1_div_r)
(define-fun let23 () Int (+ let22 let21 let17))
(define-fun let24 () Int (* let11 let17))
(define-fun let25 () Int fresh_pf6_cmp_bit0)
(define-fun let26 () Int (+ let25 let24))
(define-fun let27 () Bool (= (mod (- let26 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let11 let11))
(define-fun let29 () Bool (= (mod (- let28 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let25 let25))
(define-fun let31 () Bool (= (mod (- let30 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let33 () Int fresh_pf0_div_q)
(define-fun let34 () Int (+ let33 let32))
(define-fun let35 () Int (* let12 let34))
(define-fun let36 () Bool (= (mod (- let35 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int fresh_pf4_is_zero_inv)
(define-fun let38 () Int (* let37 let34))
(define-fun let39 () Bool (= (mod (- let38 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (- let22))
(define-fun let41 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let42 () Bool (= let41 let3))
(define-fun let43 () Int (ite let42 let2 let1))
(define-fun let44 () Int (+ let43 let40))
(define-fun let45 () Int (* let33 let20))
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int fresh_pf3_div_r_bit0)
(define-fun let48 () Bool (= (mod (- let47 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let47 let47))
(define-fun let50 () Bool (= (mod (- let49 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (= (mod (- let0 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let0 let0))
(define-fun let53 () Bool (= (mod (- let52 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (and let53 let51 let50 let48 let46 let39 let36 let31 let29 let27 let16))
(define-fun let55 () Bool (=> let54 let10))
(define-fun let56 () Bool (not let55))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let52!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let47!p () (Poly Int) (PConst fresh_pf3_div_r_bit0))
(define-fun let49!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let45!p () (Poly Int) (PMul let33!p let20!p))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let40!p () (Poly Int) (PNeg let22!p))
(define-fun let44!p () (Poly Int) (PAdd let43!p let40!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf4_is_zero_inv))
(define-fun let32!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let34!p () (Poly Int) (PAdd let33!p let32!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let34!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf5_is_zero))
(define-fun let13!p () (Poly Int) (PNeg let12!p))
(define-fun let14!p () (Poly Int) (PAdd let13!p let2!p))
(define-fun let35!p () (Poly Int) (PMul let12!p let34!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf6_cmp_bit0))
(define-fun let30!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf7_cmp_bit1))
(define-fun let28!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let17!p () (Poly Int) (PConst 2))
(define-fun let24!p () (Poly Int) (PMul let11!p let17!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let24!p))
(define-fun let21!p () (Poly Int) (PNeg let20!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd let22!p let21!p) let17!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let11!p))
(define-fun let9!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
; native part
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 0
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_cmp_bit1 0)) ; native 2
(assert (< fresh_pf7_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf5_is_zero 0)) ; native 4
(assert (< fresh_pf5_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf1_div_r 0)) ; native 6
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_cmp_bit0 0)) ; native 8
(assert (< fresh_pf6_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_div_q 0)) ; native 10
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf4_is_zero_inv 0)) ; native 12
(assert (< fresh_pf4_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_div_r_bit0 0)) ; native 14
(assert (< fresh_pf3_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let53) ; native 16
(assert let51) ; native 17
(assert let50) ; native 18
(assert let48) ; native 19
(assert let46) ; native 20
(assert let39) ; native 21
(assert let36) ; native 22
(assert let31) ; native 23
(assert let29) ; native 24
(assert let27) ; native 25
(assert let16) ; native 26
(assert (not let10)) ; native 27
; selector definitions
(assert (= sel_1 (ite let19 1 0))) ; def sel_1
(assert (= sel_2 (ite let42 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
; algebraic part
(assert (eqmodP1 let52!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let0!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let49!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let47!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let45!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let38!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let35!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let30!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let28!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let26!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let15!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (not (eqmodP1 let9!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 27
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(check-sat)
(exit)
