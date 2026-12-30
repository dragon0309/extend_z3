; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 4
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
(declare-fun b () (_ BitVec 2))
(declare-fun a () (_ BitVec 2))
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () (_ BitVec 2) b)
(define-fun let1 () (_ BitVec 2) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 2)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let17 () Bool (= let16 let12))
(define-fun let18 () Int (ite let17 let4 let10))
(define-fun let19 () Int (+ let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let11 let10))
(define-fun let24 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let25 () Bool (= let24 let12))
(define-fun let26 () Int (ite let25 let4 let10))
(define-fun let27 () Int (+ let26 let23))
(define-fun let28 () Int (+ let27 let20))
(define-fun let29 () Int (* let3 let28))
(define-fun let30 () Bool (= (mod (- let29 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (- let3))
(define-fun let32 () Int (+ let31 let4))
(define-fun let33 () Int fresh_pf0_is_zero_inv)
(define-fun let34 () Int (* let33 let28))
(define-fun let35 () Bool (= (mod (- let34 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let30))
(define-fun let37 () Bool (=> let36 let9))
(define-fun let38 () Bool (not let37))
(define-fun let33!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 2))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_2) let11!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd let26!p let23!p))
(define-fun let18!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_4) let11!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let20!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let28!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let31!p () (Poly Int) (PNeg let3!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let4!p))
(define-fun let29!p () (Poly Int) (PMul let3!p let28!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let35) ; native 4
(assert let30) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let25 1 0))) ; def sel_1
(assert (= sel_2 (ite let22 1 0))) ; def sel_2
(assert (= sel_3 (ite let17 1 0))) ; def sel_3
(assert (= sel_4 (ite let14 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let34!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let29!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
