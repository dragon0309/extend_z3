; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/1/1/1 other 2/0/2/0; selectors 3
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
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b () (_ BitVec 1))
(declare-fun a () (_ BitVec 1))
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(define-fun let0 () Int fresh_pf0_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 1) b)
(define-fun let5 () (_ BitVec 1) a)
(define-fun let6 () (_ BitVec 1) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let12 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Int (+ let14 let11))
(define-fun let16 () Int (* let14 let15))
(define-fun let17 () Int (+ let14 let16))
(define-fun let18 () Int (- let17))
(define-fun let19 () Int (+ let14 let18))
(define-fun let20 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let21 () Bool (= let20 let3))
(define-fun let22 () Int (ite let21 let2 let1))
(define-fun let23 () Int (* let22 let19))
(define-fun let24 () Int (+ let23 let17))
(define-fun let25 () Bool (= (mod (- let0 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let0 let0))
(define-fun let27 () Bool (= (mod (- let26 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let25))
(define-fun let29 () Bool (=> let28 let10))
(define-fun let30 () Bool (not let29))
(define-fun let0!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let26!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let22!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let14!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let15!p () (Poly Int) (PAdd let14!p let11!p))
(define-fun let16!p () (Poly Int) (PMul let14!p let15!p))
(define-fun let17!p () (Poly Int) (PAdd let14!p let16!p))
(define-fun let18!p () (Poly Int) (PNeg let17!p))
(define-fun let19!p () (Poly Int) (PAdd let14!p let18!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let19!p))
(define-fun let24!p () (Poly Int) (PAdd let23!p let17!p))
(define-fun let9!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
; native part
(assert (>= fresh_pf0_shift_bit0 0)) ; native 0
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert let27) ; native 2
(assert let25) ; native 3
(assert (not let10)) ; native 4
; selector definitions
(assert (= sel_1 (ite let21 1 0))) ; def sel_1
(assert (= sel_2 (ite let13 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
; algebraic part
(assert (eqmodP1 let26!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 2
(assert (eqmodP1 let0!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 3
(assert (not (eqmodP1 let9!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 4
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(check-sat)
(exit)
