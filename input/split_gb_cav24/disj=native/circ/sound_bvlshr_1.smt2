; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_1.smt2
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
(define-fun let6 () (_ BitVec 1) (bvlshr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let12 () Bool (= let11 let3))
(define-fun let13 () Int (ite let12 let2 let1))
(define-fun let14 () Int (- let13))
(define-fun let15 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let16 () Bool (= let15 let3))
(define-fun let17 () Int (ite let16 let2 let1))
(define-fun let18 () Int (* let17 let14))
(define-fun let19 () Int (+ let18 let13))
(define-fun let20 () Bool (= (mod (- let0 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int (* let0 let0))
(define-fun let22 () Bool (= (mod (- let21 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (and let22 let20))
(define-fun let24 () Bool (=> let23 let10))
(define-fun let25 () Bool (not let24))
(define-fun let0!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let21!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let17!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let13!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let14!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let13!p))
(define-fun let9!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
; native part
(assert (>= fresh_pf0_shift_bit0 0)) ; native 0
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert let22) ; native 2
(assert let20) ; native 3
(assert (not let10)) ; native 4
; selector definitions
(assert (= sel_1 (ite let16 1 0))) ; def sel_1
(assert (= sel_2 (ite let12 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
; algebraic part
(assert (eqmodP1 let21!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 2
(assert (eqmodP1 let0!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 3
(assert (not (eqmodP1 let9!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 4
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(check-sat)
(exit)
