; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvor_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 0/0/0/0 disj 0/0/0/0 neg 1/1/1/1 other 0/0/0/0; selectors 3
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
(declare-fun b () (_ BitVec 1))
(declare-fun a () (_ BitVec 1))
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 0)
(define-fun let2 () (_ BitVec 1) #b1)
(define-fun let3 () (_ BitVec 1) b)
(define-fun let4 () (_ BitVec 1) ((_ extract 0 0) let3))
(define-fun let5 () Bool (= let4 let2))
(define-fun let6 () Int (ite let5 let0 let1))
(define-fun let7 () Int (- let6))
(define-fun let8 () Int (+ let7 let0))
(define-fun let9 () (_ BitVec 1) a)
(define-fun let10 () (_ BitVec 1) ((_ extract 0 0) let9))
(define-fun let11 () Bool (= let10 let2))
(define-fun let12 () Int (ite let11 let0 let1))
(define-fun let13 () Int (- let12))
(define-fun let14 () Int (+ let13 let0))
(define-fun let15 () Int (* let14 let8))
(define-fun let16 () Int (- let15))
(define-fun let17 () Int (+ let16 let0))
(define-fun let18 () (_ BitVec 1) (bvor let9 let3))
(define-fun let19 () (_ BitVec 1) ((_ extract 0 0) let18))
(define-fun let20 () Bool (= let19 let2))
(define-fun let21 () Int (ite let20 let0 let1))
(define-fun let22 () Bool (= (mod (- let21 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (not let22))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_1) let0!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let12!p () (Poly Int) (PAdd (PMul (PConst sel_2) let0!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let13!p () (Poly Int) (PNeg let12!p))
(define-fun let14!p () (Poly Int) (PAdd let13!p let0!p))
(define-fun let6!p () (Poly Int) (PAdd (PMul (PConst sel_3) let0!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let7!p () (Poly Int) (PNeg let6!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let0!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let8!p))
(define-fun let16!p () (Poly Int) (PNeg let15!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let0!p))
; native part
(assert let23) ; native 0
; selector definitions
(assert (= sel_1 (ite let20 1 0))) ; def sel_1
(assert (= sel_2 (ite let11 1 0))) ; def sel_2
(assert (= sel_3 (ite let5 1 0))) ; def sel_3
; algebraic part
(assert (not (eqmodP1 let21!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 0
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(check-sat)
(exit)
