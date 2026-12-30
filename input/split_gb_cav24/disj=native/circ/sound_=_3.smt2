; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 6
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
(declare-fun b () (_ BitVec 3))
(declare-fun a () (_ BitVec 3))
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () (_ BitVec 3) b)
(define-fun let1 () (_ BitVec 3) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 4)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 2)
(define-fun let17 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let21 () Bool (= let20 let12))
(define-fun let22 () Int (ite let21 let4 let10))
(define-fun let23 () Int (+ let22 let19 let15))
(define-fun let24 () Int (- let23))
(define-fun let25 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let11 let10))
(define-fun let28 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let29 () Bool (= let28 let12))
(define-fun let30 () Int (ite let29 let16 let10))
(define-fun let31 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let32 () Bool (= let31 let12))
(define-fun let33 () Int (ite let32 let4 let10))
(define-fun let34 () Int (+ let33 let30 let27))
(define-fun let35 () Int (+ let34 let24))
(define-fun let36 () Int (* let3 let35))
(define-fun let37 () Bool (= (mod (- let36 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (- let3))
(define-fun let39 () Int (+ let38 let4))
(define-fun let40 () Int fresh_pf0_is_zero_inv)
(define-fun let41 () Int (* let40 let35))
(define-fun let42 () Bool (= (mod (- let41 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (and let42 let37))
(define-fun let44 () Bool (=> let43 let9))
(define-fun let45 () Bool (not let44))
(define-fun let40!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let33!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 2))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_2) let16!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 4))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_3) let11!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let30!p) let27!p))
(define-fun let22!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_5) let16!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_6) let11!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PAdd let22!p let19!p) let15!p))
(define-fun let24!p () (Poly Int) (PNeg let23!p))
(define-fun let35!p () (Poly Int) (PAdd let34!p let24!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let35!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let38!p () (Poly Int) (PNeg let3!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let4!p))
(define-fun let36!p () (Poly Int) (PMul let3!p let35!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let42) ; native 4
(assert let37) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let32 1 0))) ; def sel_1
(assert (= sel_2 (ite let29 1 0))) ; def sel_2
(assert (= sel_3 (ite let26 1 0))) ; def sel_3
(assert (= sel_4 (ite let21 1 0))) ; def sel_4
(assert (= sel_5 (ite let18 1 0))) ; def sel_5
(assert (= sel_6 (ite let14 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let41!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let36!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
