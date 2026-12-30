; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/0/1/0 other 6/0/6/0; selectors 4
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
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () (_ BitVec 2) b)
(define-fun let1 () (_ BitVec 2) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf2_cmp_bit2)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 3)
(define-fun let11 () Int 0)
(define-fun let12 () Int 2)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let18 () Bool (= let17 let13))
(define-fun let19 () Int (ite let18 let4 let11))
(define-fun let20 () Int (+ let19 let16))
(define-fun let21 () Int (- let20))
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let12 let11))
(define-fun let25 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let26 () Bool (= let25 let13))
(define-fun let27 () Int (ite let26 let4 let11))
(define-fun let28 () Int (+ let27 let24))
(define-fun let29 () Int (+ let28 let21 let10))
(define-fun let30 () Int 4)
(define-fun let31 () Int (* let3 let30))
(define-fun let32 () Int fresh_pf1_cmp_bit1)
(define-fun let33 () Int (* let32 let12))
(define-fun let34 () Int fresh_pf0_cmp_bit0)
(define-fun let35 () Int (+ let34 let33 let31))
(define-fun let36 () Bool (= (mod (- let35 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let32 let32))
(define-fun let38 () Bool (= (mod (- let37 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let34 let34))
(define-fun let40 () Bool (= (mod (- let39 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let38 let8 let36))
(define-fun let42 () Bool (=> let41 let9))
(define-fun let43 () Bool (not let42))
(define-fun let34!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let39!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let37!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let33!p () (Poly Int) (PMul let32!p let12!p))
(define-fun let30!p () (Poly Int) (PConst 4))
(define-fun let31!p () (Poly Int) (PMul let3!p let30!p))
(define-fun let35!p () (Poly Int) (PAdd (PAdd let34!p let33!p) let31!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_2) let12!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd let27!p let24!p))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_4) let12!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd let19!p let16!p))
(define-fun let21!p () (Poly Int) (PNeg let20!p))
(define-fun let10!p () (Poly Int) (PConst 3))
(define-fun let29!p () (Poly Int) (PAdd (PAdd let28!p let21!p) let10!p))
; native part
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 0
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 2
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 4
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert let40) ; native 6
(assert let38) ; native 7
(assert let8) ; native 8
(assert let36) ; native 9
(assert (not let9)) ; native 10
; selector definitions
(assert (= sel_1 (ite let26 1 0))) ; def sel_1
(assert (= sel_2 (ite let23 1 0))) ; def sel_2
(assert (= sel_3 (ite let18 1 0))) ; def sel_3
(assert (= sel_4 (ite let15 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let39!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 6
(assert (eqmodP1 let37!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 7
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let35!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
