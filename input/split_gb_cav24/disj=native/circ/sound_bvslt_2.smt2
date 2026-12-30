; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_2.smt2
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
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf2_cmp_bit2)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 3)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let4 let12))
(define-fun let21 () Int (+ let20 let17))
(define-fun let22 () Int (- let21))
(define-fun let23 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let24 () Bool (= let23 let13))
(define-fun let25 () Int (ite let24 let4 let12))
(define-fun let26 () Int (* let25 let11))
(define-fun let27 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let28 () Bool (= let27 let13))
(define-fun let29 () Int (ite let28 let4 let12))
(define-fun let30 () Int (+ let29 let26))
(define-fun let31 () Int (+ let30 let22 let10))
(define-fun let32 () Int 4)
(define-fun let33 () Int (* let3 let32))
(define-fun let34 () Int 2)
(define-fun let35 () Int fresh_pf1_cmp_bit1)
(define-fun let36 () Int (* let35 let34))
(define-fun let37 () Int fresh_pf0_cmp_bit0)
(define-fun let38 () Int (+ let37 let36 let33))
(define-fun let39 () Bool (= (mod (- let38 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let35 let35))
(define-fun let41 () Bool (= (mod (- let40 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let37 let37))
(define-fun let43 () Bool (= (mod (- let42 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (and let43 let41 let8 let39))
(define-fun let45 () Bool (=> let44 let9))
(define-fun let46 () Bool (not let45))
(define-fun let37!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let42!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let40!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let34!p () (Poly Int) (PConst 2))
(define-fun let36!p () (Poly Int) (PMul let35!p let34!p))
(define-fun let32!p () (Poly Int) (PConst 4))
(define-fun let33!p () (Poly Int) (PMul let3!p let32!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let37!p let36!p) let33!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let29!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let25!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let26!p () (Poly Int) (PMul let25!p let11!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let26!p))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let17!p))
(define-fun let22!p () (Poly Int) (PNeg let21!p))
(define-fun let10!p () (Poly Int) (PConst 3))
(define-fun let31!p () (Poly Int) (PAdd (PAdd let30!p let22!p) let10!p))
; native part
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 0
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 2
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 4
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert let43) ; native 6
(assert let41) ; native 7
(assert let8) ; native 8
(assert let39) ; native 9
(assert (not let9)) ; native 10
; selector definitions
(assert (= sel_1 (ite let28 1 0))) ; def sel_1
(assert (= sel_2 (ite let24 1 0))) ; def sel_2
(assert (= sel_3 (ite let19 1 0))) ; def sel_3
(assert (= sel_4 (ite let15 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let42!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 6
(assert (eqmodP1 let40!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 7
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let38!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
