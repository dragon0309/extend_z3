; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvule_1.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 3/3/3/3 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 2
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
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () (_ BitVec 1) b)
(define-fun let1 () (_ BitVec 1) a)
(define-fun let2 () Bool (bvule let1 let0))
(define-fun let3 () Int fresh_pf1_cmp_bit1)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2)
(define-fun let11 () Int 0)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let4 let11))
(define-fun let16 () Int (- let15))
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let4 let11))
(define-fun let20 () Int (+ let19 let16 let10))
(define-fun let21 () Int (* let3 let10))
(define-fun let22 () Int fresh_pf0_cmp_bit0)
(define-fun let23 () Int (+ let22 let21))
(define-fun let24 () Bool (= (mod (- let23 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int (* let22 let22))
(define-fun let26 () Bool (= (mod (- let25 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Bool (and let26 let8 let24))
(define-fun let28 () Bool (=> let27 let9))
(define-fun let29 () Bool (not let28))
(define-fun let22!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let25!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let10!p () (Poly Int) (PConst 2))
(define-fun let21!p () (Poly Int) (PMul let3!p let10!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let21!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let16!p () (Poly Int) (PNeg let15!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let19!p let16!p) let10!p))
; native part
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 0
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 2
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let26) ; native 4
(assert let8) ; native 5
(assert let24) ; native 6
(assert (not let9)) ; native 7
; selector definitions
(assert (= sel_1 (ite let18 1 0))) ; def sel_1
(assert (= sel_2 (ite let14 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let25!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
(assert (eqmodP1 let23!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 6
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
