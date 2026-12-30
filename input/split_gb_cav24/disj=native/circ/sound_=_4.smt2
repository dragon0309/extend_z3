; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 8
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
(declare-fun b () (_ BitVec 4))
(declare-fun a () (_ BitVec 4))
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () (_ BitVec 4) b)
(define-fun let1 () (_ BitVec 4) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 8)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 4)
(define-fun let17 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 2)
(define-fun let21 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let25 () Bool (= let24 let12))
(define-fun let26 () Int (ite let25 let4 let10))
(define-fun let27 () Int (+ let26 let23 let19 let15))
(define-fun let28 () Int (- let27))
(define-fun let29 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let30 () Bool (= let29 let12))
(define-fun let31 () Int (ite let30 let11 let10))
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let33 () Bool (= let32 let12))
(define-fun let34 () Int (ite let33 let16 let10))
(define-fun let35 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let36 () Bool (= let35 let12))
(define-fun let37 () Int (ite let36 let20 let10))
(define-fun let38 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let39 () Bool (= let38 let12))
(define-fun let40 () Int (ite let39 let4 let10))
(define-fun let41 () Int (+ let40 let37 let34 let31))
(define-fun let42 () Int (+ let41 let28))
(define-fun let43 () Int (* let3 let42))
(define-fun let44 () Bool (= (mod (- let43 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (- let3))
(define-fun let46 () Int (+ let45 let4))
(define-fun let47 () Int fresh_pf0_is_zero_inv)
(define-fun let48 () Int (* let47 let42))
(define-fun let49 () Bool (= (mod (- let48 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Bool (and let49 let44))
(define-fun let51 () Bool (=> let50 let9))
(define-fun let52 () Bool (not let51))
(define-fun let47!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 2))
(define-fun let37!p () (Poly Int) (PAdd (PMul (PConst sel_2) let20!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 4))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_3) let16!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 8))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_4) let11!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let41!p () (Poly Int) (PAdd (PAdd (PAdd let40!p let37!p) let34!p) let31!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_6) let20!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_7) let16!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_8) let11!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PAdd (PAdd let26!p let23!p) let19!p) let15!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let28!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let42!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let45!p () (Poly Int) (PNeg let3!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let4!p))
(define-fun let43!p () (Poly Int) (PMul let3!p let42!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let49) ; native 4
(assert let44) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let39 1 0))) ; def sel_1
(assert (= sel_2 (ite let36 1 0))) ; def sel_2
(assert (= sel_3 (ite let33 1 0))) ; def sel_3
(assert (= sel_4 (ite let30 1 0))) ; def sel_4
(assert (= sel_5 (ite let25 1 0))) ; def sel_5
(assert (= sel_6 (ite let22 1 0))) ; def sel_6
(assert (= sel_7 (ite let18 1 0))) ; def sel_7
(assert (= sel_8 (ite let14 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let48!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let43!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(check-sat)
(exit)
