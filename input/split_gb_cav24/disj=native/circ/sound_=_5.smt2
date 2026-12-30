; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 10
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
(declare-fun b () (_ BitVec 5))
(declare-fun a () (_ BitVec 5))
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
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(define-fun let0 () (_ BitVec 5) b)
(define-fun let1 () (_ BitVec 5) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 16)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 8)
(define-fun let17 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 4)
(define-fun let21 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () Int 2)
(define-fun let25 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let24 let10))
(define-fun let28 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let29 () Bool (= let28 let12))
(define-fun let30 () Int (ite let29 let4 let10))
(define-fun let31 () Int (+ let30 let27 let23 let19 let15))
(define-fun let32 () Int (- let31))
(define-fun let33 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let34 () Bool (= let33 let12))
(define-fun let35 () Int (ite let34 let11 let10))
(define-fun let36 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let37 () Bool (= let36 let12))
(define-fun let38 () Int (ite let37 let16 let10))
(define-fun let39 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let40 () Bool (= let39 let12))
(define-fun let41 () Int (ite let40 let20 let10))
(define-fun let42 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let43 () Bool (= let42 let12))
(define-fun let44 () Int (ite let43 let24 let10))
(define-fun let45 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let46 () Bool (= let45 let12))
(define-fun let47 () Int (ite let46 let4 let10))
(define-fun let48 () Int (+ let47 let44 let41 let38 let35))
(define-fun let49 () Int (+ let48 let32))
(define-fun let50 () Int (* let3 let49))
(define-fun let51 () Bool (= (mod (- let50 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (- let3))
(define-fun let53 () Int (+ let52 let4))
(define-fun let54 () Int fresh_pf0_is_zero_inv)
(define-fun let55 () Int (* let54 let49))
(define-fun let56 () Bool (= (mod (- let55 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Bool (and let56 let51))
(define-fun let58 () Bool (=> let57 let9))
(define-fun let59 () Bool (not let58))
(define-fun let54!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst 2))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_2) let24!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 4))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_3) let20!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 8))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_4) let16!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 16))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_5) let11!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let47!p let44!p) let41!p) let38!p) let35!p))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_7) let24!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_8) let20!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_9) let16!p) (PMul (PSub (PConst 1) (PConst sel_9)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_10) let11!p) (PMul (PSub (PConst 1) (PConst sel_10)) let10!p)))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let30!p let27!p) let23!p) let19!p) let15!p))
(define-fun let32!p () (Poly Int) (PNeg let31!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let32!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let49!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let52!p () (Poly Int) (PNeg let3!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let4!p))
(define-fun let50!p () (Poly Int) (PMul let3!p let49!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let56) ; native 4
(assert let51) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let46 1 0))) ; def sel_1
(assert (= sel_2 (ite let43 1 0))) ; def sel_2
(assert (= sel_3 (ite let40 1 0))) ; def sel_3
(assert (= sel_4 (ite let37 1 0))) ; def sel_4
(assert (= sel_5 (ite let34 1 0))) ; def sel_5
(assert (= sel_6 (ite let29 1 0))) ; def sel_6
(assert (= sel_7 (ite let26 1 0))) ; def sel_7
(assert (= sel_8 (ite let22 1 0))) ; def sel_8
(assert (= sel_9 (ite let18 1 0))) ; def sel_9
(assert (= sel_10 (ite let14 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let55!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let50!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(assert (eqP (PMul (PConst sel_9) (PSub (PConst sel_9) (PConst 1))) (PConst 0))) ; selfact sel_9
(assert (eqP (PMul (PConst sel_10) (PSub (PConst sel_10) (PConst 1))) (PConst 0))) ; selfact sel_10
(check-sat)
(exit)
