; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 14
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
(declare-fun b () (_ BitVec 7))
(declare-fun a () (_ BitVec 7))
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
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(declare-fun sel_13 () Int)
(declare-fun sel_14 () Int)
(define-fun let0 () (_ BitVec 7) b)
(define-fun let1 () (_ BitVec 7) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 64)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 32)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 16)
(define-fun let21 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () Int 8)
(define-fun let25 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let24 let10))
(define-fun let28 () Int 4)
(define-fun let29 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let30 () Bool (= let29 let12))
(define-fun let31 () Int (ite let30 let28 let10))
(define-fun let32 () Int 2)
(define-fun let33 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let34 () Bool (= let33 let12))
(define-fun let35 () Int (ite let34 let32 let10))
(define-fun let36 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let37 () Bool (= let36 let12))
(define-fun let38 () Int (ite let37 let4 let10))
(define-fun let39 () Int (+ let38 let35 let31 let27 let23 let19 let15))
(define-fun let40 () Int (- let39))
(define-fun let41 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let42 () Bool (= let41 let12))
(define-fun let43 () Int (ite let42 let11 let10))
(define-fun let44 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let45 () Bool (= let44 let12))
(define-fun let46 () Int (ite let45 let16 let10))
(define-fun let47 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let48 () Bool (= let47 let12))
(define-fun let49 () Int (ite let48 let20 let10))
(define-fun let50 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let51 () Bool (= let50 let12))
(define-fun let52 () Int (ite let51 let24 let10))
(define-fun let53 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let54 () Bool (= let53 let12))
(define-fun let55 () Int (ite let54 let28 let10))
(define-fun let56 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let57 () Bool (= let56 let12))
(define-fun let58 () Int (ite let57 let32 let10))
(define-fun let59 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let60 () Bool (= let59 let12))
(define-fun let61 () Int (ite let60 let4 let10))
(define-fun let62 () Int (+ let61 let58 let55 let52 let49 let46 let43))
(define-fun let63 () Int (+ let62 let40))
(define-fun let64 () Int (* let3 let63))
(define-fun let65 () Bool (= (mod (- let64 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (- let3))
(define-fun let67 () Int (+ let66 let4))
(define-fun let68 () Int fresh_pf0_is_zero_inv)
(define-fun let69 () Int (* let68 let63))
(define-fun let70 () Bool (= (mod (- let69 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let65))
(define-fun let72 () Bool (=> let71 let9))
(define-fun let73 () Bool (not let72))
(define-fun let68!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let32!p () (Poly Int) (PConst 2))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_2) let32!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let28!p () (Poly Int) (PConst 4))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_3) let28!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst 8))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_4) let24!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 16))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_5) let20!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 32))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_6) let16!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 64))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_7) let11!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let58!p) let55!p) let52!p) let49!p) let46!p) let43!p))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_9) let32!p) (PMul (PSub (PConst 1) (PConst sel_9)) let10!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_10) let28!p) (PMul (PSub (PConst 1) (PConst sel_10)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_11) let24!p) (PMul (PSub (PConst 1) (PConst sel_11)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_12) let20!p) (PMul (PSub (PConst 1) (PConst sel_12)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_13) let16!p) (PMul (PSub (PConst 1) (PConst sel_13)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_14) let11!p) (PMul (PSub (PConst 1) (PConst sel_14)) let10!p)))
(define-fun let39!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let38!p let35!p) let31!p) let27!p) let23!p) let19!p) let15!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let40!p))
(define-fun let69!p () (Poly Int) (PMul let68!p let63!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let66!p () (Poly Int) (PNeg let3!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let4!p))
(define-fun let64!p () (Poly Int) (PMul let3!p let63!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let70) ; native 4
(assert let65) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let60 1 0))) ; def sel_1
(assert (= sel_2 (ite let57 1 0))) ; def sel_2
(assert (= sel_3 (ite let54 1 0))) ; def sel_3
(assert (= sel_4 (ite let51 1 0))) ; def sel_4
(assert (= sel_5 (ite let48 1 0))) ; def sel_5
(assert (= sel_6 (ite let45 1 0))) ; def sel_6
(assert (= sel_7 (ite let42 1 0))) ; def sel_7
(assert (= sel_8 (ite let37 1 0))) ; def sel_8
(assert (= sel_9 (ite let34 1 0))) ; def sel_9
(assert (= sel_10 (ite let30 1 0))) ; def sel_10
(assert (= sel_11 (ite let26 1 0))) ; def sel_11
(assert (= sel_12 (ite let22 1 0))) ; def sel_12
(assert (= sel_13 (ite let18 1 0))) ; def sel_13
(assert (= sel_14 (ite let14 1 0))) ; def sel_14
; algebraic part
(assert (eqmodP1 let69!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let64!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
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
(assert (eqP (PMul (PConst sel_11) (PSub (PConst sel_11) (PConst 1))) (PConst 0))) ; selfact sel_11
(assert (eqP (PMul (PConst sel_12) (PSub (PConst sel_12) (PConst 1))) (PConst 0))) ; selfact sel_12
(assert (eqP (PMul (PConst sel_13) (PSub (PConst sel_13) (PConst 1))) (PConst 0))) ; selfact sel_13
(assert (eqP (PMul (PConst sel_14) (PSub (PConst sel_14) (PConst 1))) (PConst 0))) ; selfact sel_14
(check-sat)
(exit)
