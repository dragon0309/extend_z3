; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 18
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
(declare-fun b () (_ BitVec 9))
(declare-fun a () (_ BitVec 9))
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
(declare-fun sel_15 () Int)
(declare-fun sel_16 () Int)
(declare-fun sel_17 () Int)
(declare-fun sel_18 () Int)
(define-fun let0 () (_ BitVec 9) b)
(define-fun let1 () (_ BitVec 9) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 256)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 128)
(define-fun let17 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 64)
(define-fun let21 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () Int 32)
(define-fun let25 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let24 let10))
(define-fun let28 () Int 16)
(define-fun let29 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let30 () Bool (= let29 let12))
(define-fun let31 () Int (ite let30 let28 let10))
(define-fun let32 () Int 8)
(define-fun let33 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let34 () Bool (= let33 let12))
(define-fun let35 () Int (ite let34 let32 let10))
(define-fun let36 () Int 4)
(define-fun let37 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let38 () Bool (= let37 let12))
(define-fun let39 () Int (ite let38 let36 let10))
(define-fun let40 () Int 2)
(define-fun let41 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let42 () Bool (= let41 let12))
(define-fun let43 () Int (ite let42 let40 let10))
(define-fun let44 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let45 () Bool (= let44 let12))
(define-fun let46 () Int (ite let45 let4 let10))
(define-fun let47 () Int (+ let46 let43 let39 let35 let31 let27 let23 let19 let15))
(define-fun let48 () Int (- let47))
(define-fun let49 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let50 () Bool (= let49 let12))
(define-fun let51 () Int (ite let50 let11 let10))
(define-fun let52 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let53 () Bool (= let52 let12))
(define-fun let54 () Int (ite let53 let16 let10))
(define-fun let55 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let56 () Bool (= let55 let12))
(define-fun let57 () Int (ite let56 let20 let10))
(define-fun let58 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let59 () Bool (= let58 let12))
(define-fun let60 () Int (ite let59 let24 let10))
(define-fun let61 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let62 () Bool (= let61 let12))
(define-fun let63 () Int (ite let62 let28 let10))
(define-fun let64 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let65 () Bool (= let64 let12))
(define-fun let66 () Int (ite let65 let32 let10))
(define-fun let67 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let68 () Bool (= let67 let12))
(define-fun let69 () Int (ite let68 let36 let10))
(define-fun let70 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let71 () Bool (= let70 let12))
(define-fun let72 () Int (ite let71 let40 let10))
(define-fun let73 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let74 () Bool (= let73 let12))
(define-fun let75 () Int (ite let74 let4 let10))
(define-fun let76 () Int (+ let75 let72 let69 let66 let63 let60 let57 let54 let51))
(define-fun let77 () Int (+ let76 let48))
(define-fun let78 () Int (* let3 let77))
(define-fun let79 () Bool (= (mod (- let78 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (- let3))
(define-fun let81 () Int (+ let80 let4))
(define-fun let82 () Int fresh_pf0_is_zero_inv)
(define-fun let83 () Int (* let82 let77))
(define-fun let84 () Bool (= (mod (- let83 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let79))
(define-fun let86 () Bool (=> let85 let9))
(define-fun let87 () Bool (not let86))
(define-fun let82!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let40!p () (Poly Int) (PConst 2))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_2) let40!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let36!p () (Poly Int) (PConst 4))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_3) let36!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let32!p () (Poly Int) (PConst 8))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_4) let32!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let28!p () (Poly Int) (PConst 16))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_5) let28!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst 32))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_6) let24!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 64))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_7) let20!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 128))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_8) let16!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 256))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_9) let11!p) (PMul (PSub (PConst 1) (PConst sel_9)) let10!p)))
(define-fun let76!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let75!p let72!p) let69!p) let66!p) let63!p) let60!p) let57!p) let54!p) let51!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let10!p)))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_11) let40!p) (PMul (PSub (PConst 1) (PConst sel_11)) let10!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_12) let36!p) (PMul (PSub (PConst 1) (PConst sel_12)) let10!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_13) let32!p) (PMul (PSub (PConst 1) (PConst sel_13)) let10!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_14) let28!p) (PMul (PSub (PConst 1) (PConst sel_14)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_15) let24!p) (PMul (PSub (PConst 1) (PConst sel_15)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_16) let20!p) (PMul (PSub (PConst 1) (PConst sel_16)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_17) let16!p) (PMul (PSub (PConst 1) (PConst sel_17)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_18) let11!p) (PMul (PSub (PConst 1) (PConst sel_18)) let10!p)))
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let46!p let43!p) let39!p) let35!p) let31!p) let27!p) let23!p) let19!p) let15!p))
(define-fun let48!p () (Poly Int) (PNeg let47!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let48!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let77!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let80!p () (Poly Int) (PNeg let3!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let4!p))
(define-fun let78!p () (Poly Int) (PMul let3!p let77!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let84) ; native 4
(assert let79) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let74 1 0))) ; def sel_1
(assert (= sel_2 (ite let71 1 0))) ; def sel_2
(assert (= sel_3 (ite let68 1 0))) ; def sel_3
(assert (= sel_4 (ite let65 1 0))) ; def sel_4
(assert (= sel_5 (ite let62 1 0))) ; def sel_5
(assert (= sel_6 (ite let59 1 0))) ; def sel_6
(assert (= sel_7 (ite let56 1 0))) ; def sel_7
(assert (= sel_8 (ite let53 1 0))) ; def sel_8
(assert (= sel_9 (ite let50 1 0))) ; def sel_9
(assert (= sel_10 (ite let45 1 0))) ; def sel_10
(assert (= sel_11 (ite let42 1 0))) ; def sel_11
(assert (= sel_12 (ite let38 1 0))) ; def sel_12
(assert (= sel_13 (ite let34 1 0))) ; def sel_13
(assert (= sel_14 (ite let30 1 0))) ; def sel_14
(assert (= sel_15 (ite let26 1 0))) ; def sel_15
(assert (= sel_16 (ite let22 1 0))) ; def sel_16
(assert (= sel_17 (ite let18 1 0))) ; def sel_17
(assert (= sel_18 (ite let14 1 0))) ; def sel_18
; algebraic part
(assert (eqmodP1 let83!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let78!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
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
(assert (eqP (PMul (PConst sel_15) (PSub (PConst sel_15) (PConst 1))) (PConst 0))) ; selfact sel_15
(assert (eqP (PMul (PConst sel_16) (PSub (PConst sel_16) (PConst 1))) (PConst 0))) ; selfact sel_16
(assert (eqP (PMul (PConst sel_17) (PSub (PConst sel_17) (PConst 1))) (PConst 0))) ; selfact sel_17
(assert (eqP (PMul (PConst sel_18) (PSub (PConst sel_18) (PConst 1))) (PConst 0))) ; selfact sel_18
(check-sat)
(exit)
