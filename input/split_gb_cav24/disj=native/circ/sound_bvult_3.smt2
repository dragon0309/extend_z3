; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvult_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 5/5/5/5 disj 0/0/0/0 neg 1/0/1/0 other 8/0/8/0; selectors 6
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
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () (_ BitVec 3) b)
(define-fun let1 () (_ BitVec 3) a)
(define-fun let2 () Bool (bvult let1 let0))
(define-fun let3 () Int fresh_pf3_cmp_bit3)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 7)
(define-fun let11 () Int 0)
(define-fun let12 () Int 4)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 2)
(define-fun let18 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let22 () Bool (= let21 let13))
(define-fun let23 () Int (ite let22 let4 let11))
(define-fun let24 () Int (+ let23 let20 let16))
(define-fun let25 () Int (- let24))
(define-fun let26 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let12 let11))
(define-fun let29 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let17 let11))
(define-fun let32 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let33 () Bool (= let32 let13))
(define-fun let34 () Int (ite let33 let4 let11))
(define-fun let35 () Int (+ let34 let31 let28))
(define-fun let36 () Int (+ let35 let25 let10))
(define-fun let37 () Int 8)
(define-fun let38 () Int (* let3 let37))
(define-fun let39 () Int fresh_pf2_cmp_bit2)
(define-fun let40 () Int (* let39 let12))
(define-fun let41 () Int fresh_pf1_cmp_bit1)
(define-fun let42 () Int (* let41 let17))
(define-fun let43 () Int fresh_pf0_cmp_bit0)
(define-fun let44 () Int (+ let43 let42 let40 let38))
(define-fun let45 () Bool (= (mod (- let44 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let39 let39))
(define-fun let47 () Bool (= (mod (- let46 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let41 let41))
(define-fun let49 () Bool (= (mod (- let48 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let43 let43))
(define-fun let51 () Bool (= (mod (- let50 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (and let51 let49 let47 let8 let45))
(define-fun let53 () Bool (=> let52 let9))
(define-fun let54 () Bool (not let53))
(define-fun let43!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let50!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let48!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let46!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let17!p () (Poly Int) (PConst 2))
(define-fun let42!p () (Poly Int) (PMul let41!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let40!p () (Poly Int) (PMul let39!p let12!p))
(define-fun let37!p () (Poly Int) (PConst 8))
(define-fun let38!p () (Poly Int) (PMul let3!p let37!p))
(define-fun let44!p () (Poly Int) (PAdd (PAdd (PAdd let43!p let42!p) let40!p) let38!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_2) let17!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_3) let12!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let35!p () (Poly Int) (PAdd (PAdd let34!p let31!p) let28!p))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_5) let17!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_6) let12!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PAdd let23!p let20!p) let16!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let10!p () (Poly Int) (PConst 7))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let35!p let25!p) let10!p))
; native part
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 0
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 2
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 4
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 6
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let51) ; native 8
(assert let49) ; native 9
(assert let47) ; native 10
(assert let8) ; native 11
(assert let45) ; native 12
(assert (not let9)) ; native 13
; selector definitions
(assert (= sel_1 (ite let33 1 0))) ; def sel_1
(assert (= sel_2 (ite let30 1 0))) ; def sel_2
(assert (= sel_3 (ite let27 1 0))) ; def sel_3
(assert (= sel_4 (ite let22 1 0))) ; def sel_4
(assert (= sel_5 (ite let19 1 0))) ; def sel_5
(assert (= sel_6 (ite let15 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let50!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let48!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (eqmodP1 let46!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let44!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
