; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_2.smt2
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
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun b () (_ BitVec 2))
(declare-fun a () (_ BitVec 2))
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Int fresh_pf1_sub_bit1)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 2) b)
(define-fun let5 () (_ BitVec 2) a)
(define-fun let6 () (_ BitVec 2) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf0_sub_bit0)
(define-fun let12 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let10))
(define-fun let17 () Int 4)
(define-fun let18 () Int 2)
(define-fun let19 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let20 () Bool (= let19 let3))
(define-fun let21 () Int (ite let20 let18 let1))
(define-fun let22 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Int (+ let24 let21))
(define-fun let26 () Int (- let25))
(define-fun let27 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let18 let1))
(define-fun let30 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let31 () Bool (= let30 let3))
(define-fun let32 () Int (ite let31 let2 let1))
(define-fun let33 () Int (+ let32 let29))
(define-fun let34 () Int (+ let33 let26 let17))
(define-fun let35 () Int fresh_pf2_sub_bit2)
(define-fun let36 () Int (* let35 let17))
(define-fun let37 () Int (* let0 let18))
(define-fun let38 () Int (+ let11 let37 let36))
(define-fun let39 () Bool (= (mod (- let38 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let35 let35))
(define-fun let41 () Bool (= (mod (- let40 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let0 let0))
(define-fun let43 () Bool (= (mod (- let42 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let11 let11))
(define-fun let45 () Bool (= (mod (- let44 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let43 let41 let39))
(define-fun let47 () Bool (=> let46 let16))
(define-fun let48 () Bool (not let47))
(define-fun let11!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let44!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let42!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let40!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let37!p () (Poly Int) (PMul let0!p let18!p))
(define-fun let17!p () (Poly Int) (PConst 4))
(define-fun let36!p () (Poly Int) (PMul let35!p let17!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let11!p let37!p) let36!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let29!p () (Poly Int) (PAdd (PMul (PConst sel_2) let18!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let33!p () (Poly Int) (PAdd let32!p let29!p))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_4) let18!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let25!p () (Poly Int) (PAdd let24!p let21!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let26!p) let17!p))
; native part
(assert (>= fresh_pf1_sub_bit1 0)) ; native 0
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_sub_bit0 0)) ; native 2
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_sub_bit2 0)) ; native 4
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert let45) ; native 6
(assert let43) ; native 7
(assert let41) ; native 8
(assert let39) ; native 9
(assert (not let16)) ; native 10
; selector definitions
(assert (= sel_1 (ite let31 1 0))) ; def sel_1
(assert (= sel_2 (ite let28 1 0))) ; def sel_2
(assert (= sel_3 (ite let23 1 0))) ; def sel_3
(assert (= sel_4 (ite let20 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let44!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 6
(assert (eqmodP1 let42!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 7
(assert (eqmodP1 let40!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let38!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
