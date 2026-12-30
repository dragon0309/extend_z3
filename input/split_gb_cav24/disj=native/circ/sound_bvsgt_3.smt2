; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_3.smt2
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
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf3_cmp_bit3)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 7)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184509)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 2)
(define-fun let19 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let24 () Bool (= let23 let13))
(define-fun let25 () Int (ite let24 let4 let12))
(define-fun let26 () Int (+ let25 let22 let17))
(define-fun let27 () Int (- let26))
(define-fun let28 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let29 () Bool (= let28 let13))
(define-fun let30 () Int (ite let29 let4 let12))
(define-fun let31 () Int (* let30 let11))
(define-fun let32 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let33 () Bool (= let32 let13))
(define-fun let34 () Int (ite let33 let4 let12))
(define-fun let35 () Int (* let34 let18))
(define-fun let36 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let37 () Bool (= let36 let13))
(define-fun let38 () Int (ite let37 let4 let12))
(define-fun let39 () Int (+ let38 let35 let31))
(define-fun let40 () Int (+ let39 let27 let10))
(define-fun let41 () Int 8)
(define-fun let42 () Int (* let3 let41))
(define-fun let43 () Int 4)
(define-fun let44 () Int fresh_pf2_cmp_bit2)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Int fresh_pf1_cmp_bit1)
(define-fun let47 () Int (* let46 let18))
(define-fun let48 () Int fresh_pf0_cmp_bit0)
(define-fun let49 () Int (+ let48 let47 let45 let42))
(define-fun let50 () Bool (= (mod (- let49 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let44 let44))
(define-fun let52 () Bool (= (mod (- let51 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let46 let46))
(define-fun let54 () Bool (= (mod (- let53 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let48 let48))
(define-fun let56 () Bool (= (mod (- let55 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Bool (and let56 let54 let52 let8 let50))
(define-fun let58 () Bool (=> let57 let9))
(define-fun let59 () Bool (not let58))
(define-fun let48!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let55!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let53!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let44!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let51!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let18!p () (Poly Int) (PConst 2))
(define-fun let47!p () (Poly Int) (PMul let46!p let18!p))
(define-fun let43!p () (Poly Int) (PConst 4))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let41!p () (Poly Int) (PConst 8))
(define-fun let42!p () (Poly Int) (PMul let3!p let41!p))
(define-fun let49!p () (Poly Int) (PAdd (PAdd (PAdd let48!p let47!p) let45!p) let42!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let35!p () (Poly Int) (PMul let34!p let18!p))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184509))
(define-fun let31!p () (Poly Int) (PMul let30!p let11!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd let38!p let35!p) let31!p))
(define-fun let25!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let26!p () (Poly Int) (PAdd (PAdd let25!p let22!p) let17!p))
(define-fun let27!p () (Poly Int) (PNeg let26!p))
(define-fun let10!p () (Poly Int) (PConst 7))
(define-fun let40!p () (Poly Int) (PAdd (PAdd let39!p let27!p) let10!p))
; native part
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 0
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 2
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 4
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 6
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let56) ; native 8
(assert let54) ; native 9
(assert let52) ; native 10
(assert let8) ; native 11
(assert let50) ; native 12
(assert (not let9)) ; native 13
; selector definitions
(assert (= sel_1 (ite let37 1 0))) ; def sel_1
(assert (= sel_2 (ite let33 1 0))) ; def sel_2
(assert (= sel_3 (ite let29 1 0))) ; def sel_3
(assert (= sel_4 (ite let24 1 0))) ; def sel_4
(assert (= sel_5 (ite let20 1 0))) ; def sel_5
(assert (= sel_6 (ite let15 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let55!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let53!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (eqmodP1 let51!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let49!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
