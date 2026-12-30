; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_3.smt2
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
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun b () (_ BitVec 3))
(declare-fun a () (_ BitVec 3))
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Int fresh_pf2_sub_bit2)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 3) b)
(define-fun let5 () (_ BitVec 3) a)
(define-fun let6 () (_ BitVec 3) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf1_sub_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf0_sub_bit0)
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let15 let10))
(define-fun let22 () Int 8)
(define-fun let23 () Int 4)
(define-fun let24 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let25 () Bool (= let24 let3))
(define-fun let26 () Int (ite let25 let23 let1))
(define-fun let27 () Int 2)
(define-fun let28 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let29 () Bool (= let28 let3))
(define-fun let30 () Int (ite let29 let27 let1))
(define-fun let31 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let32 () Bool (= let31 let3))
(define-fun let33 () Int (ite let32 let2 let1))
(define-fun let34 () Int (+ let33 let30 let26))
(define-fun let35 () Int (- let34))
(define-fun let36 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let37 () Bool (= let36 let3))
(define-fun let38 () Int (ite let37 let23 let1))
(define-fun let39 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let27 let1))
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Int (+ let44 let41 let38))
(define-fun let46 () Int (+ let45 let35 let22))
(define-fun let47 () Int fresh_pf3_sub_bit3)
(define-fun let48 () Int (* let47 let22))
(define-fun let49 () Int (* let0 let23))
(define-fun let50 () Int (* let11 let27))
(define-fun let51 () Int (+ let16 let50 let49 let48))
(define-fun let52 () Bool (= (mod (- let51 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let47 let47))
(define-fun let54 () Bool (= (mod (- let53 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let0 let0))
(define-fun let56 () Bool (= (mod (- let55 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let11 let11))
(define-fun let58 () Bool (= (mod (- let57 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let16 let16))
(define-fun let60 () Bool (= (mod (- let59 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let58 let56 let54 let52))
(define-fun let62 () Bool (=> let61 let21))
(define-fun let63 () Bool (not let62))
(define-fun let16!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let59!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let57!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let55!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let53!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let50!p () (Poly Int) (PMul let11!p let27!p))
(define-fun let23!p () (Poly Int) (PConst 4))
(define-fun let49!p () (Poly Int) (PMul let0!p let23!p))
(define-fun let22!p () (Poly Int) (PConst 8))
(define-fun let48!p () (Poly Int) (PMul let47!p let22!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd let16!p let50!p) let49!p) let48!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_2) let27!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_3) let23!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let45!p () (Poly Int) (PAdd (PAdd let44!p let41!p) let38!p))
(define-fun let33!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_5) let27!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_6) let23!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let30!p) let26!p))
(define-fun let35!p () (Poly Int) (PNeg let34!p))
(define-fun let46!p () (Poly Int) (PAdd (PAdd let45!p let35!p) let22!p))
; native part
(assert (>= fresh_pf2_sub_bit2 0)) ; native 0
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_sub_bit1 0)) ; native 2
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf0_sub_bit0 0)) ; native 4
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf3_sub_bit3 0)) ; native 6
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert let60) ; native 8
(assert let58) ; native 9
(assert let56) ; native 10
(assert let54) ; native 11
(assert let52) ; native 12
(assert (not let21)) ; native 13
; selector definitions
(assert (= sel_1 (ite let43 1 0))) ; def sel_1
(assert (= sel_2 (ite let40 1 0))) ; def sel_2
(assert (= sel_3 (ite let37 1 0))) ; def sel_3
(assert (= sel_4 (ite let32 1 0))) ; def sel_4
(assert (= sel_5 (ite let29 1 0))) ; def sel_5
(assert (= sel_6 (ite let25 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let59!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 8
(assert (eqmodP1 let57!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 9
(assert (eqmodP1 let55!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let53!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let51!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
