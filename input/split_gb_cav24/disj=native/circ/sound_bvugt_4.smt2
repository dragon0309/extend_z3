; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/0/1/0 other 10/0/10/0; selectors 8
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
(declare-fun fresh_pf4_cmp_bit4 () Int)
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
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () (_ BitVec 4) b)
(define-fun let1 () (_ BitVec 4) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf4_cmp_bit4)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 15)
(define-fun let11 () Int 0)
(define-fun let12 () Int 8)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 4)
(define-fun let18 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 2)
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let26 () Bool (= let25 let13))
(define-fun let27 () Int (ite let26 let4 let11))
(define-fun let28 () Int (+ let27 let24 let20 let16))
(define-fun let29 () Int (- let28))
(define-fun let30 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let12 let11))
(define-fun let33 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let34 () Bool (= let33 let13))
(define-fun let35 () Int (ite let34 let17 let11))
(define-fun let36 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let37 () Bool (= let36 let13))
(define-fun let38 () Int (ite let37 let21 let11))
(define-fun let39 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let11))
(define-fun let42 () Int (+ let41 let38 let35 let32))
(define-fun let43 () Int (+ let42 let29 let10))
(define-fun let44 () Int 16)
(define-fun let45 () Int (* let3 let44))
(define-fun let46 () Int fresh_pf3_cmp_bit3)
(define-fun let47 () Int (* let46 let12))
(define-fun let48 () Int fresh_pf2_cmp_bit2)
(define-fun let49 () Int (* let48 let17))
(define-fun let50 () Int fresh_pf1_cmp_bit1)
(define-fun let51 () Int (* let50 let21))
(define-fun let52 () Int fresh_pf0_cmp_bit0)
(define-fun let53 () Int (+ let52 let51 let49 let47 let45))
(define-fun let54 () Bool (= (mod (- let53 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let46 let46))
(define-fun let56 () Bool (= (mod (- let55 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let48 let48))
(define-fun let58 () Bool (= (mod (- let57 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let50 let50))
(define-fun let60 () Bool (= (mod (- let59 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let52 let52))
(define-fun let62 () Bool (= (mod (- let61 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Bool (and let62 let60 let58 let56 let8 let54))
(define-fun let64 () Bool (=> let63 let9))
(define-fun let65 () Bool (not let64))
(define-fun let52!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let61!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let59!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let57!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let55!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let21!p () (Poly Int) (PConst 2))
(define-fun let51!p () (Poly Int) (PMul let50!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 4))
(define-fun let49!p () (Poly Int) (PMul let48!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let47!p () (Poly Int) (PMul let46!p let12!p))
(define-fun let44!p () (Poly Int) (PConst 16))
(define-fun let45!p () (Poly Int) (PMul let3!p let44!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let45!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_2) let21!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_3) let17!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_4) let12!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let41!p let38!p) let35!p) let32!p))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_6) let21!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_7) let17!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_8) let12!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd let27!p let24!p) let20!p) let16!p))
(define-fun let29!p () (Poly Int) (PNeg let28!p))
(define-fun let10!p () (Poly Int) (PConst 15))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let29!p) let10!p))
; native part
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 0
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 2
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 4
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 6
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 8
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert let62) ; native 10
(assert let60) ; native 11
(assert let58) ; native 12
(assert let56) ; native 13
(assert let8) ; native 14
(assert let54) ; native 15
(assert (not let9)) ; native 16
; selector definitions
(assert (= sel_1 (ite let40 1 0))) ; def sel_1
(assert (= sel_2 (ite let37 1 0))) ; def sel_2
(assert (= sel_3 (ite let34 1 0))) ; def sel_3
(assert (= sel_4 (ite let31 1 0))) ; def sel_4
(assert (= sel_5 (ite let26 1 0))) ; def sel_5
(assert (= sel_6 (ite let23 1 0))) ; def sel_6
(assert (= sel_7 (ite let19 1 0))) ; def sel_7
(assert (= sel_8 (ite let15 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let61!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let59!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let57!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let55!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let53!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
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
