; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 7/7/7/7 disj 0/0/0/0 neg 1/0/1/0 other 12/0/12/0; selectors 10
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
(declare-fun fresh_pf5_cmp_bit5 () Int)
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
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(define-fun let0 () (_ BitVec 5) b)
(define-fun let1 () (_ BitVec 5) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf5_cmp_bit5)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 31)
(define-fun let11 () Int 0)
(define-fun let12 () Int 16)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 8)
(define-fun let18 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 4)
(define-fun let22 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 2)
(define-fun let26 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let11))
(define-fun let32 () Int (+ let31 let28 let24 let20 let16))
(define-fun let33 () Int (- let32))
(define-fun let34 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let12 let11))
(define-fun let37 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let38 () Bool (= let37 let13))
(define-fun let39 () Int (ite let38 let17 let11))
(define-fun let40 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let41 () Bool (= let40 let13))
(define-fun let42 () Int (ite let41 let21 let11))
(define-fun let43 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let44 () Bool (= let43 let13))
(define-fun let45 () Int (ite let44 let25 let11))
(define-fun let46 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let4 let11))
(define-fun let49 () Int (+ let48 let45 let42 let39 let36))
(define-fun let50 () Int (+ let49 let33 let10))
(define-fun let51 () Int 32)
(define-fun let52 () Int (* let3 let51))
(define-fun let53 () Int fresh_pf4_cmp_bit4)
(define-fun let54 () Int (* let53 let12))
(define-fun let55 () Int fresh_pf3_cmp_bit3)
(define-fun let56 () Int (* let55 let17))
(define-fun let57 () Int fresh_pf2_cmp_bit2)
(define-fun let58 () Int (* let57 let21))
(define-fun let59 () Int fresh_pf1_cmp_bit1)
(define-fun let60 () Int (* let59 let25))
(define-fun let61 () Int fresh_pf0_cmp_bit0)
(define-fun let62 () Int (+ let61 let60 let58 let56 let54 let52))
(define-fun let63 () Bool (= (mod (- let62 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let53 let53))
(define-fun let65 () Bool (= (mod (- let64 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let55 let55))
(define-fun let67 () Bool (= (mod (- let66 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let57 let57))
(define-fun let69 () Bool (= (mod (- let68 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let59 let59))
(define-fun let71 () Bool (= (mod (- let70 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let61 let61))
(define-fun let73 () Bool (= (mod (- let72 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Bool (and let73 let71 let69 let67 let65 let8 let63))
(define-fun let75 () Bool (=> let74 let9))
(define-fun let76 () Bool (not let75))
(define-fun let61!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let72!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let70!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let68!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let66!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let64!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let25!p () (Poly Int) (PConst 2))
(define-fun let60!p () (Poly Int) (PMul let59!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 4))
(define-fun let58!p () (Poly Int) (PMul let57!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 8))
(define-fun let56!p () (Poly Int) (PMul let55!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 16))
(define-fun let54!p () (Poly Int) (PMul let53!p let12!p))
(define-fun let51!p () (Poly Int) (PConst 32))
(define-fun let52!p () (Poly Int) (PMul let3!p let51!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let60!p) let58!p) let56!p) let54!p) let52!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_2) let25!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let42!p () (Poly Int) (PAdd (PMul (PConst sel_3) let21!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_4) let17!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_5) let12!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let49!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let48!p let45!p) let42!p) let39!p) let36!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_7) let25!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_8) let21!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_9) let17!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_10) let12!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let31!p let28!p) let24!p) let20!p) let16!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let10!p () (Poly Int) (PConst 31))
(define-fun let50!p () (Poly Int) (PAdd (PAdd let49!p let33!p) let10!p))
; native part
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 0
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 2
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 4
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 6
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 8
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 10
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let73) ; native 12
(assert let71) ; native 13
(assert let69) ; native 14
(assert let67) ; native 15
(assert let65) ; native 16
(assert let8) ; native 17
(assert let63) ; native 18
(assert (not let9)) ; native 19
; selector definitions
(assert (= sel_1 (ite let47 1 0))) ; def sel_1
(assert (= sel_2 (ite let44 1 0))) ; def sel_2
(assert (= sel_3 (ite let41 1 0))) ; def sel_3
(assert (= sel_4 (ite let38 1 0))) ; def sel_4
(assert (= sel_5 (ite let35 1 0))) ; def sel_5
(assert (= sel_6 (ite let30 1 0))) ; def sel_6
(assert (= sel_7 (ite let27 1 0))) ; def sel_7
(assert (= sel_8 (ite let23 1 0))) ; def sel_8
(assert (= sel_9 (ite let19 1 0))) ; def sel_9
(assert (= sel_10 (ite let15 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let72!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let70!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let68!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let66!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let64!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let62!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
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
