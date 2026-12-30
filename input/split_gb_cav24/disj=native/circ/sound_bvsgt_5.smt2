; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_5.smt2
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
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf5_cmp_bit5)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 31)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184497)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 8)
(define-fun let19 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 4)
(define-fun let24 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 2)
(define-fun let29 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let34 () Bool (= let33 let13))
(define-fun let35 () Int (ite let34 let4 let12))
(define-fun let36 () Int (+ let35 let32 let27 let22 let17))
(define-fun let37 () Int (- let36))
(define-fun let38 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let4 let12))
(define-fun let41 () Int (* let40 let11))
(define-fun let42 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let4 let12))
(define-fun let45 () Int (* let44 let18))
(define-fun let46 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let4 let12))
(define-fun let49 () Int (* let48 let23))
(define-fun let50 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let4 let12))
(define-fun let53 () Int (* let52 let28))
(define-fun let54 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (+ let56 let53 let49 let45 let41))
(define-fun let58 () Int (+ let57 let37 let10))
(define-fun let59 () Int 32)
(define-fun let60 () Int (* let3 let59))
(define-fun let61 () Int 16)
(define-fun let62 () Int fresh_pf4_cmp_bit4)
(define-fun let63 () Int (* let62 let61))
(define-fun let64 () Int fresh_pf3_cmp_bit3)
(define-fun let65 () Int (* let64 let18))
(define-fun let66 () Int fresh_pf2_cmp_bit2)
(define-fun let67 () Int (* let66 let23))
(define-fun let68 () Int fresh_pf1_cmp_bit1)
(define-fun let69 () Int (* let68 let28))
(define-fun let70 () Int fresh_pf0_cmp_bit0)
(define-fun let71 () Int (+ let70 let69 let67 let65 let63 let60))
(define-fun let72 () Bool (= (mod (- let71 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let62 let62))
(define-fun let74 () Bool (= (mod (- let73 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let64 let64))
(define-fun let76 () Bool (= (mod (- let75 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let66 let66))
(define-fun let78 () Bool (= (mod (- let77 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let68 let68))
(define-fun let80 () Bool (= (mod (- let79 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let70 let70))
(define-fun let82 () Bool (= (mod (- let81 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Bool (and let82 let80 let78 let76 let74 let8 let72))
(define-fun let84 () Bool (=> let83 let9))
(define-fun let85 () Bool (not let84))
(define-fun let70!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let81!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let79!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let77!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let75!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let73!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let28!p () (Poly Int) (PConst 2))
(define-fun let69!p () (Poly Int) (PMul let68!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 4))
(define-fun let67!p () (Poly Int) (PMul let66!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 8))
(define-fun let65!p () (Poly Int) (PMul let64!p let18!p))
(define-fun let61!p () (Poly Int) (PConst 16))
(define-fun let63!p () (Poly Int) (PMul let62!p let61!p))
(define-fun let59!p () (Poly Int) (PConst 32))
(define-fun let60!p () (Poly Int) (PMul let3!p let59!p))
(define-fun let71!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let70!p let69!p) let67!p) let65!p) let63!p) let60!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let53!p () (Poly Int) (PMul let52!p let28!p))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let49!p () (Poly Int) (PMul let48!p let23!p))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let45!p () (Poly Int) (PMul let44!p let18!p))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184497))
(define-fun let41!p () (Poly Int) (PMul let40!p let11!p))
(define-fun let57!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let56!p let53!p) let49!p) let45!p) let41!p))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let35!p let32!p) let27!p) let22!p) let17!p))
(define-fun let37!p () (Poly Int) (PNeg let36!p))
(define-fun let10!p () (Poly Int) (PConst 31))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let57!p let37!p) let10!p))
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
(assert let82) ; native 12
(assert let80) ; native 13
(assert let78) ; native 14
(assert let76) ; native 15
(assert let74) ; native 16
(assert let8) ; native 17
(assert let72) ; native 18
(assert (not let9)) ; native 19
; selector definitions
(assert (= sel_1 (ite let55 1 0))) ; def sel_1
(assert (= sel_2 (ite let51 1 0))) ; def sel_2
(assert (= sel_3 (ite let47 1 0))) ; def sel_3
(assert (= sel_4 (ite let43 1 0))) ; def sel_4
(assert (= sel_5 (ite let39 1 0))) ; def sel_5
(assert (= sel_6 (ite let34 1 0))) ; def sel_6
(assert (= sel_7 (ite let30 1 0))) ; def sel_7
(assert (= sel_8 (ite let25 1 0))) ; def sel_8
(assert (= sel_9 (ite let20 1 0))) ; def sel_9
(assert (= sel_10 (ite let15 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let81!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let79!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let77!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let75!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let73!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let71!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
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
