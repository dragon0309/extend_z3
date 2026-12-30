; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 12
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
(declare-fun b () (_ BitVec 6))
(declare-fun a () (_ BitVec 6))
(declare-fun fresh_pf6_cmp_bit6 () Int)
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
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(define-fun let0 () (_ BitVec 6) b)
(define-fun let1 () (_ BitVec 6) a)
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf6_cmp_bit6)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 63)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184481)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 16)
(define-fun let19 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 8)
(define-fun let24 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 4)
(define-fun let29 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 2)
(define-fun let34 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let4 let12))
(define-fun let41 () Int (+ let40 let37 let32 let27 let22 let17))
(define-fun let42 () Int (- let41))
(define-fun let43 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let44 () Bool (= let43 let13))
(define-fun let45 () Int (ite let44 let4 let12))
(define-fun let46 () Int (* let45 let11))
(define-fun let47 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let48 () Bool (= let47 let13))
(define-fun let49 () Int (ite let48 let4 let12))
(define-fun let50 () Int (* let49 let18))
(define-fun let51 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let52 () Bool (= let51 let13))
(define-fun let53 () Int (ite let52 let4 let12))
(define-fun let54 () Int (* let53 let23))
(define-fun let55 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let56 () Bool (= let55 let13))
(define-fun let57 () Int (ite let56 let4 let12))
(define-fun let58 () Int (* let57 let28))
(define-fun let59 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let33))
(define-fun let63 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let64 () Bool (= let63 let13))
(define-fun let65 () Int (ite let64 let4 let12))
(define-fun let66 () Int (+ let65 let62 let58 let54 let50 let46))
(define-fun let67 () Int (+ let66 let42 let10))
(define-fun let68 () Int 64)
(define-fun let69 () Int (* let3 let68))
(define-fun let70 () Int 32)
(define-fun let71 () Int fresh_pf5_cmp_bit5)
(define-fun let72 () Int (* let71 let70))
(define-fun let73 () Int fresh_pf4_cmp_bit4)
(define-fun let74 () Int (* let73 let18))
(define-fun let75 () Int fresh_pf3_cmp_bit3)
(define-fun let76 () Int (* let75 let23))
(define-fun let77 () Int fresh_pf2_cmp_bit2)
(define-fun let78 () Int (* let77 let28))
(define-fun let79 () Int fresh_pf1_cmp_bit1)
(define-fun let80 () Int (* let79 let33))
(define-fun let81 () Int fresh_pf0_cmp_bit0)
(define-fun let82 () Int (+ let81 let80 let78 let76 let74 let72 let69))
(define-fun let83 () Bool (= (mod (- let82 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let71 let71))
(define-fun let85 () Bool (= (mod (- let84 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let73 let73))
(define-fun let87 () Bool (= (mod (- let86 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let75 let75))
(define-fun let89 () Bool (= (mod (- let88 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let77 let77))
(define-fun let91 () Bool (= (mod (- let90 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let79 let79))
(define-fun let93 () Bool (= (mod (- let92 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let81 let81))
(define-fun let95 () Bool (= (mod (- let94 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (and let95 let93 let91 let89 let87 let85 let8 let83))
(define-fun let97 () Bool (=> let96 let9))
(define-fun let98 () Bool (not let97))
(define-fun let81!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let94!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let92!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let90!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let88!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let86!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let84!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let33!p () (Poly Int) (PConst 2))
(define-fun let80!p () (Poly Int) (PMul let79!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 4))
(define-fun let78!p () (Poly Int) (PMul let77!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 8))
(define-fun let76!p () (Poly Int) (PMul let75!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 16))
(define-fun let74!p () (Poly Int) (PMul let73!p let18!p))
(define-fun let70!p () (Poly Int) (PConst 32))
(define-fun let72!p () (Poly Int) (PMul let71!p let70!p))
(define-fun let68!p () (Poly Int) (PConst 64))
(define-fun let69!p () (Poly Int) (PMul let3!p let68!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let81!p let80!p) let78!p) let76!p) let74!p) let72!p) let69!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let33!p))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let58!p () (Poly Int) (PMul let57!p let28!p))
(define-fun let53!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let54!p () (Poly Int) (PMul let53!p let23!p))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let50!p () (Poly Int) (PMul let49!p let18!p))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184481))
(define-fun let46!p () (Poly Int) (PMul let45!p let11!p))
(define-fun let66!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let65!p let62!p) let58!p) let54!p) let50!p) let46!p))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let40!p let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let10!p () (Poly Int) (PConst 63))
(define-fun let67!p () (Poly Int) (PAdd (PAdd let66!p let42!p) let10!p))
; native part
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 0
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 2
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 4
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 6
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 8
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 10
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 12
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let95) ; native 14
(assert let93) ; native 15
(assert let91) ; native 16
(assert let89) ; native 17
(assert let87) ; native 18
(assert let85) ; native 19
(assert let8) ; native 20
(assert let83) ; native 21
(assert (not let9)) ; native 22
; selector definitions
(assert (= sel_1 (ite let64 1 0))) ; def sel_1
(assert (= sel_2 (ite let60 1 0))) ; def sel_2
(assert (= sel_3 (ite let56 1 0))) ; def sel_3
(assert (= sel_4 (ite let52 1 0))) ; def sel_4
(assert (= sel_5 (ite let48 1 0))) ; def sel_5
(assert (= sel_6 (ite let44 1 0))) ; def sel_6
(assert (= sel_7 (ite let39 1 0))) ; def sel_7
(assert (= sel_8 (ite let35 1 0))) ; def sel_8
(assert (= sel_9 (ite let30 1 0))) ; def sel_9
(assert (= sel_10 (ite let25 1 0))) ; def sel_10
(assert (= sel_11 (ite let20 1 0))) ; def sel_11
(assert (= sel_12 (ite let15 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let94!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let92!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let90!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let88!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let86!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let84!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let82!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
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
(check-sat)
(exit)
