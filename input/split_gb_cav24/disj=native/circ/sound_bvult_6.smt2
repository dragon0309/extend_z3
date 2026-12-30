; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvult_6.smt2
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
(define-fun let2 () Bool (bvult let1 let0))
(define-fun let3 () Int fresh_pf6_cmp_bit6)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 63)
(define-fun let11 () Int 0)
(define-fun let12 () Int 32)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 16)
(define-fun let18 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 8)
(define-fun let22 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 4)
(define-fun let26 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 2)
(define-fun let30 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let34 () Bool (= let33 let13))
(define-fun let35 () Int (ite let34 let4 let11))
(define-fun let36 () Int (+ let35 let32 let28 let24 let20 let16))
(define-fun let37 () Int (- let36))
(define-fun let38 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let12 let11))
(define-fun let41 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let42 () Bool (= let41 let13))
(define-fun let43 () Int (ite let42 let17 let11))
(define-fun let44 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let21 let11))
(define-fun let47 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let48 () Bool (= let47 let13))
(define-fun let49 () Int (ite let48 let25 let11))
(define-fun let50 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let29 let11))
(define-fun let53 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let54 () Bool (= let53 let13))
(define-fun let55 () Int (ite let54 let4 let11))
(define-fun let56 () Int (+ let55 let52 let49 let46 let43 let40))
(define-fun let57 () Int (+ let56 let37 let10))
(define-fun let58 () Int 64)
(define-fun let59 () Int (* let3 let58))
(define-fun let60 () Int fresh_pf5_cmp_bit5)
(define-fun let61 () Int (* let60 let12))
(define-fun let62 () Int fresh_pf4_cmp_bit4)
(define-fun let63 () Int (* let62 let17))
(define-fun let64 () Int fresh_pf3_cmp_bit3)
(define-fun let65 () Int (* let64 let21))
(define-fun let66 () Int fresh_pf2_cmp_bit2)
(define-fun let67 () Int (* let66 let25))
(define-fun let68 () Int fresh_pf1_cmp_bit1)
(define-fun let69 () Int (* let68 let29))
(define-fun let70 () Int fresh_pf0_cmp_bit0)
(define-fun let71 () Int (+ let70 let69 let67 let65 let63 let61 let59))
(define-fun let72 () Bool (= (mod (- let71 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let60 let60))
(define-fun let74 () Bool (= (mod (- let73 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let62 let62))
(define-fun let76 () Bool (= (mod (- let75 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let64 let64))
(define-fun let78 () Bool (= (mod (- let77 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let66 let66))
(define-fun let80 () Bool (= (mod (- let79 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let68 let68))
(define-fun let82 () Bool (= (mod (- let81 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let70 let70))
(define-fun let84 () Bool (= (mod (- let83 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let82 let80 let78 let76 let74 let8 let72))
(define-fun let86 () Bool (=> let85 let9))
(define-fun let87 () Bool (not let86))
(define-fun let70!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let83!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let81!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let79!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let77!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let75!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let73!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let29!p () (Poly Int) (PConst 2))
(define-fun let69!p () (Poly Int) (PMul let68!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 4))
(define-fun let67!p () (Poly Int) (PMul let66!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 8))
(define-fun let65!p () (Poly Int) (PMul let64!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 16))
(define-fun let63!p () (Poly Int) (PMul let62!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 32))
(define-fun let61!p () (Poly Int) (PMul let60!p let12!p))
(define-fun let58!p () (Poly Int) (PConst 64))
(define-fun let59!p () (Poly Int) (PMul let3!p let58!p))
(define-fun let71!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let70!p let69!p) let67!p) let65!p) let63!p) let61!p) let59!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_2) let29!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_3) let25!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_4) let21!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_5) let17!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_6) let12!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let55!p let52!p) let49!p) let46!p) let43!p) let40!p))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_8) let29!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_9) let25!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_10) let21!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_11) let17!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_12) let12!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let35!p let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let37!p () (Poly Int) (PNeg let36!p))
(define-fun let10!p () (Poly Int) (PConst 63))
(define-fun let57!p () (Poly Int) (PAdd (PAdd let56!p let37!p) let10!p))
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
(assert let84) ; native 14
(assert let82) ; native 15
(assert let80) ; native 16
(assert let78) ; native 17
(assert let76) ; native 18
(assert let74) ; native 19
(assert let8) ; native 20
(assert let72) ; native 21
(assert (not let9)) ; native 22
; selector definitions
(assert (= sel_1 (ite let54 1 0))) ; def sel_1
(assert (= sel_2 (ite let51 1 0))) ; def sel_2
(assert (= sel_3 (ite let48 1 0))) ; def sel_3
(assert (= sel_4 (ite let45 1 0))) ; def sel_4
(assert (= sel_5 (ite let42 1 0))) ; def sel_5
(assert (= sel_6 (ite let39 1 0))) ; def sel_6
(assert (= sel_7 (ite let34 1 0))) ; def sel_7
(assert (= sel_8 (ite let31 1 0))) ; def sel_8
(assert (= sel_9 (ite let27 1 0))) ; def sel_9
(assert (= sel_10 (ite let23 1 0))) ; def sel_10
(assert (= sel_11 (ite let19 1 0))) ; def sel_11
(assert (= sel_12 (ite let15 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let83!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let81!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let79!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let77!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let75!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let73!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let71!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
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
