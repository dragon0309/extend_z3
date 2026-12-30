; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/0/1/0 other 18/0/18/0; selectors 16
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
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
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
(declare-fun sel_13 () Int)
(declare-fun sel_14 () Int)
(declare-fun sel_15 () Int)
(declare-fun sel_16 () Int)
(define-fun let0 () (_ BitVec 8) b)
(define-fun let1 () (_ BitVec 8) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf8_cmp_bit8)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 255)
(define-fun let11 () Int 0)
(define-fun let12 () Int 128)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 64)
(define-fun let18 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 32)
(define-fun let22 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 16)
(define-fun let26 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 8)
(define-fun let30 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 4)
(define-fun let34 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 2)
(define-fun let38 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let42 () Bool (= let41 let13))
(define-fun let43 () Int (ite let42 let4 let11))
(define-fun let44 () Int (+ let43 let40 let36 let32 let28 let24 let20 let16))
(define-fun let45 () Int (- let44))
(define-fun let46 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let12 let11))
(define-fun let49 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let17 let11))
(define-fun let52 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let53 () Bool (= let52 let13))
(define-fun let54 () Int (ite let53 let21 let11))
(define-fun let55 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let56 () Bool (= let55 let13))
(define-fun let57 () Int (ite let56 let25 let11))
(define-fun let58 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let29 let11))
(define-fun let61 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let62 () Bool (= let61 let13))
(define-fun let63 () Int (ite let62 let33 let11))
(define-fun let64 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let37 let11))
(define-fun let67 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let68 () Bool (= let67 let13))
(define-fun let69 () Int (ite let68 let4 let11))
(define-fun let70 () Int (+ let69 let66 let63 let60 let57 let54 let51 let48))
(define-fun let71 () Int (+ let70 let45 let10))
(define-fun let72 () Int 256)
(define-fun let73 () Int (* let3 let72))
(define-fun let74 () Int fresh_pf7_cmp_bit7)
(define-fun let75 () Int (* let74 let12))
(define-fun let76 () Int fresh_pf6_cmp_bit6)
(define-fun let77 () Int (* let76 let17))
(define-fun let78 () Int fresh_pf5_cmp_bit5)
(define-fun let79 () Int (* let78 let21))
(define-fun let80 () Int fresh_pf4_cmp_bit4)
(define-fun let81 () Int (* let80 let25))
(define-fun let82 () Int fresh_pf3_cmp_bit3)
(define-fun let83 () Int (* let82 let29))
(define-fun let84 () Int fresh_pf2_cmp_bit2)
(define-fun let85 () Int (* let84 let33))
(define-fun let86 () Int fresh_pf1_cmp_bit1)
(define-fun let87 () Int (* let86 let37))
(define-fun let88 () Int fresh_pf0_cmp_bit0)
(define-fun let89 () Int (+ let88 let87 let85 let83 let81 let79 let77 let75 let73))
(define-fun let90 () Bool (= (mod (- let89 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let74 let74))
(define-fun let92 () Bool (= (mod (- let91 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let76 let76))
(define-fun let94 () Bool (= (mod (- let93 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let78 let78))
(define-fun let96 () Bool (= (mod (- let95 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let80 let80))
(define-fun let98 () Bool (= (mod (- let97 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let82 let82))
(define-fun let100 () Bool (= (mod (- let99 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let84 let84))
(define-fun let102 () Bool (= (mod (- let101 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let86 let86))
(define-fun let104 () Bool (= (mod (- let103 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let88 let88))
(define-fun let106 () Bool (= (mod (- let105 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (and let106 let104 let102 let100 let98 let96 let94 let92 let8 let90))
(define-fun let108 () Bool (=> let107 let9))
(define-fun let109 () Bool (not let108))
(define-fun let88!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let105!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let103!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let101!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let99!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let97!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let95!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let93!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let91!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let37!p () (Poly Int) (PConst 2))
(define-fun let87!p () (Poly Int) (PMul let86!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 4))
(define-fun let85!p () (Poly Int) (PMul let84!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 8))
(define-fun let83!p () (Poly Int) (PMul let82!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 16))
(define-fun let81!p () (Poly Int) (PMul let80!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 32))
(define-fun let79!p () (Poly Int) (PMul let78!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 64))
(define-fun let77!p () (Poly Int) (PMul let76!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 128))
(define-fun let75!p () (Poly Int) (PMul let74!p let12!p))
(define-fun let72!p () (Poly Int) (PConst 256))
(define-fun let73!p () (Poly Int) (PMul let3!p let72!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let88!p let87!p) let85!p) let83!p) let81!p) let79!p) let77!p) let75!p) let73!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_2) let37!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_3) let33!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_4) let29!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_5) let25!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_6) let21!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_7) let17!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_8) let12!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let70!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let69!p let66!p) let63!p) let60!p) let57!p) let54!p) let51!p) let48!p))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_10) let37!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_11) let33!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_12) let29!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_13) let25!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_14) let21!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_15) let17!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_16) let12!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let43!p let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let45!p () (Poly Int) (PNeg let44!p))
(define-fun let10!p () (Poly Int) (PConst 255))
(define-fun let71!p () (Poly Int) (PAdd (PAdd let70!p let45!p) let10!p))
; native part
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 0
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 2
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 4
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 6
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 8
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 10
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 12
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 14
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 16
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert let106) ; native 18
(assert let104) ; native 19
(assert let102) ; native 20
(assert let100) ; native 21
(assert let98) ; native 22
(assert let96) ; native 23
(assert let94) ; native 24
(assert let92) ; native 25
(assert let8) ; native 26
(assert let90) ; native 27
(assert (not let9)) ; native 28
; selector definitions
(assert (= sel_1 (ite let68 1 0))) ; def sel_1
(assert (= sel_2 (ite let65 1 0))) ; def sel_2
(assert (= sel_3 (ite let62 1 0))) ; def sel_3
(assert (= sel_4 (ite let59 1 0))) ; def sel_4
(assert (= sel_5 (ite let56 1 0))) ; def sel_5
(assert (= sel_6 (ite let53 1 0))) ; def sel_6
(assert (= sel_7 (ite let50 1 0))) ; def sel_7
(assert (= sel_8 (ite let47 1 0))) ; def sel_8
(assert (= sel_9 (ite let42 1 0))) ; def sel_9
(assert (= sel_10 (ite let39 1 0))) ; def sel_10
(assert (= sel_11 (ite let35 1 0))) ; def sel_11
(assert (= sel_12 (ite let31 1 0))) ; def sel_12
(assert (= sel_13 (ite let27 1 0))) ; def sel_13
(assert (= sel_14 (ite let23 1 0))) ; def sel_14
(assert (= sel_15 (ite let19 1 0))) ; def sel_15
(assert (= sel_16 (ite let15 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let105!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let103!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let101!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let99!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let97!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let95!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let93!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let91!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let89!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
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
(check-sat)
(exit)
