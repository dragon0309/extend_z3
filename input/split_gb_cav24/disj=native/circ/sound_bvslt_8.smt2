; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_8.smt2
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
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf8_cmp_bit8)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 255)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184385)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 64)
(define-fun let19 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 32)
(define-fun let24 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 16)
(define-fun let29 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 8)
(define-fun let34 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 4)
(define-fun let39 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 2)
(define-fun let44 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let49 () Bool (= let48 let13))
(define-fun let50 () Int (ite let49 let4 let12))
(define-fun let51 () Int (+ let50 let47 let42 let37 let32 let27 let22 let17))
(define-fun let52 () Int (- let51))
(define-fun let53 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let54 () Bool (= let53 let13))
(define-fun let55 () Int (ite let54 let4 let12))
(define-fun let56 () Int (* let55 let11))
(define-fun let57 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let58 () Bool (= let57 let13))
(define-fun let59 () Int (ite let58 let4 let12))
(define-fun let60 () Int (* let59 let18))
(define-fun let61 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let62 () Bool (= let61 let13))
(define-fun let63 () Int (ite let62 let4 let12))
(define-fun let64 () Int (* let63 let23))
(define-fun let65 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let66 () Bool (= let65 let13))
(define-fun let67 () Int (ite let66 let4 let12))
(define-fun let68 () Int (* let67 let28))
(define-fun let69 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let33))
(define-fun let73 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let74 () Bool (= let73 let13))
(define-fun let75 () Int (ite let74 let4 let12))
(define-fun let76 () Int (* let75 let38))
(define-fun let77 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let78 () Bool (= let77 let13))
(define-fun let79 () Int (ite let78 let4 let12))
(define-fun let80 () Int (* let79 let43))
(define-fun let81 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let82 () Bool (= let81 let13))
(define-fun let83 () Int (ite let82 let4 let12))
(define-fun let84 () Int (+ let83 let80 let76 let72 let68 let64 let60 let56))
(define-fun let85 () Int (+ let84 let52 let10))
(define-fun let86 () Int 256)
(define-fun let87 () Int (* let3 let86))
(define-fun let88 () Int 128)
(define-fun let89 () Int fresh_pf7_cmp_bit7)
(define-fun let90 () Int (* let89 let88))
(define-fun let91 () Int fresh_pf6_cmp_bit6)
(define-fun let92 () Int (* let91 let18))
(define-fun let93 () Int fresh_pf5_cmp_bit5)
(define-fun let94 () Int (* let93 let23))
(define-fun let95 () Int fresh_pf4_cmp_bit4)
(define-fun let96 () Int (* let95 let28))
(define-fun let97 () Int fresh_pf3_cmp_bit3)
(define-fun let98 () Int (* let97 let33))
(define-fun let99 () Int fresh_pf2_cmp_bit2)
(define-fun let100 () Int (* let99 let38))
(define-fun let101 () Int fresh_pf1_cmp_bit1)
(define-fun let102 () Int (* let101 let43))
(define-fun let103 () Int fresh_pf0_cmp_bit0)
(define-fun let104 () Int (+ let103 let102 let100 let98 let96 let94 let92 let90 let87))
(define-fun let105 () Bool (= (mod (- let104 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let89 let89))
(define-fun let107 () Bool (= (mod (- let106 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let91 let91))
(define-fun let109 () Bool (= (mod (- let108 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let93 let93))
(define-fun let111 () Bool (= (mod (- let110 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let95 let95))
(define-fun let113 () Bool (= (mod (- let112 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let97 let97))
(define-fun let115 () Bool (= (mod (- let114 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let99 let99))
(define-fun let117 () Bool (= (mod (- let116 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let101 let101))
(define-fun let119 () Bool (= (mod (- let118 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let103 let103))
(define-fun let121 () Bool (= (mod (- let120 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Bool (and let121 let119 let117 let115 let113 let111 let109 let107 let8 let105))
(define-fun let123 () Bool (=> let122 let9))
(define-fun let124 () Bool (not let123))
(define-fun let103!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let120!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let118!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let116!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let114!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let112!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let110!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let108!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let106!p () (Poly Int) (PMul let89!p let89!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let43!p () (Poly Int) (PConst 2))
(define-fun let102!p () (Poly Int) (PMul let101!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 4))
(define-fun let100!p () (Poly Int) (PMul let99!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 8))
(define-fun let98!p () (Poly Int) (PMul let97!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 16))
(define-fun let96!p () (Poly Int) (PMul let95!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 32))
(define-fun let94!p () (Poly Int) (PMul let93!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 64))
(define-fun let92!p () (Poly Int) (PMul let91!p let18!p))
(define-fun let88!p () (Poly Int) (PConst 128))
(define-fun let90!p () (Poly Int) (PMul let89!p let88!p))
(define-fun let86!p () (Poly Int) (PConst 256))
(define-fun let87!p () (Poly Int) (PMul let3!p let86!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let103!p let102!p) let100!p) let98!p) let96!p) let94!p) let92!p) let90!p) let87!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let80!p () (Poly Int) (PMul let79!p let43!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let76!p () (Poly Int) (PMul let75!p let38!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let33!p))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let68!p () (Poly Int) (PMul let67!p let28!p))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let64!p () (Poly Int) (PMul let63!p let23!p))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let60!p () (Poly Int) (PMul let59!p let18!p))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184385))
(define-fun let56!p () (Poly Int) (PMul let55!p let11!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let83!p let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let50!p let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let10!p () (Poly Int) (PConst 255))
(define-fun let85!p () (Poly Int) (PAdd (PAdd let84!p let52!p) let10!p))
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
(assert let121) ; native 18
(assert let119) ; native 19
(assert let117) ; native 20
(assert let115) ; native 21
(assert let113) ; native 22
(assert let111) ; native 23
(assert let109) ; native 24
(assert let107) ; native 25
(assert let8) ; native 26
(assert let105) ; native 27
(assert (not let9)) ; native 28
; selector definitions
(assert (= sel_1 (ite let82 1 0))) ; def sel_1
(assert (= sel_2 (ite let78 1 0))) ; def sel_2
(assert (= sel_3 (ite let74 1 0))) ; def sel_3
(assert (= sel_4 (ite let70 1 0))) ; def sel_4
(assert (= sel_5 (ite let66 1 0))) ; def sel_5
(assert (= sel_6 (ite let62 1 0))) ; def sel_6
(assert (= sel_7 (ite let58 1 0))) ; def sel_7
(assert (= sel_8 (ite let54 1 0))) ; def sel_8
(assert (= sel_9 (ite let49 1 0))) ; def sel_9
(assert (= sel_10 (ite let45 1 0))) ; def sel_10
(assert (= sel_11 (ite let40 1 0))) ; def sel_11
(assert (= sel_12 (ite let35 1 0))) ; def sel_12
(assert (= sel_13 (ite let30 1 0))) ; def sel_13
(assert (= sel_14 (ite let25 1 0))) ; def sel_14
(assert (= sel_15 (ite let20 1 0))) ; def sel_15
(assert (= sel_16 (ite let15 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let120!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let118!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let116!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let114!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let112!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let110!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let108!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let106!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let104!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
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
