; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvult_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 11/11/11/11 disj 0/0/0/0 neg 1/0/1/0 other 20/0/20/0; selectors 18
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
(declare-fun b () (_ BitVec 9))
(declare-fun a () (_ BitVec 9))
(declare-fun fresh_pf9_cmp_bit9 () Int)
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
(declare-fun sel_17 () Int)
(declare-fun sel_18 () Int)
(define-fun let0 () (_ BitVec 9) b)
(define-fun let1 () (_ BitVec 9) a)
(define-fun let2 () Bool (bvult let1 let0))
(define-fun let3 () Int fresh_pf9_cmp_bit9)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 511)
(define-fun let11 () Int 0)
(define-fun let12 () Int 256)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 128)
(define-fun let18 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 64)
(define-fun let22 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 32)
(define-fun let26 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 16)
(define-fun let30 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 8)
(define-fun let34 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 4)
(define-fun let38 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 2)
(define-fun let42 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let46 () Bool (= let45 let13))
(define-fun let47 () Int (ite let46 let4 let11))
(define-fun let48 () Int (+ let47 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let49 () Int (- let48))
(define-fun let50 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let12 let11))
(define-fun let53 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let54 () Bool (= let53 let13))
(define-fun let55 () Int (ite let54 let17 let11))
(define-fun let56 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let57 () Bool (= let56 let13))
(define-fun let58 () Int (ite let57 let21 let11))
(define-fun let59 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let25 let11))
(define-fun let62 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let29 let11))
(define-fun let65 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let66 () Bool (= let65 let13))
(define-fun let67 () Int (ite let66 let33 let11))
(define-fun let68 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let69 () Bool (= let68 let13))
(define-fun let70 () Int (ite let69 let37 let11))
(define-fun let71 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let72 () Bool (= let71 let13))
(define-fun let73 () Int (ite let72 let41 let11))
(define-fun let74 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let11))
(define-fun let77 () Int (+ let76 let73 let70 let67 let64 let61 let58 let55 let52))
(define-fun let78 () Int (+ let77 let49 let10))
(define-fun let79 () Int 512)
(define-fun let80 () Int (* let3 let79))
(define-fun let81 () Int fresh_pf8_cmp_bit8)
(define-fun let82 () Int (* let81 let12))
(define-fun let83 () Int fresh_pf7_cmp_bit7)
(define-fun let84 () Int (* let83 let17))
(define-fun let85 () Int fresh_pf6_cmp_bit6)
(define-fun let86 () Int (* let85 let21))
(define-fun let87 () Int fresh_pf5_cmp_bit5)
(define-fun let88 () Int (* let87 let25))
(define-fun let89 () Int fresh_pf4_cmp_bit4)
(define-fun let90 () Int (* let89 let29))
(define-fun let91 () Int fresh_pf3_cmp_bit3)
(define-fun let92 () Int (* let91 let33))
(define-fun let93 () Int fresh_pf2_cmp_bit2)
(define-fun let94 () Int (* let93 let37))
(define-fun let95 () Int fresh_pf1_cmp_bit1)
(define-fun let96 () Int (* let95 let41))
(define-fun let97 () Int fresh_pf0_cmp_bit0)
(define-fun let98 () Int (+ let97 let96 let94 let92 let90 let88 let86 let84 let82 let80))
(define-fun let99 () Bool (= (mod (- let98 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let81 let81))
(define-fun let101 () Bool (= (mod (- let100 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let83 let83))
(define-fun let103 () Bool (= (mod (- let102 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let85 let85))
(define-fun let105 () Bool (= (mod (- let104 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let87 let87))
(define-fun let107 () Bool (= (mod (- let106 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let89 let89))
(define-fun let109 () Bool (= (mod (- let108 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let91 let91))
(define-fun let111 () Bool (= (mod (- let110 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let93 let93))
(define-fun let113 () Bool (= (mod (- let112 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let95 let95))
(define-fun let115 () Bool (= (mod (- let114 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let97 let97))
(define-fun let117 () Bool (= (mod (- let116 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (and let117 let115 let113 let111 let109 let107 let105 let103 let101 let8 let99))
(define-fun let119 () Bool (=> let118 let9))
(define-fun let120 () Bool (not let119))
(define-fun let97!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let116!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let114!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let112!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let110!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let108!p () (Poly Int) (PMul let89!p let89!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let106!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let104!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let102!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let100!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let41!p () (Poly Int) (PConst 2))
(define-fun let96!p () (Poly Int) (PMul let95!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 4))
(define-fun let94!p () (Poly Int) (PMul let93!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 8))
(define-fun let92!p () (Poly Int) (PMul let91!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 16))
(define-fun let90!p () (Poly Int) (PMul let89!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 32))
(define-fun let88!p () (Poly Int) (PMul let87!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 64))
(define-fun let86!p () (Poly Int) (PMul let85!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 128))
(define-fun let84!p () (Poly Int) (PMul let83!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 256))
(define-fun let82!p () (Poly Int) (PMul let81!p let12!p))
(define-fun let79!p () (Poly Int) (PConst 512))
(define-fun let80!p () (Poly Int) (PMul let3!p let79!p))
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let97!p let96!p) let94!p) let92!p) let90!p) let88!p) let86!p) let84!p) let82!p) let80!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_2) let41!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_3) let37!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_4) let33!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_5) let29!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_6) let25!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_7) let21!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_8) let17!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_9) let12!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let77!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let76!p let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p) let52!p))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_11) let41!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_12) let37!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_13) let33!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_14) let29!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_15) let25!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_16) let21!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_17) let17!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_18) let12!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let47!p let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let49!p () (Poly Int) (PNeg let48!p))
(define-fun let10!p () (Poly Int) (PConst 511))
(define-fun let78!p () (Poly Int) (PAdd (PAdd let77!p let49!p) let10!p))
; native part
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 0
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 2
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 4
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 6
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 8
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 10
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 12
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 14
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 16
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 18
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let117) ; native 20
(assert let115) ; native 21
(assert let113) ; native 22
(assert let111) ; native 23
(assert let109) ; native 24
(assert let107) ; native 25
(assert let105) ; native 26
(assert let103) ; native 27
(assert let101) ; native 28
(assert let8) ; native 29
(assert let99) ; native 30
(assert (not let9)) ; native 31
; selector definitions
(assert (= sel_1 (ite let75 1 0))) ; def sel_1
(assert (= sel_2 (ite let72 1 0))) ; def sel_2
(assert (= sel_3 (ite let69 1 0))) ; def sel_3
(assert (= sel_4 (ite let66 1 0))) ; def sel_4
(assert (= sel_5 (ite let63 1 0))) ; def sel_5
(assert (= sel_6 (ite let60 1 0))) ; def sel_6
(assert (= sel_7 (ite let57 1 0))) ; def sel_7
(assert (= sel_8 (ite let54 1 0))) ; def sel_8
(assert (= sel_9 (ite let51 1 0))) ; def sel_9
(assert (= sel_10 (ite let46 1 0))) ; def sel_10
(assert (= sel_11 (ite let43 1 0))) ; def sel_11
(assert (= sel_12 (ite let39 1 0))) ; def sel_12
(assert (= sel_13 (ite let35 1 0))) ; def sel_13
(assert (= sel_14 (ite let31 1 0))) ; def sel_14
(assert (= sel_15 (ite let27 1 0))) ; def sel_15
(assert (= sel_16 (ite let23 1 0))) ; def sel_16
(assert (= sel_17 (ite let19 1 0))) ; def sel_17
(assert (= sel_18 (ite let15 1 0))) ; def sel_18
; algebraic part
(assert (eqmodP1 let116!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let114!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let112!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let110!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let108!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let106!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let104!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let102!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let100!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let98!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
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
(assert (eqP (PMul (PConst sel_17) (PSub (PConst sel_17) (PConst 1))) (PConst 0))) ; selfact sel_17
(assert (eqP (PMul (PConst sel_18) (PSub (PConst sel_18) (PConst 1))) (PConst 0))) ; selfact sel_18
(check-sat)
(exit)
