; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_9.smt2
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
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf9_cmp_bit9)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 511)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184257)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 128)
(define-fun let19 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 64)
(define-fun let24 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 32)
(define-fun let29 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 16)
(define-fun let34 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 8)
(define-fun let39 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 4)
(define-fun let44 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 2)
(define-fun let49 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let54 () Bool (= let53 let13))
(define-fun let55 () Int (ite let54 let4 let12))
(define-fun let56 () Int (+ let55 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let57 () Int (- let56))
(define-fun let58 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let4 let12))
(define-fun let61 () Int (* let60 let11))
(define-fun let62 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let4 let12))
(define-fun let65 () Int (* let64 let18))
(define-fun let66 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let4 let12))
(define-fun let69 () Int (* let68 let23))
(define-fun let70 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let4 let12))
(define-fun let73 () Int (* let72 let28))
(define-fun let74 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let33))
(define-fun let78 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let4 let12))
(define-fun let81 () Int (* let80 let38))
(define-fun let82 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let4 let12))
(define-fun let85 () Int (* let84 let43))
(define-fun let86 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let4 let12))
(define-fun let89 () Int (* let88 let48))
(define-fun let90 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let91 () Bool (= let90 let13))
(define-fun let92 () Int (ite let91 let4 let12))
(define-fun let93 () Int (+ let92 let89 let85 let81 let77 let73 let69 let65 let61))
(define-fun let94 () Int (+ let93 let57 let10))
(define-fun let95 () Int 512)
(define-fun let96 () Int (* let3 let95))
(define-fun let97 () Int 256)
(define-fun let98 () Int fresh_pf8_cmp_bit8)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Int fresh_pf7_cmp_bit7)
(define-fun let101 () Int (* let100 let18))
(define-fun let102 () Int fresh_pf6_cmp_bit6)
(define-fun let103 () Int (* let102 let23))
(define-fun let104 () Int fresh_pf5_cmp_bit5)
(define-fun let105 () Int (* let104 let28))
(define-fun let106 () Int fresh_pf4_cmp_bit4)
(define-fun let107 () Int (* let106 let33))
(define-fun let108 () Int fresh_pf3_cmp_bit3)
(define-fun let109 () Int (* let108 let38))
(define-fun let110 () Int fresh_pf2_cmp_bit2)
(define-fun let111 () Int (* let110 let43))
(define-fun let112 () Int fresh_pf1_cmp_bit1)
(define-fun let113 () Int (* let112 let48))
(define-fun let114 () Int fresh_pf0_cmp_bit0)
(define-fun let115 () Int (+ let114 let113 let111 let109 let107 let105 let103 let101 let99 let96))
(define-fun let116 () Bool (= (mod (- let115 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let98 let98))
(define-fun let118 () Bool (= (mod (- let117 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let100 let100))
(define-fun let120 () Bool (= (mod (- let119 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let102 let102))
(define-fun let122 () Bool (= (mod (- let121 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let104 let104))
(define-fun let124 () Bool (= (mod (- let123 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let106 let106))
(define-fun let126 () Bool (= (mod (- let125 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let108 let108))
(define-fun let128 () Bool (= (mod (- let127 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let110 let110))
(define-fun let130 () Bool (= (mod (- let129 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let112 let112))
(define-fun let132 () Bool (= (mod (- let131 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let114 let114))
(define-fun let134 () Bool (= (mod (- let133 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Bool (and let134 let132 let130 let128 let126 let124 let122 let120 let118 let8 let116))
(define-fun let136 () Bool (=> let135 let9))
(define-fun let137 () Bool (not let136))
(define-fun let114!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let133!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let131!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let129!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let127!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let125!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let123!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let121!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let119!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let117!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let48!p () (Poly Int) (PConst 2))
(define-fun let113!p () (Poly Int) (PMul let112!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 4))
(define-fun let111!p () (Poly Int) (PMul let110!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 8))
(define-fun let109!p () (Poly Int) (PMul let108!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 16))
(define-fun let107!p () (Poly Int) (PMul let106!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 32))
(define-fun let105!p () (Poly Int) (PMul let104!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 64))
(define-fun let103!p () (Poly Int) (PMul let102!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 128))
(define-fun let101!p () (Poly Int) (PMul let100!p let18!p))
(define-fun let97!p () (Poly Int) (PConst 256))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let95!p () (Poly Int) (PConst 512))
(define-fun let96!p () (Poly Int) (PMul let3!p let95!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let114!p let113!p) let111!p) let109!p) let107!p) let105!p) let103!p) let101!p) let99!p) let96!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let89!p () (Poly Int) (PMul let88!p let48!p))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let85!p () (Poly Int) (PMul let84!p let43!p))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let81!p () (Poly Int) (PMul let80!p let38!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let33!p))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let73!p () (Poly Int) (PMul let72!p let28!p))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let69!p () (Poly Int) (PMul let68!p let23!p))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let65!p () (Poly Int) (PMul let64!p let18!p))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184257))
(define-fun let61!p () (Poly Int) (PMul let60!p let11!p))
(define-fun let93!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let92!p let89!p) let85!p) let81!p) let77!p) let73!p) let69!p) let65!p) let61!p))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let56!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let55!p let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let10!p () (Poly Int) (PConst 511))
(define-fun let94!p () (Poly Int) (PAdd (PAdd let93!p let57!p) let10!p))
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
(assert let134) ; native 20
(assert let132) ; native 21
(assert let130) ; native 22
(assert let128) ; native 23
(assert let126) ; native 24
(assert let124) ; native 25
(assert let122) ; native 26
(assert let120) ; native 27
(assert let118) ; native 28
(assert let8) ; native 29
(assert let116) ; native 30
(assert (not let9)) ; native 31
; selector definitions
(assert (= sel_1 (ite let91 1 0))) ; def sel_1
(assert (= sel_2 (ite let87 1 0))) ; def sel_2
(assert (= sel_3 (ite let83 1 0))) ; def sel_3
(assert (= sel_4 (ite let79 1 0))) ; def sel_4
(assert (= sel_5 (ite let75 1 0))) ; def sel_5
(assert (= sel_6 (ite let71 1 0))) ; def sel_6
(assert (= sel_7 (ite let67 1 0))) ; def sel_7
(assert (= sel_8 (ite let63 1 0))) ; def sel_8
(assert (= sel_9 (ite let59 1 0))) ; def sel_9
(assert (= sel_10 (ite let54 1 0))) ; def sel_10
(assert (= sel_11 (ite let50 1 0))) ; def sel_11
(assert (= sel_12 (ite let45 1 0))) ; def sel_12
(assert (= sel_13 (ite let40 1 0))) ; def sel_13
(assert (= sel_14 (ite let35 1 0))) ; def sel_14
(assert (= sel_15 (ite let30 1 0))) ; def sel_15
(assert (= sel_16 (ite let25 1 0))) ; def sel_16
(assert (= sel_17 (ite let20 1 0))) ; def sel_17
(assert (= sel_18 (ite let15 1 0))) ; def sel_18
; algebraic part
(assert (eqmodP1 let133!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let131!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let129!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let127!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let125!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let123!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let121!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let119!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let117!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let115!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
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
