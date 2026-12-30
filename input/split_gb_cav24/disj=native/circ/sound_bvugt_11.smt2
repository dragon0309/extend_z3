; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 13/13/13/13 disj 0/0/0/0 neg 1/0/1/0 other 24/0/24/0; selectors 22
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
(declare-fun b () (_ BitVec 11))
(declare-fun a () (_ BitVec 11))
(declare-fun fresh_pf11_cmp_bit11 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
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
(declare-fun sel_19 () Int)
(declare-fun sel_20 () Int)
(declare-fun sel_21 () Int)
(declare-fun sel_22 () Int)
(define-fun let0 () (_ BitVec 11) b)
(define-fun let1 () (_ BitVec 11) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf11_cmp_bit11)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2047)
(define-fun let11 () Int 0)
(define-fun let12 () Int 1024)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 512)
(define-fun let18 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 256)
(define-fun let22 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 128)
(define-fun let26 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 64)
(define-fun let30 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 32)
(define-fun let34 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 16)
(define-fun let38 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 8)
(define-fun let42 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 4)
(define-fun let46 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 2)
(define-fun let50 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let54 () Bool (= let53 let13))
(define-fun let55 () Int (ite let54 let4 let11))
(define-fun let56 () Int (+ let55 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let57 () Int (- let56))
(define-fun let58 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let12 let11))
(define-fun let61 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let62 () Bool (= let61 let13))
(define-fun let63 () Int (ite let62 let17 let11))
(define-fun let64 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let21 let11))
(define-fun let67 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let68 () Bool (= let67 let13))
(define-fun let69 () Int (ite let68 let25 let11))
(define-fun let70 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let29 let11))
(define-fun let73 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let74 () Bool (= let73 let13))
(define-fun let75 () Int (ite let74 let33 let11))
(define-fun let76 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let77 () Bool (= let76 let13))
(define-fun let78 () Int (ite let77 let37 let11))
(define-fun let79 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let41 let11))
(define-fun let82 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let45 let11))
(define-fun let85 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let86 () Bool (= let85 let13))
(define-fun let87 () Int (ite let86 let49 let11))
(define-fun let88 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let89 () Bool (= let88 let13))
(define-fun let90 () Int (ite let89 let4 let11))
(define-fun let91 () Int (+ let90 let87 let84 let81 let78 let75 let72 let69 let66 let63 let60))
(define-fun let92 () Int (+ let91 let57 let10))
(define-fun let93 () Int 2048)
(define-fun let94 () Int (* let3 let93))
(define-fun let95 () Int fresh_pf10_cmp_bit10)
(define-fun let96 () Int (* let95 let12))
(define-fun let97 () Int fresh_pf9_cmp_bit9)
(define-fun let98 () Int (* let97 let17))
(define-fun let99 () Int fresh_pf8_cmp_bit8)
(define-fun let100 () Int (* let99 let21))
(define-fun let101 () Int fresh_pf7_cmp_bit7)
(define-fun let102 () Int (* let101 let25))
(define-fun let103 () Int fresh_pf6_cmp_bit6)
(define-fun let104 () Int (* let103 let29))
(define-fun let105 () Int fresh_pf5_cmp_bit5)
(define-fun let106 () Int (* let105 let33))
(define-fun let107 () Int fresh_pf4_cmp_bit4)
(define-fun let108 () Int (* let107 let37))
(define-fun let109 () Int fresh_pf3_cmp_bit3)
(define-fun let110 () Int (* let109 let41))
(define-fun let111 () Int fresh_pf2_cmp_bit2)
(define-fun let112 () Int (* let111 let45))
(define-fun let113 () Int fresh_pf1_cmp_bit1)
(define-fun let114 () Int (* let113 let49))
(define-fun let115 () Int fresh_pf0_cmp_bit0)
(define-fun let116 () Int (+ let115 let114 let112 let110 let108 let106 let104 let102 let100 let98 let96 let94))
(define-fun let117 () Bool (= (mod (- let116 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let95 let95))
(define-fun let119 () Bool (= (mod (- let118 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let97 let97))
(define-fun let121 () Bool (= (mod (- let120 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let99 let99))
(define-fun let123 () Bool (= (mod (- let122 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let101 let101))
(define-fun let125 () Bool (= (mod (- let124 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let103 let103))
(define-fun let127 () Bool (= (mod (- let126 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let105 let105))
(define-fun let129 () Bool (= (mod (- let128 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let107 let107))
(define-fun let131 () Bool (= (mod (- let130 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let109 let109))
(define-fun let133 () Bool (= (mod (- let132 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let111 let111))
(define-fun let135 () Bool (= (mod (- let134 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let113 let113))
(define-fun let137 () Bool (= (mod (- let136 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let115 let115))
(define-fun let139 () Bool (= (mod (- let138 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Bool (and let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let8 let117))
(define-fun let141 () Bool (=> let140 let9))
(define-fun let142 () Bool (not let141))
(define-fun let115!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let138!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let136!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let134!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let132!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let130!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let128!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let126!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let124!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let122!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let120!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let118!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let49!p () (Poly Int) (PConst 2))
(define-fun let114!p () (Poly Int) (PMul let113!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 4))
(define-fun let112!p () (Poly Int) (PMul let111!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 8))
(define-fun let110!p () (Poly Int) (PMul let109!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 16))
(define-fun let108!p () (Poly Int) (PMul let107!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 32))
(define-fun let106!p () (Poly Int) (PMul let105!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 64))
(define-fun let104!p () (Poly Int) (PMul let103!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 128))
(define-fun let102!p () (Poly Int) (PMul let101!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 256))
(define-fun let100!p () (Poly Int) (PMul let99!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 512))
(define-fun let98!p () (Poly Int) (PMul let97!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 1024))
(define-fun let96!p () (Poly Int) (PMul let95!p let12!p))
(define-fun let93!p () (Poly Int) (PConst 2048))
(define-fun let94!p () (Poly Int) (PMul let3!p let93!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let115!p let114!p) let112!p) let110!p) let108!p) let106!p) let104!p) let102!p) let100!p) let98!p) let96!p) let94!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_2) let49!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_3) let45!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_4) let41!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_5) let37!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_6) let33!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_7) let29!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_8) let25!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_9) let21!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_10) let17!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_11) let12!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let91!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let90!p let87!p) let84!p) let81!p) let78!p) let75!p) let72!p) let69!p) let66!p) let63!p) let60!p))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_13) let49!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_14) let45!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_15) let41!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_16) let37!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_17) let33!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_18) let29!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_19) let25!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_20) let21!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_21) let17!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_22) let12!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let55!p let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let57!p () (Poly Int) (PNeg let56!p))
(define-fun let10!p () (Poly Int) (PConst 2047))
(define-fun let92!p () (Poly Int) (PAdd (PAdd let91!p let57!p) let10!p))
; native part
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 0
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 2
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 4
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 6
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 8
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 10
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 12
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 14
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 16
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 18
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 20
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 22
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let139) ; native 24
(assert let137) ; native 25
(assert let135) ; native 26
(assert let133) ; native 27
(assert let131) ; native 28
(assert let129) ; native 29
(assert let127) ; native 30
(assert let125) ; native 31
(assert let123) ; native 32
(assert let121) ; native 33
(assert let119) ; native 34
(assert let8) ; native 35
(assert let117) ; native 36
(assert (not let9)) ; native 37
; selector definitions
(assert (= sel_1 (ite let89 1 0))) ; def sel_1
(assert (= sel_2 (ite let86 1 0))) ; def sel_2
(assert (= sel_3 (ite let83 1 0))) ; def sel_3
(assert (= sel_4 (ite let80 1 0))) ; def sel_4
(assert (= sel_5 (ite let77 1 0))) ; def sel_5
(assert (= sel_6 (ite let74 1 0))) ; def sel_6
(assert (= sel_7 (ite let71 1 0))) ; def sel_7
(assert (= sel_8 (ite let68 1 0))) ; def sel_8
(assert (= sel_9 (ite let65 1 0))) ; def sel_9
(assert (= sel_10 (ite let62 1 0))) ; def sel_10
(assert (= sel_11 (ite let59 1 0))) ; def sel_11
(assert (= sel_12 (ite let54 1 0))) ; def sel_12
(assert (= sel_13 (ite let51 1 0))) ; def sel_13
(assert (= sel_14 (ite let47 1 0))) ; def sel_14
(assert (= sel_15 (ite let43 1 0))) ; def sel_15
(assert (= sel_16 (ite let39 1 0))) ; def sel_16
(assert (= sel_17 (ite let35 1 0))) ; def sel_17
(assert (= sel_18 (ite let31 1 0))) ; def sel_18
(assert (= sel_19 (ite let27 1 0))) ; def sel_19
(assert (= sel_20 (ite let23 1 0))) ; def sel_20
(assert (= sel_21 (ite let19 1 0))) ; def sel_21
(assert (= sel_22 (ite let15 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let138!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let136!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let134!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let132!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let130!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let128!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let126!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let124!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let122!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let120!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let118!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let116!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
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
(assert (eqP (PMul (PConst sel_19) (PSub (PConst sel_19) (PConst 1))) (PConst 0))) ; selfact sel_19
(assert (eqP (PMul (PConst sel_20) (PSub (PConst sel_20) (PConst 1))) (PConst 0))) ; selfact sel_20
(assert (eqP (PMul (PConst sel_21) (PSub (PConst sel_21) (PConst 1))) (PConst 0))) ; selfact sel_21
(assert (eqP (PMul (PConst sel_22) (PSub (PConst sel_22) (PConst 1))) (PConst 0))) ; selfact sel_22
(check-sat)
(exit)
