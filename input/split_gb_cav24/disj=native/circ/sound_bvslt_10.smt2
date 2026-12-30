; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/0/1/0 other 22/0/22/0; selectors 20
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
(declare-fun b () (_ BitVec 10))
(declare-fun a () (_ BitVec 10))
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
(define-fun let0 () (_ BitVec 10) b)
(define-fun let1 () (_ BitVec 10) a)
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf10_cmp_bit10)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 1023)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184001)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 256)
(define-fun let19 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 128)
(define-fun let24 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 64)
(define-fun let29 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 32)
(define-fun let34 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 16)
(define-fun let39 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 8)
(define-fun let44 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 4)
(define-fun let49 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 2)
(define-fun let54 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let4 let12))
(define-fun let61 () Int (+ let60 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let62 () Int (- let61))
(define-fun let63 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let64 () Bool (= let63 let13))
(define-fun let65 () Int (ite let64 let4 let12))
(define-fun let66 () Int (* let65 let11))
(define-fun let67 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let68 () Bool (= let67 let13))
(define-fun let69 () Int (ite let68 let4 let12))
(define-fun let70 () Int (* let69 let18))
(define-fun let71 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let72 () Bool (= let71 let13))
(define-fun let73 () Int (ite let72 let4 let12))
(define-fun let74 () Int (* let73 let23))
(define-fun let75 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let76 () Bool (= let75 let13))
(define-fun let77 () Int (ite let76 let4 let12))
(define-fun let78 () Int (* let77 let28))
(define-fun let79 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let33))
(define-fun let83 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let84 () Bool (= let83 let13))
(define-fun let85 () Int (ite let84 let4 let12))
(define-fun let86 () Int (* let85 let38))
(define-fun let87 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let88 () Bool (= let87 let13))
(define-fun let89 () Int (ite let88 let4 let12))
(define-fun let90 () Int (* let89 let43))
(define-fun let91 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let92 () Bool (= let91 let13))
(define-fun let93 () Int (ite let92 let4 let12))
(define-fun let94 () Int (* let93 let48))
(define-fun let95 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let96 () Bool (= let95 let13))
(define-fun let97 () Int (ite let96 let4 let12))
(define-fun let98 () Int (* let97 let53))
(define-fun let99 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let100 () Bool (= let99 let13))
(define-fun let101 () Int (ite let100 let4 let12))
(define-fun let102 () Int (+ let101 let98 let94 let90 let86 let82 let78 let74 let70 let66))
(define-fun let103 () Int (+ let102 let62 let10))
(define-fun let104 () Int 1024)
(define-fun let105 () Int (* let3 let104))
(define-fun let106 () Int 512)
(define-fun let107 () Int fresh_pf9_cmp_bit9)
(define-fun let108 () Int (* let107 let106))
(define-fun let109 () Int fresh_pf8_cmp_bit8)
(define-fun let110 () Int (* let109 let18))
(define-fun let111 () Int fresh_pf7_cmp_bit7)
(define-fun let112 () Int (* let111 let23))
(define-fun let113 () Int fresh_pf6_cmp_bit6)
(define-fun let114 () Int (* let113 let28))
(define-fun let115 () Int fresh_pf5_cmp_bit5)
(define-fun let116 () Int (* let115 let33))
(define-fun let117 () Int fresh_pf4_cmp_bit4)
(define-fun let118 () Int (* let117 let38))
(define-fun let119 () Int fresh_pf3_cmp_bit3)
(define-fun let120 () Int (* let119 let43))
(define-fun let121 () Int fresh_pf2_cmp_bit2)
(define-fun let122 () Int (* let121 let48))
(define-fun let123 () Int fresh_pf1_cmp_bit1)
(define-fun let124 () Int (* let123 let53))
(define-fun let125 () Int fresh_pf0_cmp_bit0)
(define-fun let126 () Int (+ let125 let124 let122 let120 let118 let116 let114 let112 let110 let108 let105))
(define-fun let127 () Bool (= (mod (- let126 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let107 let107))
(define-fun let129 () Bool (= (mod (- let128 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let109 let109))
(define-fun let131 () Bool (= (mod (- let130 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let111 let111))
(define-fun let133 () Bool (= (mod (- let132 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let113 let113))
(define-fun let135 () Bool (= (mod (- let134 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let115 let115))
(define-fun let137 () Bool (= (mod (- let136 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let117 let117))
(define-fun let139 () Bool (= (mod (- let138 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let119 let119))
(define-fun let141 () Bool (= (mod (- let140 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let121 let121))
(define-fun let143 () Bool (= (mod (- let142 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let123 let123))
(define-fun let145 () Bool (= (mod (- let144 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let125 let125))
(define-fun let147 () Bool (= (mod (- let146 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Bool (and let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let8 let127))
(define-fun let149 () Bool (=> let148 let9))
(define-fun let150 () Bool (not let149))
(define-fun let125!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let146!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let144!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let142!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let140!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let138!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let136!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let134!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let132!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let130!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let128!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let53!p () (Poly Int) (PConst 2))
(define-fun let124!p () (Poly Int) (PMul let123!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 4))
(define-fun let122!p () (Poly Int) (PMul let121!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 8))
(define-fun let120!p () (Poly Int) (PMul let119!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 16))
(define-fun let118!p () (Poly Int) (PMul let117!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 32))
(define-fun let116!p () (Poly Int) (PMul let115!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 64))
(define-fun let114!p () (Poly Int) (PMul let113!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 128))
(define-fun let112!p () (Poly Int) (PMul let111!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 256))
(define-fun let110!p () (Poly Int) (PMul let109!p let18!p))
(define-fun let106!p () (Poly Int) (PConst 512))
(define-fun let108!p () (Poly Int) (PMul let107!p let106!p))
(define-fun let104!p () (Poly Int) (PConst 1024))
(define-fun let105!p () (Poly Int) (PMul let3!p let104!p))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let125!p let124!p) let122!p) let120!p) let118!p) let116!p) let114!p) let112!p) let110!p) let108!p) let105!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let98!p () (Poly Int) (PMul let97!p let53!p))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let94!p () (Poly Int) (PMul let93!p let48!p))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let90!p () (Poly Int) (PMul let89!p let43!p))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let86!p () (Poly Int) (PMul let85!p let38!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let33!p))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let78!p () (Poly Int) (PMul let77!p let28!p))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let74!p () (Poly Int) (PMul let73!p let23!p))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let70!p () (Poly Int) (PMul let69!p let18!p))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184001))
(define-fun let66!p () (Poly Int) (PMul let65!p let11!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let101!p let98!p) let94!p) let90!p) let86!p) let82!p) let78!p) let74!p) let70!p) let66!p))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let60!p let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let62!p () (Poly Int) (PNeg let61!p))
(define-fun let10!p () (Poly Int) (PConst 1023))
(define-fun let103!p () (Poly Int) (PAdd (PAdd let102!p let62!p) let10!p))
; native part
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 0
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 2
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 4
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 6
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 8
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 10
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 12
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 14
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 16
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 18
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 20
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert let147) ; native 22
(assert let145) ; native 23
(assert let143) ; native 24
(assert let141) ; native 25
(assert let139) ; native 26
(assert let137) ; native 27
(assert let135) ; native 28
(assert let133) ; native 29
(assert let131) ; native 30
(assert let129) ; native 31
(assert let8) ; native 32
(assert let127) ; native 33
(assert (not let9)) ; native 34
; selector definitions
(assert (= sel_1 (ite let100 1 0))) ; def sel_1
(assert (= sel_2 (ite let96 1 0))) ; def sel_2
(assert (= sel_3 (ite let92 1 0))) ; def sel_3
(assert (= sel_4 (ite let88 1 0))) ; def sel_4
(assert (= sel_5 (ite let84 1 0))) ; def sel_5
(assert (= sel_6 (ite let80 1 0))) ; def sel_6
(assert (= sel_7 (ite let76 1 0))) ; def sel_7
(assert (= sel_8 (ite let72 1 0))) ; def sel_8
(assert (= sel_9 (ite let68 1 0))) ; def sel_9
(assert (= sel_10 (ite let64 1 0))) ; def sel_10
(assert (= sel_11 (ite let59 1 0))) ; def sel_11
(assert (= sel_12 (ite let55 1 0))) ; def sel_12
(assert (= sel_13 (ite let50 1 0))) ; def sel_13
(assert (= sel_14 (ite let45 1 0))) ; def sel_14
(assert (= sel_15 (ite let40 1 0))) ; def sel_15
(assert (= sel_16 (ite let35 1 0))) ; def sel_16
(assert (= sel_17 (ite let30 1 0))) ; def sel_17
(assert (= sel_18 (ite let25 1 0))) ; def sel_18
(assert (= sel_19 (ite let20 1 0))) ; def sel_19
(assert (= sel_20 (ite let15 1 0))) ; def sel_20
; algebraic part
(assert (eqmodP1 let146!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let144!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let142!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let140!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let138!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let136!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let134!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let132!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let130!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let128!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let126!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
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
(check-sat)
(exit)
