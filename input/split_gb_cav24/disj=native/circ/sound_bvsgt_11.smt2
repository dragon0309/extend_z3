; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_11.smt2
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
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf11_cmp_bit11)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 2047)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581183489)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 512)
(define-fun let19 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 256)
(define-fun let24 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 128)
(define-fun let29 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 64)
(define-fun let34 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 32)
(define-fun let39 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 16)
(define-fun let44 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 8)
(define-fun let49 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 4)
(define-fun let54 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 2)
(define-fun let59 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let64 () Bool (= let63 let13))
(define-fun let65 () Int (ite let64 let4 let12))
(define-fun let66 () Int (+ let65 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let67 () Int (- let66))
(define-fun let68 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let69 () Bool (= let68 let13))
(define-fun let70 () Int (ite let69 let4 let12))
(define-fun let71 () Int (* let70 let11))
(define-fun let72 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let73 () Bool (= let72 let13))
(define-fun let74 () Int (ite let73 let4 let12))
(define-fun let75 () Int (* let74 let18))
(define-fun let76 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let77 () Bool (= let76 let13))
(define-fun let78 () Int (ite let77 let4 let12))
(define-fun let79 () Int (* let78 let23))
(define-fun let80 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let81 () Bool (= let80 let13))
(define-fun let82 () Int (ite let81 let4 let12))
(define-fun let83 () Int (* let82 let28))
(define-fun let84 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let33))
(define-fun let88 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let89 () Bool (= let88 let13))
(define-fun let90 () Int (ite let89 let4 let12))
(define-fun let91 () Int (* let90 let38))
(define-fun let92 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let93 () Bool (= let92 let13))
(define-fun let94 () Int (ite let93 let4 let12))
(define-fun let95 () Int (* let94 let43))
(define-fun let96 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let97 () Bool (= let96 let13))
(define-fun let98 () Int (ite let97 let4 let12))
(define-fun let99 () Int (* let98 let48))
(define-fun let100 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let101 () Bool (= let100 let13))
(define-fun let102 () Int (ite let101 let4 let12))
(define-fun let103 () Int (* let102 let53))
(define-fun let104 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let4 let12))
(define-fun let107 () Int (* let106 let58))
(define-fun let108 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let109 () Bool (= let108 let13))
(define-fun let110 () Int (ite let109 let4 let12))
(define-fun let111 () Int (+ let110 let107 let103 let99 let95 let91 let87 let83 let79 let75 let71))
(define-fun let112 () Int (+ let111 let67 let10))
(define-fun let113 () Int 2048)
(define-fun let114 () Int (* let3 let113))
(define-fun let115 () Int 1024)
(define-fun let116 () Int fresh_pf10_cmp_bit10)
(define-fun let117 () Int (* let116 let115))
(define-fun let118 () Int fresh_pf9_cmp_bit9)
(define-fun let119 () Int (* let118 let18))
(define-fun let120 () Int fresh_pf8_cmp_bit8)
(define-fun let121 () Int (* let120 let23))
(define-fun let122 () Int fresh_pf7_cmp_bit7)
(define-fun let123 () Int (* let122 let28))
(define-fun let124 () Int fresh_pf6_cmp_bit6)
(define-fun let125 () Int (* let124 let33))
(define-fun let126 () Int fresh_pf5_cmp_bit5)
(define-fun let127 () Int (* let126 let38))
(define-fun let128 () Int fresh_pf4_cmp_bit4)
(define-fun let129 () Int (* let128 let43))
(define-fun let130 () Int fresh_pf3_cmp_bit3)
(define-fun let131 () Int (* let130 let48))
(define-fun let132 () Int fresh_pf2_cmp_bit2)
(define-fun let133 () Int (* let132 let53))
(define-fun let134 () Int fresh_pf1_cmp_bit1)
(define-fun let135 () Int (* let134 let58))
(define-fun let136 () Int fresh_pf0_cmp_bit0)
(define-fun let137 () Int (+ let136 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let114))
(define-fun let138 () Bool (= (mod (- let137 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let116 let116))
(define-fun let140 () Bool (= (mod (- let139 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let118 let118))
(define-fun let142 () Bool (= (mod (- let141 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let120 let120))
(define-fun let144 () Bool (= (mod (- let143 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let122 let122))
(define-fun let146 () Bool (= (mod (- let145 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let124 let124))
(define-fun let148 () Bool (= (mod (- let147 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let126 let126))
(define-fun let150 () Bool (= (mod (- let149 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let128 let128))
(define-fun let152 () Bool (= (mod (- let151 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let130 let130))
(define-fun let154 () Bool (= (mod (- let153 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let132 let132))
(define-fun let156 () Bool (= (mod (- let155 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let134 let134))
(define-fun let158 () Bool (= (mod (- let157 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let136 let136))
(define-fun let160 () Bool (= (mod (- let159 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Bool (and let160 let158 let156 let154 let152 let150 let148 let146 let144 let142 let140 let8 let138))
(define-fun let162 () Bool (=> let161 let9))
(define-fun let163 () Bool (not let162))
(define-fun let136!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let159!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let157!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let155!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let153!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let151!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let149!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let147!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let145!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let143!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let141!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let139!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let58!p () (Poly Int) (PConst 2))
(define-fun let135!p () (Poly Int) (PMul let134!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 4))
(define-fun let133!p () (Poly Int) (PMul let132!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 8))
(define-fun let131!p () (Poly Int) (PMul let130!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 16))
(define-fun let129!p () (Poly Int) (PMul let128!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 32))
(define-fun let127!p () (Poly Int) (PMul let126!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 64))
(define-fun let125!p () (Poly Int) (PMul let124!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 128))
(define-fun let123!p () (Poly Int) (PMul let122!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 256))
(define-fun let121!p () (Poly Int) (PMul let120!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 512))
(define-fun let119!p () (Poly Int) (PMul let118!p let18!p))
(define-fun let115!p () (Poly Int) (PConst 1024))
(define-fun let117!p () (Poly Int) (PMul let116!p let115!p))
(define-fun let113!p () (Poly Int) (PConst 2048))
(define-fun let114!p () (Poly Int) (PMul let3!p let113!p))
(define-fun let137!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let136!p let135!p) let133!p) let131!p) let129!p) let127!p) let125!p) let123!p) let121!p) let119!p) let117!p) let114!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let58!p))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let103!p () (Poly Int) (PMul let102!p let53!p))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let99!p () (Poly Int) (PMul let98!p let48!p))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let95!p () (Poly Int) (PMul let94!p let43!p))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let91!p () (Poly Int) (PMul let90!p let38!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let33!p))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let83!p () (Poly Int) (PMul let82!p let28!p))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let79!p () (Poly Int) (PMul let78!p let23!p))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let75!p () (Poly Int) (PMul let74!p let18!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581183489))
(define-fun let71!p () (Poly Int) (PMul let70!p let11!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let110!p let107!p) let103!p) let99!p) let95!p) let91!p) let87!p) let83!p) let79!p) let75!p) let71!p))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let66!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let65!p let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let67!p () (Poly Int) (PNeg let66!p))
(define-fun let10!p () (Poly Int) (PConst 2047))
(define-fun let112!p () (Poly Int) (PAdd (PAdd let111!p let67!p) let10!p))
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
(assert let160) ; native 24
(assert let158) ; native 25
(assert let156) ; native 26
(assert let154) ; native 27
(assert let152) ; native 28
(assert let150) ; native 29
(assert let148) ; native 30
(assert let146) ; native 31
(assert let144) ; native 32
(assert let142) ; native 33
(assert let140) ; native 34
(assert let8) ; native 35
(assert let138) ; native 36
(assert (not let9)) ; native 37
; selector definitions
(assert (= sel_1 (ite let109 1 0))) ; def sel_1
(assert (= sel_2 (ite let105 1 0))) ; def sel_2
(assert (= sel_3 (ite let101 1 0))) ; def sel_3
(assert (= sel_4 (ite let97 1 0))) ; def sel_4
(assert (= sel_5 (ite let93 1 0))) ; def sel_5
(assert (= sel_6 (ite let89 1 0))) ; def sel_6
(assert (= sel_7 (ite let85 1 0))) ; def sel_7
(assert (= sel_8 (ite let81 1 0))) ; def sel_8
(assert (= sel_9 (ite let77 1 0))) ; def sel_9
(assert (= sel_10 (ite let73 1 0))) ; def sel_10
(assert (= sel_11 (ite let69 1 0))) ; def sel_11
(assert (= sel_12 (ite let64 1 0))) ; def sel_12
(assert (= sel_13 (ite let60 1 0))) ; def sel_13
(assert (= sel_14 (ite let55 1 0))) ; def sel_14
(assert (= sel_15 (ite let50 1 0))) ; def sel_15
(assert (= sel_16 (ite let45 1 0))) ; def sel_16
(assert (= sel_17 (ite let40 1 0))) ; def sel_17
(assert (= sel_18 (ite let35 1 0))) ; def sel_18
(assert (= sel_19 (ite let30 1 0))) ; def sel_19
(assert (= sel_20 (ite let25 1 0))) ; def sel_20
(assert (= sel_21 (ite let20 1 0))) ; def sel_21
(assert (= sel_22 (ite let15 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let159!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let157!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let155!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let153!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let151!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let149!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let147!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let145!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let143!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let141!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let139!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let137!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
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
