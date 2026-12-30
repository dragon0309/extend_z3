; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsgt_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/0/1/0 other 26/0/26/0; selectors 24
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
(declare-fun b () (_ BitVec 12))
(declare-fun a () (_ BitVec 12))
(declare-fun fresh_pf12_cmp_bit12 () Int)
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
(declare-fun sel_23 () Int)
(declare-fun sel_24 () Int)
(define-fun let0 () (_ BitVec 12) b)
(define-fun let1 () (_ BitVec 12) a)
(define-fun let2 () Bool (bvsgt let1 let0))
(define-fun let3 () Int fresh_pf12_cmp_bit12)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 4095)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581182465)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 1024)
(define-fun let19 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 512)
(define-fun let24 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 256)
(define-fun let29 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 128)
(define-fun let34 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 64)
(define-fun let39 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 32)
(define-fun let44 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 16)
(define-fun let49 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 8)
(define-fun let54 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 4)
(define-fun let59 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 2)
(define-fun let64 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let69 () Bool (= let68 let13))
(define-fun let70 () Int (ite let69 let4 let12))
(define-fun let71 () Int (+ let70 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let72 () Int (- let71))
(define-fun let73 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let74 () Bool (= let73 let13))
(define-fun let75 () Int (ite let74 let4 let12))
(define-fun let76 () Int (* let75 let11))
(define-fun let77 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let78 () Bool (= let77 let13))
(define-fun let79 () Int (ite let78 let4 let12))
(define-fun let80 () Int (* let79 let18))
(define-fun let81 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let82 () Bool (= let81 let13))
(define-fun let83 () Int (ite let82 let4 let12))
(define-fun let84 () Int (* let83 let23))
(define-fun let85 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let86 () Bool (= let85 let13))
(define-fun let87 () Int (ite let86 let4 let12))
(define-fun let88 () Int (* let87 let28))
(define-fun let89 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let33))
(define-fun let93 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let94 () Bool (= let93 let13))
(define-fun let95 () Int (ite let94 let4 let12))
(define-fun let96 () Int (* let95 let38))
(define-fun let97 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let98 () Bool (= let97 let13))
(define-fun let99 () Int (ite let98 let4 let12))
(define-fun let100 () Int (* let99 let43))
(define-fun let101 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let102 () Bool (= let101 let13))
(define-fun let103 () Int (ite let102 let4 let12))
(define-fun let104 () Int (* let103 let48))
(define-fun let105 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let106 () Bool (= let105 let13))
(define-fun let107 () Int (ite let106 let4 let12))
(define-fun let108 () Int (* let107 let53))
(define-fun let109 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let4 let12))
(define-fun let112 () Int (* let111 let58))
(define-fun let113 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let114 () Bool (= let113 let13))
(define-fun let115 () Int (ite let114 let4 let12))
(define-fun let116 () Int (* let115 let63))
(define-fun let117 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let118 () Bool (= let117 let13))
(define-fun let119 () Int (ite let118 let4 let12))
(define-fun let120 () Int (+ let119 let116 let112 let108 let104 let100 let96 let92 let88 let84 let80 let76))
(define-fun let121 () Int (+ let120 let72 let10))
(define-fun let122 () Int 4096)
(define-fun let123 () Int (* let3 let122))
(define-fun let124 () Int 2048)
(define-fun let125 () Int fresh_pf11_cmp_bit11)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Int fresh_pf10_cmp_bit10)
(define-fun let128 () Int (* let127 let18))
(define-fun let129 () Int fresh_pf9_cmp_bit9)
(define-fun let130 () Int (* let129 let23))
(define-fun let131 () Int fresh_pf8_cmp_bit8)
(define-fun let132 () Int (* let131 let28))
(define-fun let133 () Int fresh_pf7_cmp_bit7)
(define-fun let134 () Int (* let133 let33))
(define-fun let135 () Int fresh_pf6_cmp_bit6)
(define-fun let136 () Int (* let135 let38))
(define-fun let137 () Int fresh_pf5_cmp_bit5)
(define-fun let138 () Int (* let137 let43))
(define-fun let139 () Int fresh_pf4_cmp_bit4)
(define-fun let140 () Int (* let139 let48))
(define-fun let141 () Int fresh_pf3_cmp_bit3)
(define-fun let142 () Int (* let141 let53))
(define-fun let143 () Int fresh_pf2_cmp_bit2)
(define-fun let144 () Int (* let143 let58))
(define-fun let145 () Int fresh_pf1_cmp_bit1)
(define-fun let146 () Int (* let145 let63))
(define-fun let147 () Int fresh_pf0_cmp_bit0)
(define-fun let148 () Int (+ let147 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let123))
(define-fun let149 () Bool (= (mod (- let148 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let125 let125))
(define-fun let151 () Bool (= (mod (- let150 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let127 let127))
(define-fun let153 () Bool (= (mod (- let152 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let129 let129))
(define-fun let155 () Bool (= (mod (- let154 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let131 let131))
(define-fun let157 () Bool (= (mod (- let156 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let133 let133))
(define-fun let159 () Bool (= (mod (- let158 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let135 let135))
(define-fun let161 () Bool (= (mod (- let160 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let137 let137))
(define-fun let163 () Bool (= (mod (- let162 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let139 let139))
(define-fun let165 () Bool (= (mod (- let164 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let141 let141))
(define-fun let167 () Bool (= (mod (- let166 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let143 let143))
(define-fun let169 () Bool (= (mod (- let168 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let145 let145))
(define-fun let171 () Bool (= (mod (- let170 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let147 let147))
(define-fun let173 () Bool (= (mod (- let172 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Bool (and let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let8 let149))
(define-fun let175 () Bool (=> let174 let9))
(define-fun let176 () Bool (not let175))
(define-fun let147!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let172!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let170!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let168!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let166!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let164!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let137!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let162!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let160!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let158!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let156!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let154!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let152!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let150!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let63!p () (Poly Int) (PConst 2))
(define-fun let146!p () (Poly Int) (PMul let145!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 4))
(define-fun let144!p () (Poly Int) (PMul let143!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 8))
(define-fun let142!p () (Poly Int) (PMul let141!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 16))
(define-fun let140!p () (Poly Int) (PMul let139!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 32))
(define-fun let138!p () (Poly Int) (PMul let137!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 64))
(define-fun let136!p () (Poly Int) (PMul let135!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 128))
(define-fun let134!p () (Poly Int) (PMul let133!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 256))
(define-fun let132!p () (Poly Int) (PMul let131!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 512))
(define-fun let130!p () (Poly Int) (PMul let129!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 1024))
(define-fun let128!p () (Poly Int) (PMul let127!p let18!p))
(define-fun let124!p () (Poly Int) (PConst 2048))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let122!p () (Poly Int) (PConst 4096))
(define-fun let123!p () (Poly Int) (PMul let3!p let122!p))
(define-fun let148!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let147!p let146!p) let144!p) let142!p) let140!p) let138!p) let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let123!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let116!p () (Poly Int) (PMul let115!p let63!p))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let112!p () (Poly Int) (PMul let111!p let58!p))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let108!p () (Poly Int) (PMul let107!p let53!p))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let104!p () (Poly Int) (PMul let103!p let48!p))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let100!p () (Poly Int) (PMul let99!p let43!p))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let96!p () (Poly Int) (PMul let95!p let38!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let33!p))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let88!p () (Poly Int) (PMul let87!p let28!p))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let84!p () (Poly Int) (PMul let83!p let23!p))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let80!p () (Poly Int) (PMul let79!p let18!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581182465))
(define-fun let76!p () (Poly Int) (PMul let75!p let11!p))
(define-fun let120!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let119!p let116!p) let112!p) let108!p) let104!p) let100!p) let96!p) let92!p) let88!p) let84!p) let80!p) let76!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let71!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let70!p let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let10!p () (Poly Int) (PConst 4095))
(define-fun let121!p () (Poly Int) (PAdd (PAdd let120!p let72!p) let10!p))
; native part
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 0
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 2
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 4
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 6
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 8
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 10
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 12
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 14
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 16
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 18
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 20
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 22
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 24
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert let173) ; native 26
(assert let171) ; native 27
(assert let169) ; native 28
(assert let167) ; native 29
(assert let165) ; native 30
(assert let163) ; native 31
(assert let161) ; native 32
(assert let159) ; native 33
(assert let157) ; native 34
(assert let155) ; native 35
(assert let153) ; native 36
(assert let151) ; native 37
(assert let8) ; native 38
(assert let149) ; native 39
(assert (not let9)) ; native 40
; selector definitions
(assert (= sel_1 (ite let118 1 0))) ; def sel_1
(assert (= sel_2 (ite let114 1 0))) ; def sel_2
(assert (= sel_3 (ite let110 1 0))) ; def sel_3
(assert (= sel_4 (ite let106 1 0))) ; def sel_4
(assert (= sel_5 (ite let102 1 0))) ; def sel_5
(assert (= sel_6 (ite let98 1 0))) ; def sel_6
(assert (= sel_7 (ite let94 1 0))) ; def sel_7
(assert (= sel_8 (ite let90 1 0))) ; def sel_8
(assert (= sel_9 (ite let86 1 0))) ; def sel_9
(assert (= sel_10 (ite let82 1 0))) ; def sel_10
(assert (= sel_11 (ite let78 1 0))) ; def sel_11
(assert (= sel_12 (ite let74 1 0))) ; def sel_12
(assert (= sel_13 (ite let69 1 0))) ; def sel_13
(assert (= sel_14 (ite let65 1 0))) ; def sel_14
(assert (= sel_15 (ite let60 1 0))) ; def sel_15
(assert (= sel_16 (ite let55 1 0))) ; def sel_16
(assert (= sel_17 (ite let50 1 0))) ; def sel_17
(assert (= sel_18 (ite let45 1 0))) ; def sel_18
(assert (= sel_19 (ite let40 1 0))) ; def sel_19
(assert (= sel_20 (ite let35 1 0))) ; def sel_20
(assert (= sel_21 (ite let30 1 0))) ; def sel_21
(assert (= sel_22 (ite let25 1 0))) ; def sel_22
(assert (= sel_23 (ite let20 1 0))) ; def sel_23
(assert (= sel_24 (ite let15 1 0))) ; def sel_24
; algebraic part
(assert (eqmodP1 let172!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let170!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let168!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let166!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let164!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let162!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let160!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let158!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let156!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let154!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let152!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let150!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let148!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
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
(assert (eqP (PMul (PConst sel_23) (PSub (PConst sel_23) (PConst 1))) (PConst 0))) ; selfact sel_23
(assert (eqP (PMul (PConst sel_24) (PSub (PConst sel_24) (PConst 1))) (PConst 0))) ; selfact sel_24
(check-sat)
(exit)
