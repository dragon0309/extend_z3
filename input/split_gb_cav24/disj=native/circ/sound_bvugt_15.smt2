; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvugt_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 30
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
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
(declare-fun fresh_pf15_cmp_bit15 () Int)
(declare-fun fresh_pf14_cmp_bit14 () Int)
(declare-fun fresh_pf13_cmp_bit13 () Int)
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
(declare-fun sel_25 () Int)
(declare-fun sel_26 () Int)
(declare-fun sel_27 () Int)
(declare-fun sel_28 () Int)
(declare-fun sel_29 () Int)
(declare-fun sel_30 () Int)
(define-fun let0 () (_ BitVec 15) b)
(define-fun let1 () (_ BitVec 15) a)
(define-fun let2 () Bool (bvugt let1 let0))
(define-fun let3 () Int fresh_pf15_cmp_bit15)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 32767)
(define-fun let11 () Int 0)
(define-fun let12 () Int 16384)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 8192)
(define-fun let18 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 4096)
(define-fun let22 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 2048)
(define-fun let26 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 1024)
(define-fun let30 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 512)
(define-fun let34 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 256)
(define-fun let38 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 128)
(define-fun let42 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 64)
(define-fun let46 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 32)
(define-fun let50 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 16)
(define-fun let54 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 8)
(define-fun let58 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 4)
(define-fun let62 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 2)
(define-fun let66 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let11))
(define-fun let72 () Int (+ let71 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let73 () Int (- let72))
(define-fun let74 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let12 let11))
(define-fun let77 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let78 () Bool (= let77 let13))
(define-fun let79 () Int (ite let78 let17 let11))
(define-fun let80 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let81 () Bool (= let80 let13))
(define-fun let82 () Int (ite let81 let21 let11))
(define-fun let83 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let84 () Bool (= let83 let13))
(define-fun let85 () Int (ite let84 let25 let11))
(define-fun let86 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let29 let11))
(define-fun let89 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let33 let11))
(define-fun let92 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let93 () Bool (= let92 let13))
(define-fun let94 () Int (ite let93 let37 let11))
(define-fun let95 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let96 () Bool (= let95 let13))
(define-fun let97 () Int (ite let96 let41 let11))
(define-fun let98 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let99 () Bool (= let98 let13))
(define-fun let100 () Int (ite let99 let45 let11))
(define-fun let101 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let102 () Bool (= let101 let13))
(define-fun let103 () Int (ite let102 let49 let11))
(define-fun let104 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let105 () Bool (= let104 let13))
(define-fun let106 () Int (ite let105 let53 let11))
(define-fun let107 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let108 () Bool (= let107 let13))
(define-fun let109 () Int (ite let108 let57 let11))
(define-fun let110 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let111 () Bool (= let110 let13))
(define-fun let112 () Int (ite let111 let61 let11))
(define-fun let113 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let114 () Bool (= let113 let13))
(define-fun let115 () Int (ite let114 let65 let11))
(define-fun let116 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let117 () Bool (= let116 let13))
(define-fun let118 () Int (ite let117 let4 let11))
(define-fun let119 () Int (+ let118 let115 let112 let109 let106 let103 let100 let97 let94 let91 let88 let85 let82 let79 let76))
(define-fun let120 () Int (+ let119 let73 let10))
(define-fun let121 () Int 32768)
(define-fun let122 () Int (* let3 let121))
(define-fun let123 () Int fresh_pf14_cmp_bit14)
(define-fun let124 () Int (* let123 let12))
(define-fun let125 () Int fresh_pf13_cmp_bit13)
(define-fun let126 () Int (* let125 let17))
(define-fun let127 () Int fresh_pf12_cmp_bit12)
(define-fun let128 () Int (* let127 let21))
(define-fun let129 () Int fresh_pf11_cmp_bit11)
(define-fun let130 () Int (* let129 let25))
(define-fun let131 () Int fresh_pf10_cmp_bit10)
(define-fun let132 () Int (* let131 let29))
(define-fun let133 () Int fresh_pf9_cmp_bit9)
(define-fun let134 () Int (* let133 let33))
(define-fun let135 () Int fresh_pf8_cmp_bit8)
(define-fun let136 () Int (* let135 let37))
(define-fun let137 () Int fresh_pf7_cmp_bit7)
(define-fun let138 () Int (* let137 let41))
(define-fun let139 () Int fresh_pf6_cmp_bit6)
(define-fun let140 () Int (* let139 let45))
(define-fun let141 () Int fresh_pf5_cmp_bit5)
(define-fun let142 () Int (* let141 let49))
(define-fun let143 () Int fresh_pf4_cmp_bit4)
(define-fun let144 () Int (* let143 let53))
(define-fun let145 () Int fresh_pf3_cmp_bit3)
(define-fun let146 () Int (* let145 let57))
(define-fun let147 () Int fresh_pf2_cmp_bit2)
(define-fun let148 () Int (* let147 let61))
(define-fun let149 () Int fresh_pf1_cmp_bit1)
(define-fun let150 () Int (* let149 let65))
(define-fun let151 () Int fresh_pf0_cmp_bit0)
(define-fun let152 () Int (+ let151 let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122))
(define-fun let153 () Bool (= (mod (- let152 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let123 let123))
(define-fun let155 () Bool (= (mod (- let154 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let125 let125))
(define-fun let157 () Bool (= (mod (- let156 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let127 let127))
(define-fun let159 () Bool (= (mod (- let158 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let129 let129))
(define-fun let161 () Bool (= (mod (- let160 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let131 let131))
(define-fun let163 () Bool (= (mod (- let162 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let133 let133))
(define-fun let165 () Bool (= (mod (- let164 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let135 let135))
(define-fun let167 () Bool (= (mod (- let166 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let137 let137))
(define-fun let169 () Bool (= (mod (- let168 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let139 let139))
(define-fun let171 () Bool (= (mod (- let170 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let141 let141))
(define-fun let173 () Bool (= (mod (- let172 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let143 let143))
(define-fun let175 () Bool (= (mod (- let174 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let145 let145))
(define-fun let177 () Bool (= (mod (- let176 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let147 let147))
(define-fun let179 () Bool (= (mod (- let178 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let149 let149))
(define-fun let181 () Bool (= (mod (- let180 let149) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let151 let151))
(define-fun let183 () Bool (= (mod (- let182 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Bool (and let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let8 let153))
(define-fun let185 () Bool (=> let184 let9))
(define-fun let186 () Bool (not let185))
(define-fun let151!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let182!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let149!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let180!p () (Poly Int) (PMul let149!p let149!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let178!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let176!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let174!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let172!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let170!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let137!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let168!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let166!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let164!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let162!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let160!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let158!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let156!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let154!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let65!p () (Poly Int) (PConst 2))
(define-fun let150!p () (Poly Int) (PMul let149!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 4))
(define-fun let148!p () (Poly Int) (PMul let147!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 8))
(define-fun let146!p () (Poly Int) (PMul let145!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 16))
(define-fun let144!p () (Poly Int) (PMul let143!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 32))
(define-fun let142!p () (Poly Int) (PMul let141!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 64))
(define-fun let140!p () (Poly Int) (PMul let139!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 128))
(define-fun let138!p () (Poly Int) (PMul let137!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 256))
(define-fun let136!p () (Poly Int) (PMul let135!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 512))
(define-fun let134!p () (Poly Int) (PMul let133!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 1024))
(define-fun let132!p () (Poly Int) (PMul let131!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 2048))
(define-fun let130!p () (Poly Int) (PMul let129!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 4096))
(define-fun let128!p () (Poly Int) (PMul let127!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 8192))
(define-fun let126!p () (Poly Int) (PMul let125!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 16384))
(define-fun let124!p () (Poly Int) (PMul let123!p let12!p))
(define-fun let121!p () (Poly Int) (PConst 32768))
(define-fun let122!p () (Poly Int) (PMul let3!p let121!p))
(define-fun let152!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let151!p let150!p) let148!p) let146!p) let144!p) let142!p) let140!p) let138!p) let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let124!p) let122!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_2) let65!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_3) let61!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_4) let57!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_5) let53!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_6) let49!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_7) let45!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_8) let41!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_9) let37!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_10) let33!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_11) let29!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_12) let25!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_13) let21!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_14) let17!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_15) let12!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let119!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let118!p let115!p) let112!p) let109!p) let106!p) let103!p) let100!p) let97!p) let94!p) let91!p) let88!p) let85!p) let82!p) let79!p) let76!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_17) let65!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_18) let61!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_19) let57!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_20) let53!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_21) let49!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_22) let45!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_23) let41!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_24) let37!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_25) let33!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_26) let29!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_27) let25!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_28) let21!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_29) let17!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_30) let12!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let71!p let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let73!p () (Poly Int) (PNeg let72!p))
(define-fun let10!p () (Poly Int) (PConst 32767))
(define-fun let120!p () (Poly Int) (PAdd (PAdd let119!p let73!p) let10!p))
; native part
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 0
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 2
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 4
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 6
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 8
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 10
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 12
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 14
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 16
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 18
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 20
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 22
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 24
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 26
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 28
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 30
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let183) ; native 32
(assert let181) ; native 33
(assert let179) ; native 34
(assert let177) ; native 35
(assert let175) ; native 36
(assert let173) ; native 37
(assert let171) ; native 38
(assert let169) ; native 39
(assert let167) ; native 40
(assert let165) ; native 41
(assert let163) ; native 42
(assert let161) ; native 43
(assert let159) ; native 44
(assert let157) ; native 45
(assert let155) ; native 46
(assert let8) ; native 47
(assert let153) ; native 48
(assert (not let9)) ; native 49
; selector definitions
(assert (= sel_1 (ite let117 1 0))) ; def sel_1
(assert (= sel_2 (ite let114 1 0))) ; def sel_2
(assert (= sel_3 (ite let111 1 0))) ; def sel_3
(assert (= sel_4 (ite let108 1 0))) ; def sel_4
(assert (= sel_5 (ite let105 1 0))) ; def sel_5
(assert (= sel_6 (ite let102 1 0))) ; def sel_6
(assert (= sel_7 (ite let99 1 0))) ; def sel_7
(assert (= sel_8 (ite let96 1 0))) ; def sel_8
(assert (= sel_9 (ite let93 1 0))) ; def sel_9
(assert (= sel_10 (ite let90 1 0))) ; def sel_10
(assert (= sel_11 (ite let87 1 0))) ; def sel_11
(assert (= sel_12 (ite let84 1 0))) ; def sel_12
(assert (= sel_13 (ite let81 1 0))) ; def sel_13
(assert (= sel_14 (ite let78 1 0))) ; def sel_14
(assert (= sel_15 (ite let75 1 0))) ; def sel_15
(assert (= sel_16 (ite let70 1 0))) ; def sel_16
(assert (= sel_17 (ite let67 1 0))) ; def sel_17
(assert (= sel_18 (ite let63 1 0))) ; def sel_18
(assert (= sel_19 (ite let59 1 0))) ; def sel_19
(assert (= sel_20 (ite let55 1 0))) ; def sel_20
(assert (= sel_21 (ite let51 1 0))) ; def sel_21
(assert (= sel_22 (ite let47 1 0))) ; def sel_22
(assert (= sel_23 (ite let43 1 0))) ; def sel_23
(assert (= sel_24 (ite let39 1 0))) ; def sel_24
(assert (= sel_25 (ite let35 1 0))) ; def sel_25
(assert (= sel_26 (ite let31 1 0))) ; def sel_26
(assert (= sel_27 (ite let27 1 0))) ; def sel_27
(assert (= sel_28 (ite let23 1 0))) ; def sel_28
(assert (= sel_29 (ite let19 1 0))) ; def sel_29
(assert (= sel_30 (ite let15 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let182!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let180!p let149!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let178!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let176!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let174!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let172!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let170!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let168!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let166!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let164!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let162!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let160!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let158!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let156!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let154!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let152!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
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
(assert (eqP (PMul (PConst sel_25) (PSub (PConst sel_25) (PConst 1))) (PConst 0))) ; selfact sel_25
(assert (eqP (PMul (PConst sel_26) (PSub (PConst sel_26) (PConst 1))) (PConst 0))) ; selfact sel_26
(assert (eqP (PMul (PConst sel_27) (PSub (PConst sel_27) (PConst 1))) (PConst 0))) ; selfact sel_27
(assert (eqP (PMul (PConst sel_28) (PSub (PConst sel_28) (PConst 1))) (PConst 0))) ; selfact sel_28
(assert (eqP (PMul (PConst sel_29) (PSub (PConst sel_29) (PConst 1))) (PConst 0))) ; selfact sel_29
(assert (eqP (PMul (PConst sel_30) (PSub (PConst sel_30) (PConst 1))) (PConst 0))) ; selfact sel_30
(check-sat)
(exit)
