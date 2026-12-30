; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvslt_17.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 19/19/19/19 disj 0/0/0/0 neg 1/0/1/0 other 36/0/36/0; selectors 34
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
(declare-fun b () (_ BitVec 17))
(declare-fun a () (_ BitVec 17))
(declare-fun fresh_pf17_cmp_bit17 () Int)
(declare-fun fresh_pf16_cmp_bit16 () Int)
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
(declare-fun sel_31 () Int)
(declare-fun sel_32 () Int)
(declare-fun sel_33 () Int)
(declare-fun sel_34 () Int)
(define-fun let0 () (_ BitVec 17) b)
(define-fun let1 () (_ BitVec 17) a)
(define-fun let2 () Bool (bvslt let1 let0))
(define-fun let3 () Int fresh_pf17_cmp_bit17)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 131071)
(define-fun let11 () Int 52435875175126190479447740508185965837690552500527637822603658699938581118977)
(define-fun let12 () Int 0)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let4 let12))
(define-fun let17 () Int (* let16 let11))
(define-fun let18 () Int 32768)
(define-fun let19 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let20 () Bool (= let19 let13))
(define-fun let21 () Int (ite let20 let4 let12))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Int 16384)
(define-fun let24 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let25 () Bool (= let24 let13))
(define-fun let26 () Int (ite let25 let4 let12))
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int 8192)
(define-fun let29 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let30 () Bool (= let29 let13))
(define-fun let31 () Int (ite let30 let4 let12))
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int 4096)
(define-fun let34 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let4 let12))
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int 2048)
(define-fun let39 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let40 () Bool (= let39 let13))
(define-fun let41 () Int (ite let40 let4 let12))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int 1024)
(define-fun let44 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let45 () Bool (= let44 let13))
(define-fun let46 () Int (ite let45 let4 let12))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Int 512)
(define-fun let49 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let50 () Bool (= let49 let13))
(define-fun let51 () Int (ite let50 let4 let12))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int 256)
(define-fun let54 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let4 let12))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int 128)
(define-fun let59 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let60 () Bool (= let59 let13))
(define-fun let61 () Int (ite let60 let4 let12))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int 64)
(define-fun let64 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let65 () Bool (= let64 let13))
(define-fun let66 () Int (ite let65 let4 let12))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int 32)
(define-fun let69 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let70 () Bool (= let69 let13))
(define-fun let71 () Int (ite let70 let4 let12))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Int 16)
(define-fun let74 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let4 let12))
(define-fun let77 () Int (* let76 let73))
(define-fun let78 () Int 8)
(define-fun let79 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let80 () Bool (= let79 let13))
(define-fun let81 () Int (ite let80 let4 let12))
(define-fun let82 () Int (* let81 let78))
(define-fun let83 () Int 4)
(define-fun let84 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let85 () Bool (= let84 let13))
(define-fun let86 () Int (ite let85 let4 let12))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Int 2)
(define-fun let89 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let12))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let94 () Bool (= let93 let13))
(define-fun let95 () Int (ite let94 let4 let12))
(define-fun let96 () Int (+ let95 let92 let87 let82 let77 let72 let67 let62 let57 let52 let47 let42 let37 let32 let27 let22 let17))
(define-fun let97 () Int (- let96))
(define-fun let98 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let99 () Bool (= let98 let13))
(define-fun let100 () Int (ite let99 let4 let12))
(define-fun let101 () Int (* let100 let11))
(define-fun let102 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let103 () Bool (= let102 let13))
(define-fun let104 () Int (ite let103 let4 let12))
(define-fun let105 () Int (* let104 let18))
(define-fun let106 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let107 () Bool (= let106 let13))
(define-fun let108 () Int (ite let107 let4 let12))
(define-fun let109 () Int (* let108 let23))
(define-fun let110 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let111 () Bool (= let110 let13))
(define-fun let112 () Int (ite let111 let4 let12))
(define-fun let113 () Int (* let112 let28))
(define-fun let114 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let115 () Bool (= let114 let13))
(define-fun let116 () Int (ite let115 let4 let12))
(define-fun let117 () Int (* let116 let33))
(define-fun let118 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let119 () Bool (= let118 let13))
(define-fun let120 () Int (ite let119 let4 let12))
(define-fun let121 () Int (* let120 let38))
(define-fun let122 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let123 () Bool (= let122 let13))
(define-fun let124 () Int (ite let123 let4 let12))
(define-fun let125 () Int (* let124 let43))
(define-fun let126 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let127 () Bool (= let126 let13))
(define-fun let128 () Int (ite let127 let4 let12))
(define-fun let129 () Int (* let128 let48))
(define-fun let130 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let131 () Bool (= let130 let13))
(define-fun let132 () Int (ite let131 let4 let12))
(define-fun let133 () Int (* let132 let53))
(define-fun let134 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let135 () Bool (= let134 let13))
(define-fun let136 () Int (ite let135 let4 let12))
(define-fun let137 () Int (* let136 let58))
(define-fun let138 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let139 () Bool (= let138 let13))
(define-fun let140 () Int (ite let139 let4 let12))
(define-fun let141 () Int (* let140 let63))
(define-fun let142 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let143 () Bool (= let142 let13))
(define-fun let144 () Int (ite let143 let4 let12))
(define-fun let145 () Int (* let144 let68))
(define-fun let146 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let147 () Bool (= let146 let13))
(define-fun let148 () Int (ite let147 let4 let12))
(define-fun let149 () Int (* let148 let73))
(define-fun let150 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let151 () Bool (= let150 let13))
(define-fun let152 () Int (ite let151 let4 let12))
(define-fun let153 () Int (* let152 let78))
(define-fun let154 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let155 () Bool (= let154 let13))
(define-fun let156 () Int (ite let155 let4 let12))
(define-fun let157 () Int (* let156 let83))
(define-fun let158 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let159 () Bool (= let158 let13))
(define-fun let160 () Int (ite let159 let4 let12))
(define-fun let161 () Int (* let160 let88))
(define-fun let162 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let163 () Bool (= let162 let13))
(define-fun let164 () Int (ite let163 let4 let12))
(define-fun let165 () Int (+ let164 let161 let157 let153 let149 let145 let141 let137 let133 let129 let125 let121 let117 let113 let109 let105 let101))
(define-fun let166 () Int (+ let165 let97 let10))
(define-fun let167 () Int 131072)
(define-fun let168 () Int (* let3 let167))
(define-fun let169 () Int 65536)
(define-fun let170 () Int fresh_pf16_cmp_bit16)
(define-fun let171 () Int (* let170 let169))
(define-fun let172 () Int fresh_pf15_cmp_bit15)
(define-fun let173 () Int (* let172 let18))
(define-fun let174 () Int fresh_pf14_cmp_bit14)
(define-fun let175 () Int (* let174 let23))
(define-fun let176 () Int fresh_pf13_cmp_bit13)
(define-fun let177 () Int (* let176 let28))
(define-fun let178 () Int fresh_pf12_cmp_bit12)
(define-fun let179 () Int (* let178 let33))
(define-fun let180 () Int fresh_pf11_cmp_bit11)
(define-fun let181 () Int (* let180 let38))
(define-fun let182 () Int fresh_pf10_cmp_bit10)
(define-fun let183 () Int (* let182 let43))
(define-fun let184 () Int fresh_pf9_cmp_bit9)
(define-fun let185 () Int (* let184 let48))
(define-fun let186 () Int fresh_pf8_cmp_bit8)
(define-fun let187 () Int (* let186 let53))
(define-fun let188 () Int fresh_pf7_cmp_bit7)
(define-fun let189 () Int (* let188 let58))
(define-fun let190 () Int fresh_pf6_cmp_bit6)
(define-fun let191 () Int (* let190 let63))
(define-fun let192 () Int fresh_pf5_cmp_bit5)
(define-fun let193 () Int (* let192 let68))
(define-fun let194 () Int fresh_pf4_cmp_bit4)
(define-fun let195 () Int (* let194 let73))
(define-fun let196 () Int fresh_pf3_cmp_bit3)
(define-fun let197 () Int (* let196 let78))
(define-fun let198 () Int fresh_pf2_cmp_bit2)
(define-fun let199 () Int (* let198 let83))
(define-fun let200 () Int fresh_pf1_cmp_bit1)
(define-fun let201 () Int (* let200 let88))
(define-fun let202 () Int fresh_pf0_cmp_bit0)
(define-fun let203 () Int (+ let202 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let168))
(define-fun let204 () Bool (= (mod (- let203 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let170 let170))
(define-fun let206 () Bool (= (mod (- let205 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let172 let172))
(define-fun let208 () Bool (= (mod (- let207 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let174 let174))
(define-fun let210 () Bool (= (mod (- let209 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let176 let176))
(define-fun let212 () Bool (= (mod (- let211 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let178 let178))
(define-fun let214 () Bool (= (mod (- let213 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let180 let180))
(define-fun let216 () Bool (= (mod (- let215 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let182 let182))
(define-fun let218 () Bool (= (mod (- let217 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let184 let184))
(define-fun let220 () Bool (= (mod (- let219 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let186 let186))
(define-fun let222 () Bool (= (mod (- let221 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let188 let188))
(define-fun let224 () Bool (= (mod (- let223 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let190 let190))
(define-fun let226 () Bool (= (mod (- let225 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let192 let192))
(define-fun let228 () Bool (= (mod (- let227 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let194 let194))
(define-fun let230 () Bool (= (mod (- let229 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let196 let196))
(define-fun let232 () Bool (= (mod (- let231 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let198 let198))
(define-fun let234 () Bool (= (mod (- let233 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let200 let200))
(define-fun let236 () Bool (= (mod (- let235 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let202 let202))
(define-fun let238 () Bool (= (mod (- let237 let202) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (and let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let8 let204))
(define-fun let240 () Bool (=> let239 let9))
(define-fun let241 () Bool (not let240))
(define-fun let202!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let237!p () (Poly Int) (PMul let202!p let202!p))
(define-fun let200!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let235!p () (Poly Int) (PMul let200!p let200!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let233!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let231!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let229!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let227!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let225!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let223!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let221!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let219!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let217!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let215!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let213!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let211!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let209!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let207!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let205!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let88!p () (Poly Int) (PConst 2))
(define-fun let201!p () (Poly Int) (PMul let200!p let88!p))
(define-fun let83!p () (Poly Int) (PConst 4))
(define-fun let199!p () (Poly Int) (PMul let198!p let83!p))
(define-fun let78!p () (Poly Int) (PConst 8))
(define-fun let197!p () (Poly Int) (PMul let196!p let78!p))
(define-fun let73!p () (Poly Int) (PConst 16))
(define-fun let195!p () (Poly Int) (PMul let194!p let73!p))
(define-fun let68!p () (Poly Int) (PConst 32))
(define-fun let193!p () (Poly Int) (PMul let192!p let68!p))
(define-fun let63!p () (Poly Int) (PConst 64))
(define-fun let191!p () (Poly Int) (PMul let190!p let63!p))
(define-fun let58!p () (Poly Int) (PConst 128))
(define-fun let189!p () (Poly Int) (PMul let188!p let58!p))
(define-fun let53!p () (Poly Int) (PConst 256))
(define-fun let187!p () (Poly Int) (PMul let186!p let53!p))
(define-fun let48!p () (Poly Int) (PConst 512))
(define-fun let185!p () (Poly Int) (PMul let184!p let48!p))
(define-fun let43!p () (Poly Int) (PConst 1024))
(define-fun let183!p () (Poly Int) (PMul let182!p let43!p))
(define-fun let38!p () (Poly Int) (PConst 2048))
(define-fun let181!p () (Poly Int) (PMul let180!p let38!p))
(define-fun let33!p () (Poly Int) (PConst 4096))
(define-fun let179!p () (Poly Int) (PMul let178!p let33!p))
(define-fun let28!p () (Poly Int) (PConst 8192))
(define-fun let177!p () (Poly Int) (PMul let176!p let28!p))
(define-fun let23!p () (Poly Int) (PConst 16384))
(define-fun let175!p () (Poly Int) (PMul let174!p let23!p))
(define-fun let18!p () (Poly Int) (PConst 32768))
(define-fun let173!p () (Poly Int) (PMul let172!p let18!p))
(define-fun let169!p () (Poly Int) (PConst 65536))
(define-fun let171!p () (Poly Int) (PMul let170!p let169!p))
(define-fun let167!p () (Poly Int) (PConst 131072))
(define-fun let168!p () (Poly Int) (PMul let3!p let167!p))
(define-fun let203!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let202!p let201!p) let199!p) let197!p) let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p) let177!p) let175!p) let173!p) let171!p) let168!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let12!p () (Poly Int) (PConst 0))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let12!p)))
(define-fun let160!p () (Poly Int) (PAdd (PMul (PConst sel_2) let4!p) (PMul (PSub (PConst 1) (PConst sel_2)) let12!p)))
(define-fun let161!p () (Poly Int) (PMul let160!p let88!p))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_3) let4!p) (PMul (PSub (PConst 1) (PConst sel_3)) let12!p)))
(define-fun let157!p () (Poly Int) (PMul let156!p let83!p))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_4) let4!p) (PMul (PSub (PConst 1) (PConst sel_4)) let12!p)))
(define-fun let153!p () (Poly Int) (PMul let152!p let78!p))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_5) let4!p) (PMul (PSub (PConst 1) (PConst sel_5)) let12!p)))
(define-fun let149!p () (Poly Int) (PMul let148!p let73!p))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_6) let4!p) (PMul (PSub (PConst 1) (PConst sel_6)) let12!p)))
(define-fun let145!p () (Poly Int) (PMul let144!p let68!p))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_7) let4!p) (PMul (PSub (PConst 1) (PConst sel_7)) let12!p)))
(define-fun let141!p () (Poly Int) (PMul let140!p let63!p))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_8) let4!p) (PMul (PSub (PConst 1) (PConst sel_8)) let12!p)))
(define-fun let137!p () (Poly Int) (PMul let136!p let58!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_9) let4!p) (PMul (PSub (PConst 1) (PConst sel_9)) let12!p)))
(define-fun let133!p () (Poly Int) (PMul let132!p let53!p))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_10) let4!p) (PMul (PSub (PConst 1) (PConst sel_10)) let12!p)))
(define-fun let129!p () (Poly Int) (PMul let128!p let48!p))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_11) let4!p) (PMul (PSub (PConst 1) (PConst sel_11)) let12!p)))
(define-fun let125!p () (Poly Int) (PMul let124!p let43!p))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_12) let4!p) (PMul (PSub (PConst 1) (PConst sel_12)) let12!p)))
(define-fun let121!p () (Poly Int) (PMul let120!p let38!p))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_13) let4!p) (PMul (PSub (PConst 1) (PConst sel_13)) let12!p)))
(define-fun let117!p () (Poly Int) (PMul let116!p let33!p))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_14) let4!p) (PMul (PSub (PConst 1) (PConst sel_14)) let12!p)))
(define-fun let113!p () (Poly Int) (PMul let112!p let28!p))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_15) let4!p) (PMul (PSub (PConst 1) (PConst sel_15)) let12!p)))
(define-fun let109!p () (Poly Int) (PMul let108!p let23!p))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let12!p)))
(define-fun let105!p () (Poly Int) (PMul let104!p let18!p))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_17) let4!p) (PMul (PSub (PConst 1) (PConst sel_17)) let12!p)))
(define-fun let11!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581118977))
(define-fun let101!p () (Poly Int) (PMul let100!p let11!p))
(define-fun let165!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let164!p let161!p) let157!p) let153!p) let149!p) let145!p) let141!p) let137!p) let133!p) let129!p) let125!p) let121!p) let117!p) let113!p) let109!p) let105!p) let101!p))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_18) let4!p) (PMul (PSub (PConst 1) (PConst sel_18)) let12!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_19) let4!p) (PMul (PSub (PConst 1) (PConst sel_19)) let12!p)))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_20) let4!p) (PMul (PSub (PConst 1) (PConst sel_20)) let12!p)))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let12!p)))
(define-fun let82!p () (Poly Int) (PMul let81!p let78!p))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_22) let4!p) (PMul (PSub (PConst 1) (PConst sel_22)) let12!p)))
(define-fun let77!p () (Poly Int) (PMul let76!p let73!p))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_23) let4!p) (PMul (PSub (PConst 1) (PConst sel_23)) let12!p)))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let12!p)))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_25) let4!p) (PMul (PSub (PConst 1) (PConst sel_25)) let12!p)))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_26) let4!p) (PMul (PSub (PConst 1) (PConst sel_26)) let12!p)))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_27) let4!p) (PMul (PSub (PConst 1) (PConst sel_27)) let12!p)))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_28) let4!p) (PMul (PSub (PConst 1) (PConst sel_28)) let12!p)))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_29) let4!p) (PMul (PSub (PConst 1) (PConst sel_29)) let12!p)))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_30) let4!p) (PMul (PSub (PConst 1) (PConst sel_30)) let12!p)))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_31) let4!p) (PMul (PSub (PConst 1) (PConst sel_31)) let12!p)))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let26!p () (Poly Int) (PAdd (PMul (PConst sel_32) let4!p) (PMul (PSub (PConst 1) (PConst sel_32)) let12!p)))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let21!p () (Poly Int) (PAdd (PMul (PConst sel_33) let4!p) (PMul (PSub (PConst 1) (PConst sel_33)) let12!p)))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_34) let4!p) (PMul (PSub (PConst 1) (PConst sel_34)) let12!p)))
(define-fun let17!p () (Poly Int) (PMul let16!p let11!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let95!p let92!p) let87!p) let82!p) let77!p) let72!p) let67!p) let62!p) let57!p) let52!p) let47!p) let42!p) let37!p) let32!p) let27!p) let22!p) let17!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let10!p () (Poly Int) (PConst 131071))
(define-fun let166!p () (Poly Int) (PAdd (PAdd let165!p let97!p) let10!p))
; native part
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 0
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 2
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 4
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 6
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 8
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 10
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 12
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 14
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 16
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 18
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 20
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 22
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 24
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 26
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 28
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 30
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 32
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 34
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert let238) ; native 36
(assert let236) ; native 37
(assert let234) ; native 38
(assert let232) ; native 39
(assert let230) ; native 40
(assert let228) ; native 41
(assert let226) ; native 42
(assert let224) ; native 43
(assert let222) ; native 44
(assert let220) ; native 45
(assert let218) ; native 46
(assert let216) ; native 47
(assert let214) ; native 48
(assert let212) ; native 49
(assert let210) ; native 50
(assert let208) ; native 51
(assert let206) ; native 52
(assert let8) ; native 53
(assert let204) ; native 54
(assert (not let9)) ; native 55
; selector definitions
(assert (= sel_1 (ite let163 1 0))) ; def sel_1
(assert (= sel_2 (ite let159 1 0))) ; def sel_2
(assert (= sel_3 (ite let155 1 0))) ; def sel_3
(assert (= sel_4 (ite let151 1 0))) ; def sel_4
(assert (= sel_5 (ite let147 1 0))) ; def sel_5
(assert (= sel_6 (ite let143 1 0))) ; def sel_6
(assert (= sel_7 (ite let139 1 0))) ; def sel_7
(assert (= sel_8 (ite let135 1 0))) ; def sel_8
(assert (= sel_9 (ite let131 1 0))) ; def sel_9
(assert (= sel_10 (ite let127 1 0))) ; def sel_10
(assert (= sel_11 (ite let123 1 0))) ; def sel_11
(assert (= sel_12 (ite let119 1 0))) ; def sel_12
(assert (= sel_13 (ite let115 1 0))) ; def sel_13
(assert (= sel_14 (ite let111 1 0))) ; def sel_14
(assert (= sel_15 (ite let107 1 0))) ; def sel_15
(assert (= sel_16 (ite let103 1 0))) ; def sel_16
(assert (= sel_17 (ite let99 1 0))) ; def sel_17
(assert (= sel_18 (ite let94 1 0))) ; def sel_18
(assert (= sel_19 (ite let90 1 0))) ; def sel_19
(assert (= sel_20 (ite let85 1 0))) ; def sel_20
(assert (= sel_21 (ite let80 1 0))) ; def sel_21
(assert (= sel_22 (ite let75 1 0))) ; def sel_22
(assert (= sel_23 (ite let70 1 0))) ; def sel_23
(assert (= sel_24 (ite let65 1 0))) ; def sel_24
(assert (= sel_25 (ite let60 1 0))) ; def sel_25
(assert (= sel_26 (ite let55 1 0))) ; def sel_26
(assert (= sel_27 (ite let50 1 0))) ; def sel_27
(assert (= sel_28 (ite let45 1 0))) ; def sel_28
(assert (= sel_29 (ite let40 1 0))) ; def sel_29
(assert (= sel_30 (ite let35 1 0))) ; def sel_30
(assert (= sel_31 (ite let30 1 0))) ; def sel_31
(assert (= sel_32 (ite let25 1 0))) ; def sel_32
(assert (= sel_33 (ite let20 1 0))) ; def sel_33
(assert (= sel_34 (ite let15 1 0))) ; def sel_34
; algebraic part
(assert (eqmodP1 let237!p let202!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let235!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let233!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let231!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let229!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let227!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let225!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let223!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let221!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let219!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let217!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let215!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let213!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let211!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let209!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let207!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let205!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let203!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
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
(assert (eqP (PMul (PConst sel_31) (PSub (PConst sel_31) (PConst 1))) (PConst 0))) ; selfact sel_31
(assert (eqP (PMul (PConst sel_32) (PSub (PConst sel_32) (PConst 1))) (PConst 0))) ; selfact sel_32
(assert (eqP (PMul (PConst sel_33) (PSub (PConst sel_33) (PConst 1))) (PConst 0))) ; selfact sel_33
(assert (eqP (PMul (PConst sel_34) (PSub (PConst sel_34) (PConst 1))) (PConst 0))) ; selfact sel_34
(check-sat)
(exit)
