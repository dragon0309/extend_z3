; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvult_20.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 22/22/22/22 disj 0/0/0/0 neg 1/0/1/0 other 42/0/42/0; selectors 40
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
(declare-fun b () (_ BitVec 20))
(declare-fun a () (_ BitVec 20))
(declare-fun fresh_pf20_cmp_bit20 () Int)
(declare-fun fresh_pf19_cmp_bit19 () Int)
(declare-fun fresh_pf18_cmp_bit18 () Int)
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
(declare-fun sel_35 () Int)
(declare-fun sel_36 () Int)
(declare-fun sel_37 () Int)
(declare-fun sel_38 () Int)
(declare-fun sel_39 () Int)
(declare-fun sel_40 () Int)
(define-fun let0 () (_ BitVec 20) b)
(define-fun let1 () (_ BitVec 20) a)
(define-fun let2 () Bool (bvult let1 let0))
(define-fun let3 () Int fresh_pf20_cmp_bit20)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 1048575)
(define-fun let11 () Int 0)
(define-fun let12 () Int 524288)
(define-fun let13 () (_ BitVec 1) #b1)
(define-fun let14 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let15 () Bool (= let14 let13))
(define-fun let16 () Int (ite let15 let12 let11))
(define-fun let17 () Int 262144)
(define-fun let18 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let19 () Bool (= let18 let13))
(define-fun let20 () Int (ite let19 let17 let11))
(define-fun let21 () Int 131072)
(define-fun let22 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let23 () Bool (= let22 let13))
(define-fun let24 () Int (ite let23 let21 let11))
(define-fun let25 () Int 65536)
(define-fun let26 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let27 () Bool (= let26 let13))
(define-fun let28 () Int (ite let27 let25 let11))
(define-fun let29 () Int 32768)
(define-fun let30 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let31 () Bool (= let30 let13))
(define-fun let32 () Int (ite let31 let29 let11))
(define-fun let33 () Int 16384)
(define-fun let34 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let35 () Bool (= let34 let13))
(define-fun let36 () Int (ite let35 let33 let11))
(define-fun let37 () Int 8192)
(define-fun let38 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let39 () Bool (= let38 let13))
(define-fun let40 () Int (ite let39 let37 let11))
(define-fun let41 () Int 4096)
(define-fun let42 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let43 () Bool (= let42 let13))
(define-fun let44 () Int (ite let43 let41 let11))
(define-fun let45 () Int 2048)
(define-fun let46 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let47 () Bool (= let46 let13))
(define-fun let48 () Int (ite let47 let45 let11))
(define-fun let49 () Int 1024)
(define-fun let50 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let51 () Bool (= let50 let13))
(define-fun let52 () Int (ite let51 let49 let11))
(define-fun let53 () Int 512)
(define-fun let54 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let55 () Bool (= let54 let13))
(define-fun let56 () Int (ite let55 let53 let11))
(define-fun let57 () Int 256)
(define-fun let58 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let59 () Bool (= let58 let13))
(define-fun let60 () Int (ite let59 let57 let11))
(define-fun let61 () Int 128)
(define-fun let62 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let63 () Bool (= let62 let13))
(define-fun let64 () Int (ite let63 let61 let11))
(define-fun let65 () Int 64)
(define-fun let66 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let67 () Bool (= let66 let13))
(define-fun let68 () Int (ite let67 let65 let11))
(define-fun let69 () Int 32)
(define-fun let70 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let71 () Bool (= let70 let13))
(define-fun let72 () Int (ite let71 let69 let11))
(define-fun let73 () Int 16)
(define-fun let74 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let75 () Bool (= let74 let13))
(define-fun let76 () Int (ite let75 let73 let11))
(define-fun let77 () Int 8)
(define-fun let78 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let79 () Bool (= let78 let13))
(define-fun let80 () Int (ite let79 let77 let11))
(define-fun let81 () Int 4)
(define-fun let82 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let83 () Bool (= let82 let13))
(define-fun let84 () Int (ite let83 let81 let11))
(define-fun let85 () Int 2)
(define-fun let86 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let87 () Bool (= let86 let13))
(define-fun let88 () Int (ite let87 let85 let11))
(define-fun let89 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let90 () Bool (= let89 let13))
(define-fun let91 () Int (ite let90 let4 let11))
(define-fun let92 () Int (+ let91 let88 let84 let80 let76 let72 let68 let64 let60 let56 let52 let48 let44 let40 let36 let32 let28 let24 let20 let16))
(define-fun let93 () Int (- let92))
(define-fun let94 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let95 () Bool (= let94 let13))
(define-fun let96 () Int (ite let95 let12 let11))
(define-fun let97 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let98 () Bool (= let97 let13))
(define-fun let99 () Int (ite let98 let17 let11))
(define-fun let100 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let101 () Bool (= let100 let13))
(define-fun let102 () Int (ite let101 let21 let11))
(define-fun let103 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let104 () Bool (= let103 let13))
(define-fun let105 () Int (ite let104 let25 let11))
(define-fun let106 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let107 () Bool (= let106 let13))
(define-fun let108 () Int (ite let107 let29 let11))
(define-fun let109 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let110 () Bool (= let109 let13))
(define-fun let111 () Int (ite let110 let33 let11))
(define-fun let112 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let113 () Bool (= let112 let13))
(define-fun let114 () Int (ite let113 let37 let11))
(define-fun let115 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let116 () Bool (= let115 let13))
(define-fun let117 () Int (ite let116 let41 let11))
(define-fun let118 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let119 () Bool (= let118 let13))
(define-fun let120 () Int (ite let119 let45 let11))
(define-fun let121 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let122 () Bool (= let121 let13))
(define-fun let123 () Int (ite let122 let49 let11))
(define-fun let124 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let125 () Bool (= let124 let13))
(define-fun let126 () Int (ite let125 let53 let11))
(define-fun let127 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let128 () Bool (= let127 let13))
(define-fun let129 () Int (ite let128 let57 let11))
(define-fun let130 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let131 () Bool (= let130 let13))
(define-fun let132 () Int (ite let131 let61 let11))
(define-fun let133 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let134 () Bool (= let133 let13))
(define-fun let135 () Int (ite let134 let65 let11))
(define-fun let136 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let137 () Bool (= let136 let13))
(define-fun let138 () Int (ite let137 let69 let11))
(define-fun let139 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let140 () Bool (= let139 let13))
(define-fun let141 () Int (ite let140 let73 let11))
(define-fun let142 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let143 () Bool (= let142 let13))
(define-fun let144 () Int (ite let143 let77 let11))
(define-fun let145 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let146 () Bool (= let145 let13))
(define-fun let147 () Int (ite let146 let81 let11))
(define-fun let148 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let149 () Bool (= let148 let13))
(define-fun let150 () Int (ite let149 let85 let11))
(define-fun let151 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let152 () Bool (= let151 let13))
(define-fun let153 () Int (ite let152 let4 let11))
(define-fun let154 () Int (+ let153 let150 let147 let144 let141 let138 let135 let132 let129 let126 let123 let120 let117 let114 let111 let108 let105 let102 let99 let96))
(define-fun let155 () Int (+ let154 let93 let10))
(define-fun let156 () Int 1048576)
(define-fun let157 () Int (* let3 let156))
(define-fun let158 () Int fresh_pf19_cmp_bit19)
(define-fun let159 () Int (* let158 let12))
(define-fun let160 () Int fresh_pf18_cmp_bit18)
(define-fun let161 () Int (* let160 let17))
(define-fun let162 () Int fresh_pf17_cmp_bit17)
(define-fun let163 () Int (* let162 let21))
(define-fun let164 () Int fresh_pf16_cmp_bit16)
(define-fun let165 () Int (* let164 let25))
(define-fun let166 () Int fresh_pf15_cmp_bit15)
(define-fun let167 () Int (* let166 let29))
(define-fun let168 () Int fresh_pf14_cmp_bit14)
(define-fun let169 () Int (* let168 let33))
(define-fun let170 () Int fresh_pf13_cmp_bit13)
(define-fun let171 () Int (* let170 let37))
(define-fun let172 () Int fresh_pf12_cmp_bit12)
(define-fun let173 () Int (* let172 let41))
(define-fun let174 () Int fresh_pf11_cmp_bit11)
(define-fun let175 () Int (* let174 let45))
(define-fun let176 () Int fresh_pf10_cmp_bit10)
(define-fun let177 () Int (* let176 let49))
(define-fun let178 () Int fresh_pf9_cmp_bit9)
(define-fun let179 () Int (* let178 let53))
(define-fun let180 () Int fresh_pf8_cmp_bit8)
(define-fun let181 () Int (* let180 let57))
(define-fun let182 () Int fresh_pf7_cmp_bit7)
(define-fun let183 () Int (* let182 let61))
(define-fun let184 () Int fresh_pf6_cmp_bit6)
(define-fun let185 () Int (* let184 let65))
(define-fun let186 () Int fresh_pf5_cmp_bit5)
(define-fun let187 () Int (* let186 let69))
(define-fun let188 () Int fresh_pf4_cmp_bit4)
(define-fun let189 () Int (* let188 let73))
(define-fun let190 () Int fresh_pf3_cmp_bit3)
(define-fun let191 () Int (* let190 let77))
(define-fun let192 () Int fresh_pf2_cmp_bit2)
(define-fun let193 () Int (* let192 let81))
(define-fun let194 () Int fresh_pf1_cmp_bit1)
(define-fun let195 () Int (* let194 let85))
(define-fun let196 () Int fresh_pf0_cmp_bit0)
(define-fun let197 () Int (+ let196 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let159 let157))
(define-fun let198 () Bool (= (mod (- let197 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let158 let158))
(define-fun let200 () Bool (= (mod (- let199 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let160 let160))
(define-fun let202 () Bool (= (mod (- let201 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let162 let162))
(define-fun let204 () Bool (= (mod (- let203 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let164 let164))
(define-fun let206 () Bool (= (mod (- let205 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let166 let166))
(define-fun let208 () Bool (= (mod (- let207 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let168 let168))
(define-fun let210 () Bool (= (mod (- let209 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let170 let170))
(define-fun let212 () Bool (= (mod (- let211 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let172 let172))
(define-fun let214 () Bool (= (mod (- let213 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let174 let174))
(define-fun let216 () Bool (= (mod (- let215 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let176 let176))
(define-fun let218 () Bool (= (mod (- let217 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let178 let178))
(define-fun let220 () Bool (= (mod (- let219 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let180 let180))
(define-fun let222 () Bool (= (mod (- let221 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let182 let182))
(define-fun let224 () Bool (= (mod (- let223 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let184 let184))
(define-fun let226 () Bool (= (mod (- let225 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let186 let186))
(define-fun let228 () Bool (= (mod (- let227 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let188 let188))
(define-fun let230 () Bool (= (mod (- let229 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let190 let190))
(define-fun let232 () Bool (= (mod (- let231 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let192 let192))
(define-fun let234 () Bool (= (mod (- let233 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let194 let194))
(define-fun let236 () Bool (= (mod (- let235 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let196 let196))
(define-fun let238 () Bool (= (mod (- let237 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (and let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let8 let198))
(define-fun let240 () Bool (=> let239 let9))
(define-fun let241 () Bool (not let240))
(define-fun let196!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let237!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let235!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let233!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let231!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let229!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let227!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let225!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let223!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let221!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let219!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let217!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let215!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let213!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let211!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let209!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let207!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let205!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let203!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let201!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let199!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let7!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let85!p () (Poly Int) (PConst 2))
(define-fun let195!p () (Poly Int) (PMul let194!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 4))
(define-fun let193!p () (Poly Int) (PMul let192!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 8))
(define-fun let191!p () (Poly Int) (PMul let190!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 16))
(define-fun let189!p () (Poly Int) (PMul let188!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 32))
(define-fun let187!p () (Poly Int) (PMul let186!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 64))
(define-fun let185!p () (Poly Int) (PMul let184!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 128))
(define-fun let183!p () (Poly Int) (PMul let182!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 256))
(define-fun let181!p () (Poly Int) (PMul let180!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 512))
(define-fun let179!p () (Poly Int) (PMul let178!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 1024))
(define-fun let177!p () (Poly Int) (PMul let176!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 2048))
(define-fun let175!p () (Poly Int) (PMul let174!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 4096))
(define-fun let173!p () (Poly Int) (PMul let172!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 8192))
(define-fun let171!p () (Poly Int) (PMul let170!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 16384))
(define-fun let169!p () (Poly Int) (PMul let168!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 32768))
(define-fun let167!p () (Poly Int) (PMul let166!p let29!p))
(define-fun let25!p () (Poly Int) (PConst 65536))
(define-fun let165!p () (Poly Int) (PMul let164!p let25!p))
(define-fun let21!p () (Poly Int) (PConst 131072))
(define-fun let163!p () (Poly Int) (PMul let162!p let21!p))
(define-fun let17!p () (Poly Int) (PConst 262144))
(define-fun let161!p () (Poly Int) (PMul let160!p let17!p))
(define-fun let12!p () (Poly Int) (PConst 524288))
(define-fun let159!p () (Poly Int) (PMul let158!p let12!p))
(define-fun let156!p () (Poly Int) (PConst 1048576))
(define-fun let157!p () (Poly Int) (PMul let3!p let156!p))
(define-fun let197!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let196!p let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p) let177!p) let175!p) let173!p) let171!p) let169!p) let167!p) let165!p) let163!p) let161!p) let159!p) let157!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let153!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_2) let85!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_3) let81!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_4) let77!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_5) let73!p) (PMul (PSub (PConst 1) (PConst sel_5)) let11!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_6) let69!p) (PMul (PSub (PConst 1) (PConst sel_6)) let11!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_7) let65!p) (PMul (PSub (PConst 1) (PConst sel_7)) let11!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_8) let61!p) (PMul (PSub (PConst 1) (PConst sel_8)) let11!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_9) let57!p) (PMul (PSub (PConst 1) (PConst sel_9)) let11!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_10) let53!p) (PMul (PSub (PConst 1) (PConst sel_10)) let11!p)))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_11) let49!p) (PMul (PSub (PConst 1) (PConst sel_11)) let11!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_12) let45!p) (PMul (PSub (PConst 1) (PConst sel_12)) let11!p)))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_13) let41!p) (PMul (PSub (PConst 1) (PConst sel_13)) let11!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_14) let37!p) (PMul (PSub (PConst 1) (PConst sel_14)) let11!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_15) let33!p) (PMul (PSub (PConst 1) (PConst sel_15)) let11!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_16) let29!p) (PMul (PSub (PConst 1) (PConst sel_16)) let11!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_17) let25!p) (PMul (PSub (PConst 1) (PConst sel_17)) let11!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_18) let21!p) (PMul (PSub (PConst 1) (PConst sel_18)) let11!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_19) let17!p) (PMul (PSub (PConst 1) (PConst sel_19)) let11!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_20) let12!p) (PMul (PSub (PConst 1) (PConst sel_20)) let11!p)))
(define-fun let154!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let153!p let150!p) let147!p) let144!p) let141!p) let138!p) let135!p) let132!p) let129!p) let126!p) let123!p) let120!p) let117!p) let114!p) let111!p) let108!p) let105!p) let102!p) let99!p) let96!p))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_21) let4!p) (PMul (PSub (PConst 1) (PConst sel_21)) let11!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_22) let85!p) (PMul (PSub (PConst 1) (PConst sel_22)) let11!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_23) let81!p) (PMul (PSub (PConst 1) (PConst sel_23)) let11!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_24) let77!p) (PMul (PSub (PConst 1) (PConst sel_24)) let11!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_25) let73!p) (PMul (PSub (PConst 1) (PConst sel_25)) let11!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_26) let69!p) (PMul (PSub (PConst 1) (PConst sel_26)) let11!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_27) let65!p) (PMul (PSub (PConst 1) (PConst sel_27)) let11!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_28) let61!p) (PMul (PSub (PConst 1) (PConst sel_28)) let11!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_29) let57!p) (PMul (PSub (PConst 1) (PConst sel_29)) let11!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_30) let53!p) (PMul (PSub (PConst 1) (PConst sel_30)) let11!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_31) let49!p) (PMul (PSub (PConst 1) (PConst sel_31)) let11!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_32) let45!p) (PMul (PSub (PConst 1) (PConst sel_32)) let11!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_33) let41!p) (PMul (PSub (PConst 1) (PConst sel_33)) let11!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_34) let37!p) (PMul (PSub (PConst 1) (PConst sel_34)) let11!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_35) let33!p) (PMul (PSub (PConst 1) (PConst sel_35)) let11!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_36) let29!p) (PMul (PSub (PConst 1) (PConst sel_36)) let11!p)))
(define-fun let28!p () (Poly Int) (PAdd (PMul (PConst sel_37) let25!p) (PMul (PSub (PConst 1) (PConst sel_37)) let11!p)))
(define-fun let24!p () (Poly Int) (PAdd (PMul (PConst sel_38) let21!p) (PMul (PSub (PConst 1) (PConst sel_38)) let11!p)))
(define-fun let20!p () (Poly Int) (PAdd (PMul (PConst sel_39) let17!p) (PMul (PSub (PConst 1) (PConst sel_39)) let11!p)))
(define-fun let16!p () (Poly Int) (PAdd (PMul (PConst sel_40) let12!p) (PMul (PSub (PConst 1) (PConst sel_40)) let11!p)))
(define-fun let92!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let91!p let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p) let56!p) let52!p) let48!p) let44!p) let40!p) let36!p) let32!p) let28!p) let24!p) let20!p) let16!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let10!p () (Poly Int) (PConst 1048575))
(define-fun let155!p () (Poly Int) (PAdd (PAdd let154!p let93!p) let10!p))
; native part
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 0
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 2
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 4
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 6
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 8
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 10
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 12
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 14
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 16
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 18
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 20
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 22
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 24
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 26
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 28
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 30
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 32
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 34
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 36
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 38
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 40
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert let238) ; native 42
(assert let236) ; native 43
(assert let234) ; native 44
(assert let232) ; native 45
(assert let230) ; native 46
(assert let228) ; native 47
(assert let226) ; native 48
(assert let224) ; native 49
(assert let222) ; native 50
(assert let220) ; native 51
(assert let218) ; native 52
(assert let216) ; native 53
(assert let214) ; native 54
(assert let212) ; native 55
(assert let210) ; native 56
(assert let208) ; native 57
(assert let206) ; native 58
(assert let204) ; native 59
(assert let202) ; native 60
(assert let200) ; native 61
(assert let8) ; native 62
(assert let198) ; native 63
(assert (not let9)) ; native 64
; selector definitions
(assert (= sel_1 (ite let152 1 0))) ; def sel_1
(assert (= sel_2 (ite let149 1 0))) ; def sel_2
(assert (= sel_3 (ite let146 1 0))) ; def sel_3
(assert (= sel_4 (ite let143 1 0))) ; def sel_4
(assert (= sel_5 (ite let140 1 0))) ; def sel_5
(assert (= sel_6 (ite let137 1 0))) ; def sel_6
(assert (= sel_7 (ite let134 1 0))) ; def sel_7
(assert (= sel_8 (ite let131 1 0))) ; def sel_8
(assert (= sel_9 (ite let128 1 0))) ; def sel_9
(assert (= sel_10 (ite let125 1 0))) ; def sel_10
(assert (= sel_11 (ite let122 1 0))) ; def sel_11
(assert (= sel_12 (ite let119 1 0))) ; def sel_12
(assert (= sel_13 (ite let116 1 0))) ; def sel_13
(assert (= sel_14 (ite let113 1 0))) ; def sel_14
(assert (= sel_15 (ite let110 1 0))) ; def sel_15
(assert (= sel_16 (ite let107 1 0))) ; def sel_16
(assert (= sel_17 (ite let104 1 0))) ; def sel_17
(assert (= sel_18 (ite let101 1 0))) ; def sel_18
(assert (= sel_19 (ite let98 1 0))) ; def sel_19
(assert (= sel_20 (ite let95 1 0))) ; def sel_20
(assert (= sel_21 (ite let90 1 0))) ; def sel_21
(assert (= sel_22 (ite let87 1 0))) ; def sel_22
(assert (= sel_23 (ite let83 1 0))) ; def sel_23
(assert (= sel_24 (ite let79 1 0))) ; def sel_24
(assert (= sel_25 (ite let75 1 0))) ; def sel_25
(assert (= sel_26 (ite let71 1 0))) ; def sel_26
(assert (= sel_27 (ite let67 1 0))) ; def sel_27
(assert (= sel_28 (ite let63 1 0))) ; def sel_28
(assert (= sel_29 (ite let59 1 0))) ; def sel_29
(assert (= sel_30 (ite let55 1 0))) ; def sel_30
(assert (= sel_31 (ite let51 1 0))) ; def sel_31
(assert (= sel_32 (ite let47 1 0))) ; def sel_32
(assert (= sel_33 (ite let43 1 0))) ; def sel_33
(assert (= sel_34 (ite let39 1 0))) ; def sel_34
(assert (= sel_35 (ite let35 1 0))) ; def sel_35
(assert (= sel_36 (ite let31 1 0))) ; def sel_36
(assert (= sel_37 (ite let27 1 0))) ; def sel_37
(assert (= sel_38 (ite let23 1 0))) ; def sel_38
(assert (= sel_39 (ite let19 1 0))) ; def sel_39
(assert (= sel_40 (ite let15 1 0))) ; def sel_40
; algebraic part
(assert (eqmodP1 let237!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let235!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let233!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let231!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let229!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let227!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let225!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let223!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let221!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let219!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let217!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let215!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let213!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let211!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let209!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let207!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let205!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let203!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let201!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let199!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let7!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let197!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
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
(assert (eqP (PMul (PConst sel_35) (PSub (PConst sel_35) (PConst 1))) (PConst 0))) ; selfact sel_35
(assert (eqP (PMul (PConst sel_36) (PSub (PConst sel_36) (PConst 1))) (PConst 0))) ; selfact sel_36
(assert (eqP (PMul (PConst sel_37) (PSub (PConst sel_37) (PConst 1))) (PConst 0))) ; selfact sel_37
(assert (eqP (PMul (PConst sel_38) (PSub (PConst sel_38) (PConst 1))) (PConst 0))) ; selfact sel_38
(assert (eqP (PMul (PConst sel_39) (PSub (PConst sel_39) (PConst 1))) (PConst 0))) ; selfact sel_39
(assert (eqP (PMul (PConst sel_40) (PSub (PConst sel_40) (PConst 1))) (PConst 0))) ; selfact sel_40
(check-sat)
(exit)
