; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_30.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/0/1/0 other 62/0/62/0; selectors 60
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
(declare-fun fresh_pf29_sub_bit29 () Int)
(declare-fun b () (_ BitVec 30))
(declare-fun a () (_ BitVec 30))
(declare-fun fresh_pf28_sub_bit28 () Int)
(declare-fun fresh_pf27_sub_bit27 () Int)
(declare-fun fresh_pf26_sub_bit26 () Int)
(declare-fun fresh_pf25_sub_bit25 () Int)
(declare-fun fresh_pf24_sub_bit24 () Int)
(declare-fun fresh_pf23_sub_bit23 () Int)
(declare-fun fresh_pf22_sub_bit22 () Int)
(declare-fun fresh_pf21_sub_bit21 () Int)
(declare-fun fresh_pf20_sub_bit20 () Int)
(declare-fun fresh_pf19_sub_bit19 () Int)
(declare-fun fresh_pf18_sub_bit18 () Int)
(declare-fun fresh_pf17_sub_bit17 () Int)
(declare-fun fresh_pf16_sub_bit16 () Int)
(declare-fun fresh_pf15_sub_bit15 () Int)
(declare-fun fresh_pf14_sub_bit14 () Int)
(declare-fun fresh_pf13_sub_bit13 () Int)
(declare-fun fresh_pf12_sub_bit12 () Int)
(declare-fun fresh_pf11_sub_bit11 () Int)
(declare-fun fresh_pf10_sub_bit10 () Int)
(declare-fun fresh_pf9_sub_bit9 () Int)
(declare-fun fresh_pf8_sub_bit8 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf30_sub_bit30 () Int)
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
(declare-fun sel_41 () Int)
(declare-fun sel_42 () Int)
(declare-fun sel_43 () Int)
(declare-fun sel_44 () Int)
(declare-fun sel_45 () Int)
(declare-fun sel_46 () Int)
(declare-fun sel_47 () Int)
(declare-fun sel_48 () Int)
(declare-fun sel_49 () Int)
(declare-fun sel_50 () Int)
(declare-fun sel_51 () Int)
(declare-fun sel_52 () Int)
(declare-fun sel_53 () Int)
(declare-fun sel_54 () Int)
(declare-fun sel_55 () Int)
(declare-fun sel_56 () Int)
(declare-fun sel_57 () Int)
(declare-fun sel_58 () Int)
(declare-fun sel_59 () Int)
(declare-fun sel_60 () Int)
(define-fun let0 () Int fresh_pf29_sub_bit29)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 30) b)
(define-fun let5 () (_ BitVec 30) a)
(define-fun let6 () (_ BitVec 30) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 29 29) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf28_sub_bit28)
(define-fun let12 () (_ BitVec 1) ((_ extract 28 28) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf27_sub_bit27)
(define-fun let17 () (_ BitVec 1) ((_ extract 27 27) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf26_sub_bit26)
(define-fun let22 () (_ BitVec 1) ((_ extract 26 26) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf25_sub_bit25)
(define-fun let27 () (_ BitVec 1) ((_ extract 25 25) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf24_sub_bit24)
(define-fun let32 () (_ BitVec 1) ((_ extract 24 24) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf23_sub_bit23)
(define-fun let37 () (_ BitVec 1) ((_ extract 23 23) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf22_sub_bit22)
(define-fun let42 () (_ BitVec 1) ((_ extract 22 22) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf21_sub_bit21)
(define-fun let47 () (_ BitVec 1) ((_ extract 21 21) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf20_sub_bit20)
(define-fun let52 () (_ BitVec 1) ((_ extract 20 20) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf19_sub_bit19)
(define-fun let57 () (_ BitVec 1) ((_ extract 19 19) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf18_sub_bit18)
(define-fun let62 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf17_sub_bit17)
(define-fun let67 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf16_sub_bit16)
(define-fun let72 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf15_sub_bit15)
(define-fun let77 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf14_sub_bit14)
(define-fun let82 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf13_sub_bit13)
(define-fun let87 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf12_sub_bit12)
(define-fun let92 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf11_sub_bit11)
(define-fun let97 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int fresh_pf10_sub_bit10)
(define-fun let102 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Bool (= (mod (- let104 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int fresh_pf9_sub_bit9)
(define-fun let107 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Bool (= (mod (- let109 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int fresh_pf8_sub_bit8)
(define-fun let112 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Bool (= (mod (- let114 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int fresh_pf7_sub_bit7)
(define-fun let117 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let2 let1))
(define-fun let120 () Bool (= (mod (- let119 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int fresh_pf6_sub_bit6)
(define-fun let122 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let2 let1))
(define-fun let125 () Bool (= (mod (- let124 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int fresh_pf5_sub_bit5)
(define-fun let127 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let2 let1))
(define-fun let130 () Bool (= (mod (- let129 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int fresh_pf4_sub_bit4)
(define-fun let132 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let2 let1))
(define-fun let135 () Bool (= (mod (- let134 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int fresh_pf3_sub_bit3)
(define-fun let137 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let138 () Bool (= let137 let3))
(define-fun let139 () Int (ite let138 let2 let1))
(define-fun let140 () Bool (= (mod (- let139 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int fresh_pf2_sub_bit2)
(define-fun let142 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let2 let1))
(define-fun let145 () Bool (= (mod (- let144 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int fresh_pf1_sub_bit1)
(define-fun let147 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let2 let1))
(define-fun let150 () Bool (= (mod (- let149 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int fresh_pf0_sub_bit0)
(define-fun let152 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let153 () Bool (= let152 let3))
(define-fun let154 () Int (ite let153 let2 let1))
(define-fun let155 () Bool (= (mod (- let154 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Bool (and let155 let150 let145 let140 let135 let130 let125 let120 let115 let110 let105 let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let157 () Int 1073741824)
(define-fun let158 () Int 536870912)
(define-fun let159 () (_ BitVec 1) ((_ extract 29 29) let4))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let158 let1))
(define-fun let162 () Int 268435456)
(define-fun let163 () (_ BitVec 1) ((_ extract 28 28) let4))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let162 let1))
(define-fun let166 () Int 134217728)
(define-fun let167 () (_ BitVec 1) ((_ extract 27 27) let4))
(define-fun let168 () Bool (= let167 let3))
(define-fun let169 () Int (ite let168 let166 let1))
(define-fun let170 () Int 67108864)
(define-fun let171 () (_ BitVec 1) ((_ extract 26 26) let4))
(define-fun let172 () Bool (= let171 let3))
(define-fun let173 () Int (ite let172 let170 let1))
(define-fun let174 () Int 33554432)
(define-fun let175 () (_ BitVec 1) ((_ extract 25 25) let4))
(define-fun let176 () Bool (= let175 let3))
(define-fun let177 () Int (ite let176 let174 let1))
(define-fun let178 () Int 16777216)
(define-fun let179 () (_ BitVec 1) ((_ extract 24 24) let4))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let178 let1))
(define-fun let182 () Int 8388608)
(define-fun let183 () (_ BitVec 1) ((_ extract 23 23) let4))
(define-fun let184 () Bool (= let183 let3))
(define-fun let185 () Int (ite let184 let182 let1))
(define-fun let186 () Int 4194304)
(define-fun let187 () (_ BitVec 1) ((_ extract 22 22) let4))
(define-fun let188 () Bool (= let187 let3))
(define-fun let189 () Int (ite let188 let186 let1))
(define-fun let190 () Int 2097152)
(define-fun let191 () (_ BitVec 1) ((_ extract 21 21) let4))
(define-fun let192 () Bool (= let191 let3))
(define-fun let193 () Int (ite let192 let190 let1))
(define-fun let194 () Int 1048576)
(define-fun let195 () (_ BitVec 1) ((_ extract 20 20) let4))
(define-fun let196 () Bool (= let195 let3))
(define-fun let197 () Int (ite let196 let194 let1))
(define-fun let198 () Int 524288)
(define-fun let199 () (_ BitVec 1) ((_ extract 19 19) let4))
(define-fun let200 () Bool (= let199 let3))
(define-fun let201 () Int (ite let200 let198 let1))
(define-fun let202 () Int 262144)
(define-fun let203 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let204 () Bool (= let203 let3))
(define-fun let205 () Int (ite let204 let202 let1))
(define-fun let206 () Int 131072)
(define-fun let207 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let208 () Bool (= let207 let3))
(define-fun let209 () Int (ite let208 let206 let1))
(define-fun let210 () Int 65536)
(define-fun let211 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let212 () Bool (= let211 let3))
(define-fun let213 () Int (ite let212 let210 let1))
(define-fun let214 () Int 32768)
(define-fun let215 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let216 () Bool (= let215 let3))
(define-fun let217 () Int (ite let216 let214 let1))
(define-fun let218 () Int 16384)
(define-fun let219 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let220 () Bool (= let219 let3))
(define-fun let221 () Int (ite let220 let218 let1))
(define-fun let222 () Int 8192)
(define-fun let223 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let224 () Bool (= let223 let3))
(define-fun let225 () Int (ite let224 let222 let1))
(define-fun let226 () Int 4096)
(define-fun let227 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let228 () Bool (= let227 let3))
(define-fun let229 () Int (ite let228 let226 let1))
(define-fun let230 () Int 2048)
(define-fun let231 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let232 () Bool (= let231 let3))
(define-fun let233 () Int (ite let232 let230 let1))
(define-fun let234 () Int 1024)
(define-fun let235 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let236 () Bool (= let235 let3))
(define-fun let237 () Int (ite let236 let234 let1))
(define-fun let238 () Int 512)
(define-fun let239 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let240 () Bool (= let239 let3))
(define-fun let241 () Int (ite let240 let238 let1))
(define-fun let242 () Int 256)
(define-fun let243 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let244 () Bool (= let243 let3))
(define-fun let245 () Int (ite let244 let242 let1))
(define-fun let246 () Int 128)
(define-fun let247 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let248 () Bool (= let247 let3))
(define-fun let249 () Int (ite let248 let246 let1))
(define-fun let250 () Int 64)
(define-fun let251 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let252 () Bool (= let251 let3))
(define-fun let253 () Int (ite let252 let250 let1))
(define-fun let254 () Int 32)
(define-fun let255 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let256 () Bool (= let255 let3))
(define-fun let257 () Int (ite let256 let254 let1))
(define-fun let258 () Int 16)
(define-fun let259 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let260 () Bool (= let259 let3))
(define-fun let261 () Int (ite let260 let258 let1))
(define-fun let262 () Int 8)
(define-fun let263 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let264 () Bool (= let263 let3))
(define-fun let265 () Int (ite let264 let262 let1))
(define-fun let266 () Int 4)
(define-fun let267 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let268 () Bool (= let267 let3))
(define-fun let269 () Int (ite let268 let266 let1))
(define-fun let270 () Int 2)
(define-fun let271 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let272 () Bool (= let271 let3))
(define-fun let273 () Int (ite let272 let270 let1))
(define-fun let274 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let275 () Bool (= let274 let3))
(define-fun let276 () Int (ite let275 let2 let1))
(define-fun let277 () Int (+ let276 let273 let269 let265 let261 let257 let253 let249 let245 let241 let237 let233 let229 let225 let221 let217 let213 let209 let205 let201 let197 let193 let189 let185 let181 let177 let173 let169 let165 let161))
(define-fun let278 () Int (- let277))
(define-fun let279 () (_ BitVec 1) ((_ extract 29 29) let5))
(define-fun let280 () Bool (= let279 let3))
(define-fun let281 () Int (ite let280 let158 let1))
(define-fun let282 () (_ BitVec 1) ((_ extract 28 28) let5))
(define-fun let283 () Bool (= let282 let3))
(define-fun let284 () Int (ite let283 let162 let1))
(define-fun let285 () (_ BitVec 1) ((_ extract 27 27) let5))
(define-fun let286 () Bool (= let285 let3))
(define-fun let287 () Int (ite let286 let166 let1))
(define-fun let288 () (_ BitVec 1) ((_ extract 26 26) let5))
(define-fun let289 () Bool (= let288 let3))
(define-fun let290 () Int (ite let289 let170 let1))
(define-fun let291 () (_ BitVec 1) ((_ extract 25 25) let5))
(define-fun let292 () Bool (= let291 let3))
(define-fun let293 () Int (ite let292 let174 let1))
(define-fun let294 () (_ BitVec 1) ((_ extract 24 24) let5))
(define-fun let295 () Bool (= let294 let3))
(define-fun let296 () Int (ite let295 let178 let1))
(define-fun let297 () (_ BitVec 1) ((_ extract 23 23) let5))
(define-fun let298 () Bool (= let297 let3))
(define-fun let299 () Int (ite let298 let182 let1))
(define-fun let300 () (_ BitVec 1) ((_ extract 22 22) let5))
(define-fun let301 () Bool (= let300 let3))
(define-fun let302 () Int (ite let301 let186 let1))
(define-fun let303 () (_ BitVec 1) ((_ extract 21 21) let5))
(define-fun let304 () Bool (= let303 let3))
(define-fun let305 () Int (ite let304 let190 let1))
(define-fun let306 () (_ BitVec 1) ((_ extract 20 20) let5))
(define-fun let307 () Bool (= let306 let3))
(define-fun let308 () Int (ite let307 let194 let1))
(define-fun let309 () (_ BitVec 1) ((_ extract 19 19) let5))
(define-fun let310 () Bool (= let309 let3))
(define-fun let311 () Int (ite let310 let198 let1))
(define-fun let312 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let313 () Bool (= let312 let3))
(define-fun let314 () Int (ite let313 let202 let1))
(define-fun let315 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let316 () Bool (= let315 let3))
(define-fun let317 () Int (ite let316 let206 let1))
(define-fun let318 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let319 () Bool (= let318 let3))
(define-fun let320 () Int (ite let319 let210 let1))
(define-fun let321 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let322 () Bool (= let321 let3))
(define-fun let323 () Int (ite let322 let214 let1))
(define-fun let324 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let325 () Bool (= let324 let3))
(define-fun let326 () Int (ite let325 let218 let1))
(define-fun let327 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let328 () Bool (= let327 let3))
(define-fun let329 () Int (ite let328 let222 let1))
(define-fun let330 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let331 () Bool (= let330 let3))
(define-fun let332 () Int (ite let331 let226 let1))
(define-fun let333 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let334 () Bool (= let333 let3))
(define-fun let335 () Int (ite let334 let230 let1))
(define-fun let336 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let337 () Bool (= let336 let3))
(define-fun let338 () Int (ite let337 let234 let1))
(define-fun let339 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let340 () Bool (= let339 let3))
(define-fun let341 () Int (ite let340 let238 let1))
(define-fun let342 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let343 () Bool (= let342 let3))
(define-fun let344 () Int (ite let343 let242 let1))
(define-fun let345 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let346 () Bool (= let345 let3))
(define-fun let347 () Int (ite let346 let246 let1))
(define-fun let348 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let349 () Bool (= let348 let3))
(define-fun let350 () Int (ite let349 let250 let1))
(define-fun let351 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let352 () Bool (= let351 let3))
(define-fun let353 () Int (ite let352 let254 let1))
(define-fun let354 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let355 () Bool (= let354 let3))
(define-fun let356 () Int (ite let355 let258 let1))
(define-fun let357 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let358 () Bool (= let357 let3))
(define-fun let359 () Int (ite let358 let262 let1))
(define-fun let360 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let361 () Bool (= let360 let3))
(define-fun let362 () Int (ite let361 let266 let1))
(define-fun let363 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let364 () Bool (= let363 let3))
(define-fun let365 () Int (ite let364 let270 let1))
(define-fun let366 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let367 () Bool (= let366 let3))
(define-fun let368 () Int (ite let367 let2 let1))
(define-fun let369 () Int (+ let368 let365 let362 let359 let356 let353 let350 let347 let344 let341 let338 let335 let332 let329 let326 let323 let320 let317 let314 let311 let308 let305 let302 let299 let296 let293 let290 let287 let284 let281))
(define-fun let370 () Int (+ let369 let278 let157))
(define-fun let371 () Int fresh_pf30_sub_bit30)
(define-fun let372 () Int (* let371 let157))
(define-fun let373 () Int (* let0 let158))
(define-fun let374 () Int (* let11 let162))
(define-fun let375 () Int (* let16 let166))
(define-fun let376 () Int (* let21 let170))
(define-fun let377 () Int (* let26 let174))
(define-fun let378 () Int (* let31 let178))
(define-fun let379 () Int (* let36 let182))
(define-fun let380 () Int (* let41 let186))
(define-fun let381 () Int (* let46 let190))
(define-fun let382 () Int (* let51 let194))
(define-fun let383 () Int (* let56 let198))
(define-fun let384 () Int (* let61 let202))
(define-fun let385 () Int (* let66 let206))
(define-fun let386 () Int (* let71 let210))
(define-fun let387 () Int (* let76 let214))
(define-fun let388 () Int (* let81 let218))
(define-fun let389 () Int (* let86 let222))
(define-fun let390 () Int (* let91 let226))
(define-fun let391 () Int (* let96 let230))
(define-fun let392 () Int (* let101 let234))
(define-fun let393 () Int (* let106 let238))
(define-fun let394 () Int (* let111 let242))
(define-fun let395 () Int (* let116 let246))
(define-fun let396 () Int (* let121 let250))
(define-fun let397 () Int (* let126 let254))
(define-fun let398 () Int (* let131 let258))
(define-fun let399 () Int (* let136 let262))
(define-fun let400 () Int (* let141 let266))
(define-fun let401 () Int (* let146 let270))
(define-fun let402 () Int (+ let151 let401 let400 let399 let398 let397 let396 let395 let394 let393 let392 let391 let390 let389 let388 let387 let386 let385 let384 let383 let382 let381 let380 let379 let378 let377 let376 let375 let374 let373 let372))
(define-fun let403 () Bool (= (mod (- let402 let370) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let404 () Int (* let371 let371))
(define-fun let405 () Bool (= (mod (- let404 let371) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let406 () Int (* let0 let0))
(define-fun let407 () Bool (= (mod (- let406 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let408 () Int (* let11 let11))
(define-fun let409 () Bool (= (mod (- let408 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let410 () Int (* let16 let16))
(define-fun let411 () Bool (= (mod (- let410 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let412 () Int (* let21 let21))
(define-fun let413 () Bool (= (mod (- let412 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let414 () Int (* let26 let26))
(define-fun let415 () Bool (= (mod (- let414 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let416 () Int (* let31 let31))
(define-fun let417 () Bool (= (mod (- let416 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let418 () Int (* let36 let36))
(define-fun let419 () Bool (= (mod (- let418 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let420 () Int (* let41 let41))
(define-fun let421 () Bool (= (mod (- let420 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let422 () Int (* let46 let46))
(define-fun let423 () Bool (= (mod (- let422 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let424 () Int (* let51 let51))
(define-fun let425 () Bool (= (mod (- let424 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let426 () Int (* let56 let56))
(define-fun let427 () Bool (= (mod (- let426 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let428 () Int (* let61 let61))
(define-fun let429 () Bool (= (mod (- let428 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let430 () Int (* let66 let66))
(define-fun let431 () Bool (= (mod (- let430 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let432 () Int (* let71 let71))
(define-fun let433 () Bool (= (mod (- let432 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let434 () Int (* let76 let76))
(define-fun let435 () Bool (= (mod (- let434 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let436 () Int (* let81 let81))
(define-fun let437 () Bool (= (mod (- let436 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let438 () Int (* let86 let86))
(define-fun let439 () Bool (= (mod (- let438 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let440 () Int (* let91 let91))
(define-fun let441 () Bool (= (mod (- let440 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let442 () Int (* let96 let96))
(define-fun let443 () Bool (= (mod (- let442 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let444 () Int (* let101 let101))
(define-fun let445 () Bool (= (mod (- let444 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let446 () Int (* let106 let106))
(define-fun let447 () Bool (= (mod (- let446 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let448 () Int (* let111 let111))
(define-fun let449 () Bool (= (mod (- let448 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let450 () Int (* let116 let116))
(define-fun let451 () Bool (= (mod (- let450 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let452 () Int (* let121 let121))
(define-fun let453 () Bool (= (mod (- let452 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let454 () Int (* let126 let126))
(define-fun let455 () Bool (= (mod (- let454 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let456 () Int (* let131 let131))
(define-fun let457 () Bool (= (mod (- let456 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let458 () Int (* let136 let136))
(define-fun let459 () Bool (= (mod (- let458 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let460 () Int (* let141 let141))
(define-fun let461 () Bool (= (mod (- let460 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let462 () Int (* let146 let146))
(define-fun let463 () Bool (= (mod (- let462 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let464 () Int (* let151 let151))
(define-fun let465 () Bool (= (mod (- let464 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let466 () Bool (and let465 let463 let461 let459 let457 let455 let453 let451 let449 let447 let445 let443 let441 let439 let437 let435 let433 let431 let429 let427 let425 let423 let421 let419 let417 let415 let413 let411 let409 let407 let405 let403))
(define-fun let467 () Bool (=> let466 let156))
(define-fun let468 () Bool (not let467))
(define-fun let151!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let464!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let462!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let460!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let458!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let456!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let454!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let452!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let450!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let448!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let446!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let444!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let442!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let440!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let438!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let436!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let434!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let432!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let430!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let428!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf19_sub_bit19))
(define-fun let426!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf20_sub_bit20))
(define-fun let424!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf21_sub_bit21))
(define-fun let422!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf22_sub_bit22))
(define-fun let420!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf23_sub_bit23))
(define-fun let418!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf24_sub_bit24))
(define-fun let416!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf25_sub_bit25))
(define-fun let414!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf26_sub_bit26))
(define-fun let412!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf27_sub_bit27))
(define-fun let410!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf28_sub_bit28))
(define-fun let408!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf29_sub_bit29))
(define-fun let406!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let371!p () (Poly Int) (PConst fresh_pf30_sub_bit30))
(define-fun let404!p () (Poly Int) (PMul let371!p let371!p))
(define-fun let270!p () (Poly Int) (PConst 2))
(define-fun let401!p () (Poly Int) (PMul let146!p let270!p))
(define-fun let266!p () (Poly Int) (PConst 4))
(define-fun let400!p () (Poly Int) (PMul let141!p let266!p))
(define-fun let262!p () (Poly Int) (PConst 8))
(define-fun let399!p () (Poly Int) (PMul let136!p let262!p))
(define-fun let258!p () (Poly Int) (PConst 16))
(define-fun let398!p () (Poly Int) (PMul let131!p let258!p))
(define-fun let254!p () (Poly Int) (PConst 32))
(define-fun let397!p () (Poly Int) (PMul let126!p let254!p))
(define-fun let250!p () (Poly Int) (PConst 64))
(define-fun let396!p () (Poly Int) (PMul let121!p let250!p))
(define-fun let246!p () (Poly Int) (PConst 128))
(define-fun let395!p () (Poly Int) (PMul let116!p let246!p))
(define-fun let242!p () (Poly Int) (PConst 256))
(define-fun let394!p () (Poly Int) (PMul let111!p let242!p))
(define-fun let238!p () (Poly Int) (PConst 512))
(define-fun let393!p () (Poly Int) (PMul let106!p let238!p))
(define-fun let234!p () (Poly Int) (PConst 1024))
(define-fun let392!p () (Poly Int) (PMul let101!p let234!p))
(define-fun let230!p () (Poly Int) (PConst 2048))
(define-fun let391!p () (Poly Int) (PMul let96!p let230!p))
(define-fun let226!p () (Poly Int) (PConst 4096))
(define-fun let390!p () (Poly Int) (PMul let91!p let226!p))
(define-fun let222!p () (Poly Int) (PConst 8192))
(define-fun let389!p () (Poly Int) (PMul let86!p let222!p))
(define-fun let218!p () (Poly Int) (PConst 16384))
(define-fun let388!p () (Poly Int) (PMul let81!p let218!p))
(define-fun let214!p () (Poly Int) (PConst 32768))
(define-fun let387!p () (Poly Int) (PMul let76!p let214!p))
(define-fun let210!p () (Poly Int) (PConst 65536))
(define-fun let386!p () (Poly Int) (PMul let71!p let210!p))
(define-fun let206!p () (Poly Int) (PConst 131072))
(define-fun let385!p () (Poly Int) (PMul let66!p let206!p))
(define-fun let202!p () (Poly Int) (PConst 262144))
(define-fun let384!p () (Poly Int) (PMul let61!p let202!p))
(define-fun let198!p () (Poly Int) (PConst 524288))
(define-fun let383!p () (Poly Int) (PMul let56!p let198!p))
(define-fun let194!p () (Poly Int) (PConst 1048576))
(define-fun let382!p () (Poly Int) (PMul let51!p let194!p))
(define-fun let190!p () (Poly Int) (PConst 2097152))
(define-fun let381!p () (Poly Int) (PMul let46!p let190!p))
(define-fun let186!p () (Poly Int) (PConst 4194304))
(define-fun let380!p () (Poly Int) (PMul let41!p let186!p))
(define-fun let182!p () (Poly Int) (PConst 8388608))
(define-fun let379!p () (Poly Int) (PMul let36!p let182!p))
(define-fun let178!p () (Poly Int) (PConst 16777216))
(define-fun let378!p () (Poly Int) (PMul let31!p let178!p))
(define-fun let174!p () (Poly Int) (PConst 33554432))
(define-fun let377!p () (Poly Int) (PMul let26!p let174!p))
(define-fun let170!p () (Poly Int) (PConst 67108864))
(define-fun let376!p () (Poly Int) (PMul let21!p let170!p))
(define-fun let166!p () (Poly Int) (PConst 134217728))
(define-fun let375!p () (Poly Int) (PMul let16!p let166!p))
(define-fun let162!p () (Poly Int) (PConst 268435456))
(define-fun let374!p () (Poly Int) (PMul let11!p let162!p))
(define-fun let158!p () (Poly Int) (PConst 536870912))
(define-fun let373!p () (Poly Int) (PMul let0!p let158!p))
(define-fun let157!p () (Poly Int) (PConst 1073741824))
(define-fun let372!p () (Poly Int) (PMul let371!p let157!p))
(define-fun let402!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let151!p let401!p) let400!p) let399!p) let398!p) let397!p) let396!p) let395!p) let394!p) let393!p) let392!p) let391!p) let390!p) let389!p) let388!p) let387!p) let386!p) let385!p) let384!p) let383!p) let382!p) let381!p) let380!p) let379!p) let378!p) let377!p) let376!p) let375!p) let374!p) let373!p) let372!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let368!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let365!p () (Poly Int) (PAdd (PMul (PConst sel_2) let270!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let362!p () (Poly Int) (PAdd (PMul (PConst sel_3) let266!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let359!p () (Poly Int) (PAdd (PMul (PConst sel_4) let262!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let356!p () (Poly Int) (PAdd (PMul (PConst sel_5) let258!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let353!p () (Poly Int) (PAdd (PMul (PConst sel_6) let254!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let350!p () (Poly Int) (PAdd (PMul (PConst sel_7) let250!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let347!p () (Poly Int) (PAdd (PMul (PConst sel_8) let246!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let344!p () (Poly Int) (PAdd (PMul (PConst sel_9) let242!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let341!p () (Poly Int) (PAdd (PMul (PConst sel_10) let238!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let338!p () (Poly Int) (PAdd (PMul (PConst sel_11) let234!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let335!p () (Poly Int) (PAdd (PMul (PConst sel_12) let230!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let332!p () (Poly Int) (PAdd (PMul (PConst sel_13) let226!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let329!p () (Poly Int) (PAdd (PMul (PConst sel_14) let222!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let326!p () (Poly Int) (PAdd (PMul (PConst sel_15) let218!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let323!p () (Poly Int) (PAdd (PMul (PConst sel_16) let214!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let320!p () (Poly Int) (PAdd (PMul (PConst sel_17) let210!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let317!p () (Poly Int) (PAdd (PMul (PConst sel_18) let206!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let314!p () (Poly Int) (PAdd (PMul (PConst sel_19) let202!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let311!p () (Poly Int) (PAdd (PMul (PConst sel_20) let198!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let308!p () (Poly Int) (PAdd (PMul (PConst sel_21) let194!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let305!p () (Poly Int) (PAdd (PMul (PConst sel_22) let190!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let302!p () (Poly Int) (PAdd (PMul (PConst sel_23) let186!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let299!p () (Poly Int) (PAdd (PMul (PConst sel_24) let182!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let296!p () (Poly Int) (PAdd (PMul (PConst sel_25) let178!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let293!p () (Poly Int) (PAdd (PMul (PConst sel_26) let174!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let290!p () (Poly Int) (PAdd (PMul (PConst sel_27) let170!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let287!p () (Poly Int) (PAdd (PMul (PConst sel_28) let166!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let284!p () (Poly Int) (PAdd (PMul (PConst sel_29) let162!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let281!p () (Poly Int) (PAdd (PMul (PConst sel_30) let158!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let369!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let368!p let365!p) let362!p) let359!p) let356!p) let353!p) let350!p) let347!p) let344!p) let341!p) let338!p) let335!p) let332!p) let329!p) let326!p) let323!p) let320!p) let317!p) let314!p) let311!p) let308!p) let305!p) let302!p) let299!p) let296!p) let293!p) let290!p) let287!p) let284!p) let281!p))
(define-fun let276!p () (Poly Int) (PAdd (PMul (PConst sel_31) let2!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let273!p () (Poly Int) (PAdd (PMul (PConst sel_32) let270!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let269!p () (Poly Int) (PAdd (PMul (PConst sel_33) let266!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let265!p () (Poly Int) (PAdd (PMul (PConst sel_34) let262!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let261!p () (Poly Int) (PAdd (PMul (PConst sel_35) let258!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let257!p () (Poly Int) (PAdd (PMul (PConst sel_36) let254!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let253!p () (Poly Int) (PAdd (PMul (PConst sel_37) let250!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let249!p () (Poly Int) (PAdd (PMul (PConst sel_38) let246!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let245!p () (Poly Int) (PAdd (PMul (PConst sel_39) let242!p) (PMul (PSub (PConst 1) (PConst sel_39)) let1!p)))
(define-fun let241!p () (Poly Int) (PAdd (PMul (PConst sel_40) let238!p) (PMul (PSub (PConst 1) (PConst sel_40)) let1!p)))
(define-fun let237!p () (Poly Int) (PAdd (PMul (PConst sel_41) let234!p) (PMul (PSub (PConst 1) (PConst sel_41)) let1!p)))
(define-fun let233!p () (Poly Int) (PAdd (PMul (PConst sel_42) let230!p) (PMul (PSub (PConst 1) (PConst sel_42)) let1!p)))
(define-fun let229!p () (Poly Int) (PAdd (PMul (PConst sel_43) let226!p) (PMul (PSub (PConst 1) (PConst sel_43)) let1!p)))
(define-fun let225!p () (Poly Int) (PAdd (PMul (PConst sel_44) let222!p) (PMul (PSub (PConst 1) (PConst sel_44)) let1!p)))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_45) let218!p) (PMul (PSub (PConst 1) (PConst sel_45)) let1!p)))
(define-fun let217!p () (Poly Int) (PAdd (PMul (PConst sel_46) let214!p) (PMul (PSub (PConst 1) (PConst sel_46)) let1!p)))
(define-fun let213!p () (Poly Int) (PAdd (PMul (PConst sel_47) let210!p) (PMul (PSub (PConst 1) (PConst sel_47)) let1!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_48) let206!p) (PMul (PSub (PConst 1) (PConst sel_48)) let1!p)))
(define-fun let205!p () (Poly Int) (PAdd (PMul (PConst sel_49) let202!p) (PMul (PSub (PConst 1) (PConst sel_49)) let1!p)))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_50) let198!p) (PMul (PSub (PConst 1) (PConst sel_50)) let1!p)))
(define-fun let197!p () (Poly Int) (PAdd (PMul (PConst sel_51) let194!p) (PMul (PSub (PConst 1) (PConst sel_51)) let1!p)))
(define-fun let193!p () (Poly Int) (PAdd (PMul (PConst sel_52) let190!p) (PMul (PSub (PConst 1) (PConst sel_52)) let1!p)))
(define-fun let189!p () (Poly Int) (PAdd (PMul (PConst sel_53) let186!p) (PMul (PSub (PConst 1) (PConst sel_53)) let1!p)))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_54) let182!p) (PMul (PSub (PConst 1) (PConst sel_54)) let1!p)))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_55) let178!p) (PMul (PSub (PConst 1) (PConst sel_55)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_56) let174!p) (PMul (PSub (PConst 1) (PConst sel_56)) let1!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_57) let170!p) (PMul (PSub (PConst 1) (PConst sel_57)) let1!p)))
(define-fun let169!p () (Poly Int) (PAdd (PMul (PConst sel_58) let166!p) (PMul (PSub (PConst 1) (PConst sel_58)) let1!p)))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_59) let162!p) (PMul (PSub (PConst 1) (PConst sel_59)) let1!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_60) let158!p) (PMul (PSub (PConst 1) (PConst sel_60)) let1!p)))
(define-fun let277!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let276!p let273!p) let269!p) let265!p) let261!p) let257!p) let253!p) let249!p) let245!p) let241!p) let237!p) let233!p) let229!p) let225!p) let221!p) let217!p) let213!p) let209!p) let205!p) let201!p) let197!p) let193!p) let189!p) let185!p) let181!p) let177!p) let173!p) let169!p) let165!p) let161!p))
(define-fun let278!p () (Poly Int) (PNeg let277!p))
(define-fun let370!p () (Poly Int) (PAdd (PAdd let369!p let278!p) let157!p))
; native part
(assert (>= fresh_pf29_sub_bit29 0)) ; native 0
(assert (< fresh_pf29_sub_bit29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf28_sub_bit28 0)) ; native 2
(assert (< fresh_pf28_sub_bit28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf27_sub_bit27 0)) ; native 4
(assert (< fresh_pf27_sub_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf26_sub_bit26 0)) ; native 6
(assert (< fresh_pf26_sub_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf25_sub_bit25 0)) ; native 8
(assert (< fresh_pf25_sub_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf24_sub_bit24 0)) ; native 10
(assert (< fresh_pf24_sub_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf23_sub_bit23 0)) ; native 12
(assert (< fresh_pf23_sub_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf22_sub_bit22 0)) ; native 14
(assert (< fresh_pf22_sub_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf21_sub_bit21 0)) ; native 16
(assert (< fresh_pf21_sub_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf20_sub_bit20 0)) ; native 18
(assert (< fresh_pf20_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf19_sub_bit19 0)) ; native 20
(assert (< fresh_pf19_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf18_sub_bit18 0)) ; native 22
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf17_sub_bit17 0)) ; native 24
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf16_sub_bit16 0)) ; native 26
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf15_sub_bit15 0)) ; native 28
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf14_sub_bit14 0)) ; native 30
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf13_sub_bit13 0)) ; native 32
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf12_sub_bit12 0)) ; native 34
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf11_sub_bit11 0)) ; native 36
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf10_sub_bit10 0)) ; native 38
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf9_sub_bit9 0)) ; native 40
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf8_sub_bit8 0)) ; native 42
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf7_sub_bit7 0)) ; native 44
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf6_sub_bit6 0)) ; native 46
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf5_sub_bit5 0)) ; native 48
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf4_sub_bit4 0)) ; native 50
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf3_sub_bit3 0)) ; native 52
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf2_sub_bit2 0)) ; native 54
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf1_sub_bit1 0)) ; native 56
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf0_sub_bit0 0)) ; native 58
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf30_sub_bit30 0)) ; native 60
(assert (< fresh_pf30_sub_bit30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert let465) ; native 62
(assert let463) ; native 63
(assert let461) ; native 64
(assert let459) ; native 65
(assert let457) ; native 66
(assert let455) ; native 67
(assert let453) ; native 68
(assert let451) ; native 69
(assert let449) ; native 70
(assert let447) ; native 71
(assert let445) ; native 72
(assert let443) ; native 73
(assert let441) ; native 74
(assert let439) ; native 75
(assert let437) ; native 76
(assert let435) ; native 77
(assert let433) ; native 78
(assert let431) ; native 79
(assert let429) ; native 80
(assert let427) ; native 81
(assert let425) ; native 82
(assert let423) ; native 83
(assert let421) ; native 84
(assert let419) ; native 85
(assert let417) ; native 86
(assert let415) ; native 87
(assert let413) ; native 88
(assert let411) ; native 89
(assert let409) ; native 90
(assert let407) ; native 91
(assert let405) ; native 92
(assert let403) ; native 93
(assert (not let156)) ; native 94
; selector definitions
(assert (= sel_1 (ite let367 1 0))) ; def sel_1
(assert (= sel_2 (ite let364 1 0))) ; def sel_2
(assert (= sel_3 (ite let361 1 0))) ; def sel_3
(assert (= sel_4 (ite let358 1 0))) ; def sel_4
(assert (= sel_5 (ite let355 1 0))) ; def sel_5
(assert (= sel_6 (ite let352 1 0))) ; def sel_6
(assert (= sel_7 (ite let349 1 0))) ; def sel_7
(assert (= sel_8 (ite let346 1 0))) ; def sel_8
(assert (= sel_9 (ite let343 1 0))) ; def sel_9
(assert (= sel_10 (ite let340 1 0))) ; def sel_10
(assert (= sel_11 (ite let337 1 0))) ; def sel_11
(assert (= sel_12 (ite let334 1 0))) ; def sel_12
(assert (= sel_13 (ite let331 1 0))) ; def sel_13
(assert (= sel_14 (ite let328 1 0))) ; def sel_14
(assert (= sel_15 (ite let325 1 0))) ; def sel_15
(assert (= sel_16 (ite let322 1 0))) ; def sel_16
(assert (= sel_17 (ite let319 1 0))) ; def sel_17
(assert (= sel_18 (ite let316 1 0))) ; def sel_18
(assert (= sel_19 (ite let313 1 0))) ; def sel_19
(assert (= sel_20 (ite let310 1 0))) ; def sel_20
(assert (= sel_21 (ite let307 1 0))) ; def sel_21
(assert (= sel_22 (ite let304 1 0))) ; def sel_22
(assert (= sel_23 (ite let301 1 0))) ; def sel_23
(assert (= sel_24 (ite let298 1 0))) ; def sel_24
(assert (= sel_25 (ite let295 1 0))) ; def sel_25
(assert (= sel_26 (ite let292 1 0))) ; def sel_26
(assert (= sel_27 (ite let289 1 0))) ; def sel_27
(assert (= sel_28 (ite let286 1 0))) ; def sel_28
(assert (= sel_29 (ite let283 1 0))) ; def sel_29
(assert (= sel_30 (ite let280 1 0))) ; def sel_30
(assert (= sel_31 (ite let275 1 0))) ; def sel_31
(assert (= sel_32 (ite let272 1 0))) ; def sel_32
(assert (= sel_33 (ite let268 1 0))) ; def sel_33
(assert (= sel_34 (ite let264 1 0))) ; def sel_34
(assert (= sel_35 (ite let260 1 0))) ; def sel_35
(assert (= sel_36 (ite let256 1 0))) ; def sel_36
(assert (= sel_37 (ite let252 1 0))) ; def sel_37
(assert (= sel_38 (ite let248 1 0))) ; def sel_38
(assert (= sel_39 (ite let244 1 0))) ; def sel_39
(assert (= sel_40 (ite let240 1 0))) ; def sel_40
(assert (= sel_41 (ite let236 1 0))) ; def sel_41
(assert (= sel_42 (ite let232 1 0))) ; def sel_42
(assert (= sel_43 (ite let228 1 0))) ; def sel_43
(assert (= sel_44 (ite let224 1 0))) ; def sel_44
(assert (= sel_45 (ite let220 1 0))) ; def sel_45
(assert (= sel_46 (ite let216 1 0))) ; def sel_46
(assert (= sel_47 (ite let212 1 0))) ; def sel_47
(assert (= sel_48 (ite let208 1 0))) ; def sel_48
(assert (= sel_49 (ite let204 1 0))) ; def sel_49
(assert (= sel_50 (ite let200 1 0))) ; def sel_50
(assert (= sel_51 (ite let196 1 0))) ; def sel_51
(assert (= sel_52 (ite let192 1 0))) ; def sel_52
(assert (= sel_53 (ite let188 1 0))) ; def sel_53
(assert (= sel_54 (ite let184 1 0))) ; def sel_54
(assert (= sel_55 (ite let180 1 0))) ; def sel_55
(assert (= sel_56 (ite let176 1 0))) ; def sel_56
(assert (= sel_57 (ite let172 1 0))) ; def sel_57
(assert (= sel_58 (ite let168 1 0))) ; def sel_58
(assert (= sel_59 (ite let164 1 0))) ; def sel_59
(assert (= sel_60 (ite let160 1 0))) ; def sel_60
; algebraic part
(assert (eqmodP1 let464!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let462!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let460!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let458!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let456!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let454!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let452!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let450!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let448!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let446!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let444!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let442!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let440!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let438!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let436!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let434!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let432!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let430!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let428!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let426!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let424!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let422!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let420!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let418!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let416!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let414!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let412!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let410!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let408!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let406!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let404!p let371!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let402!p let370!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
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
(assert (eqP (PMul (PConst sel_41) (PSub (PConst sel_41) (PConst 1))) (PConst 0))) ; selfact sel_41
(assert (eqP (PMul (PConst sel_42) (PSub (PConst sel_42) (PConst 1))) (PConst 0))) ; selfact sel_42
(assert (eqP (PMul (PConst sel_43) (PSub (PConst sel_43) (PConst 1))) (PConst 0))) ; selfact sel_43
(assert (eqP (PMul (PConst sel_44) (PSub (PConst sel_44) (PConst 1))) (PConst 0))) ; selfact sel_44
(assert (eqP (PMul (PConst sel_45) (PSub (PConst sel_45) (PConst 1))) (PConst 0))) ; selfact sel_45
(assert (eqP (PMul (PConst sel_46) (PSub (PConst sel_46) (PConst 1))) (PConst 0))) ; selfact sel_46
(assert (eqP (PMul (PConst sel_47) (PSub (PConst sel_47) (PConst 1))) (PConst 0))) ; selfact sel_47
(assert (eqP (PMul (PConst sel_48) (PSub (PConst sel_48) (PConst 1))) (PConst 0))) ; selfact sel_48
(assert (eqP (PMul (PConst sel_49) (PSub (PConst sel_49) (PConst 1))) (PConst 0))) ; selfact sel_49
(assert (eqP (PMul (PConst sel_50) (PSub (PConst sel_50) (PConst 1))) (PConst 0))) ; selfact sel_50
(assert (eqP (PMul (PConst sel_51) (PSub (PConst sel_51) (PConst 1))) (PConst 0))) ; selfact sel_51
(assert (eqP (PMul (PConst sel_52) (PSub (PConst sel_52) (PConst 1))) (PConst 0))) ; selfact sel_52
(assert (eqP (PMul (PConst sel_53) (PSub (PConst sel_53) (PConst 1))) (PConst 0))) ; selfact sel_53
(assert (eqP (PMul (PConst sel_54) (PSub (PConst sel_54) (PConst 1))) (PConst 0))) ; selfact sel_54
(assert (eqP (PMul (PConst sel_55) (PSub (PConst sel_55) (PConst 1))) (PConst 0))) ; selfact sel_55
(assert (eqP (PMul (PConst sel_56) (PSub (PConst sel_56) (PConst 1))) (PConst 0))) ; selfact sel_56
(assert (eqP (PMul (PConst sel_57) (PSub (PConst sel_57) (PConst 1))) (PConst 0))) ; selfact sel_57
(assert (eqP (PMul (PConst sel_58) (PSub (PConst sel_58) (PConst 1))) (PConst 0))) ; selfact sel_58
(assert (eqP (PMul (PConst sel_59) (PSub (PConst sel_59) (PConst 1))) (PConst 0))) ; selfact sel_59
(assert (eqP (PMul (PConst sel_60) (PSub (PConst sel_60) (PConst 1))) (PConst 0))) ; selfact sel_60
(check-sat)
(exit)
