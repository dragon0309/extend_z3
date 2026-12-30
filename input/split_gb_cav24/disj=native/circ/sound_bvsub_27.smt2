; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_27.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 29/29/29/29 disj 0/0/0/0 neg 1/0/1/0 other 56/0/56/0; selectors 54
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
(declare-fun fresh_pf26_sub_bit26 () Int)
(declare-fun b () (_ BitVec 27))
(declare-fun a () (_ BitVec 27))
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
(declare-fun fresh_pf27_sub_bit27 () Int)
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
(define-fun let0 () Int fresh_pf26_sub_bit26)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 27) b)
(define-fun let5 () (_ BitVec 27) a)
(define-fun let6 () (_ BitVec 27) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 26 26) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf25_sub_bit25)
(define-fun let12 () (_ BitVec 1) ((_ extract 25 25) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf24_sub_bit24)
(define-fun let17 () (_ BitVec 1) ((_ extract 24 24) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf23_sub_bit23)
(define-fun let22 () (_ BitVec 1) ((_ extract 23 23) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf22_sub_bit22)
(define-fun let27 () (_ BitVec 1) ((_ extract 22 22) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf21_sub_bit21)
(define-fun let32 () (_ BitVec 1) ((_ extract 21 21) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf20_sub_bit20)
(define-fun let37 () (_ BitVec 1) ((_ extract 20 20) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf19_sub_bit19)
(define-fun let42 () (_ BitVec 1) ((_ extract 19 19) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf18_sub_bit18)
(define-fun let47 () (_ BitVec 1) ((_ extract 18 18) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf17_sub_bit17)
(define-fun let52 () (_ BitVec 1) ((_ extract 17 17) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf16_sub_bit16)
(define-fun let57 () (_ BitVec 1) ((_ extract 16 16) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf15_sub_bit15)
(define-fun let62 () (_ BitVec 1) ((_ extract 15 15) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf14_sub_bit14)
(define-fun let67 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf13_sub_bit13)
(define-fun let72 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf12_sub_bit12)
(define-fun let77 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int fresh_pf11_sub_bit11)
(define-fun let82 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int fresh_pf10_sub_bit10)
(define-fun let87 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let2 let1))
(define-fun let90 () Bool (= (mod (- let89 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf9_sub_bit9)
(define-fun let92 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let2 let1))
(define-fun let95 () Bool (= (mod (- let94 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int fresh_pf8_sub_bit8)
(define-fun let97 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int fresh_pf7_sub_bit7)
(define-fun let102 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Bool (= (mod (- let104 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int fresh_pf6_sub_bit6)
(define-fun let107 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Bool (= (mod (- let109 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int fresh_pf5_sub_bit5)
(define-fun let112 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Bool (= (mod (- let114 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int fresh_pf4_sub_bit4)
(define-fun let117 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let2 let1))
(define-fun let120 () Bool (= (mod (- let119 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int fresh_pf3_sub_bit3)
(define-fun let122 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let2 let1))
(define-fun let125 () Bool (= (mod (- let124 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int fresh_pf2_sub_bit2)
(define-fun let127 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let2 let1))
(define-fun let130 () Bool (= (mod (- let129 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int fresh_pf1_sub_bit1)
(define-fun let132 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let2 let1))
(define-fun let135 () Bool (= (mod (- let134 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int fresh_pf0_sub_bit0)
(define-fun let137 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let138 () Bool (= let137 let3))
(define-fun let139 () Int (ite let138 let2 let1))
(define-fun let140 () Bool (= (mod (- let139 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Bool (and let140 let135 let130 let125 let120 let115 let110 let105 let100 let95 let90 let85 let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let142 () Int 134217728)
(define-fun let143 () Int 67108864)
(define-fun let144 () (_ BitVec 1) ((_ extract 26 26) let4))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let143 let1))
(define-fun let147 () Int 33554432)
(define-fun let148 () (_ BitVec 1) ((_ extract 25 25) let4))
(define-fun let149 () Bool (= let148 let3))
(define-fun let150 () Int (ite let149 let147 let1))
(define-fun let151 () Int 16777216)
(define-fun let152 () (_ BitVec 1) ((_ extract 24 24) let4))
(define-fun let153 () Bool (= let152 let3))
(define-fun let154 () Int (ite let153 let151 let1))
(define-fun let155 () Int 8388608)
(define-fun let156 () (_ BitVec 1) ((_ extract 23 23) let4))
(define-fun let157 () Bool (= let156 let3))
(define-fun let158 () Int (ite let157 let155 let1))
(define-fun let159 () Int 4194304)
(define-fun let160 () (_ BitVec 1) ((_ extract 22 22) let4))
(define-fun let161 () Bool (= let160 let3))
(define-fun let162 () Int (ite let161 let159 let1))
(define-fun let163 () Int 2097152)
(define-fun let164 () (_ BitVec 1) ((_ extract 21 21) let4))
(define-fun let165 () Bool (= let164 let3))
(define-fun let166 () Int (ite let165 let163 let1))
(define-fun let167 () Int 1048576)
(define-fun let168 () (_ BitVec 1) ((_ extract 20 20) let4))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let167 let1))
(define-fun let171 () Int 524288)
(define-fun let172 () (_ BitVec 1) ((_ extract 19 19) let4))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let171 let1))
(define-fun let175 () Int 262144)
(define-fun let176 () (_ BitVec 1) ((_ extract 18 18) let4))
(define-fun let177 () Bool (= let176 let3))
(define-fun let178 () Int (ite let177 let175 let1))
(define-fun let179 () Int 131072)
(define-fun let180 () (_ BitVec 1) ((_ extract 17 17) let4))
(define-fun let181 () Bool (= let180 let3))
(define-fun let182 () Int (ite let181 let179 let1))
(define-fun let183 () Int 65536)
(define-fun let184 () (_ BitVec 1) ((_ extract 16 16) let4))
(define-fun let185 () Bool (= let184 let3))
(define-fun let186 () Int (ite let185 let183 let1))
(define-fun let187 () Int 32768)
(define-fun let188 () (_ BitVec 1) ((_ extract 15 15) let4))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let187 let1))
(define-fun let191 () Int 16384)
(define-fun let192 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let193 () Bool (= let192 let3))
(define-fun let194 () Int (ite let193 let191 let1))
(define-fun let195 () Int 8192)
(define-fun let196 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let197 () Bool (= let196 let3))
(define-fun let198 () Int (ite let197 let195 let1))
(define-fun let199 () Int 4096)
(define-fun let200 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let201 () Bool (= let200 let3))
(define-fun let202 () Int (ite let201 let199 let1))
(define-fun let203 () Int 2048)
(define-fun let204 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let205 () Bool (= let204 let3))
(define-fun let206 () Int (ite let205 let203 let1))
(define-fun let207 () Int 1024)
(define-fun let208 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let209 () Bool (= let208 let3))
(define-fun let210 () Int (ite let209 let207 let1))
(define-fun let211 () Int 512)
(define-fun let212 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let213 () Bool (= let212 let3))
(define-fun let214 () Int (ite let213 let211 let1))
(define-fun let215 () Int 256)
(define-fun let216 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let217 () Bool (= let216 let3))
(define-fun let218 () Int (ite let217 let215 let1))
(define-fun let219 () Int 128)
(define-fun let220 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let221 () Bool (= let220 let3))
(define-fun let222 () Int (ite let221 let219 let1))
(define-fun let223 () Int 64)
(define-fun let224 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let225 () Bool (= let224 let3))
(define-fun let226 () Int (ite let225 let223 let1))
(define-fun let227 () Int 32)
(define-fun let228 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let229 () Bool (= let228 let3))
(define-fun let230 () Int (ite let229 let227 let1))
(define-fun let231 () Int 16)
(define-fun let232 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let233 () Bool (= let232 let3))
(define-fun let234 () Int (ite let233 let231 let1))
(define-fun let235 () Int 8)
(define-fun let236 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let237 () Bool (= let236 let3))
(define-fun let238 () Int (ite let237 let235 let1))
(define-fun let239 () Int 4)
(define-fun let240 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let241 () Bool (= let240 let3))
(define-fun let242 () Int (ite let241 let239 let1))
(define-fun let243 () Int 2)
(define-fun let244 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let245 () Bool (= let244 let3))
(define-fun let246 () Int (ite let245 let243 let1))
(define-fun let247 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let248 () Bool (= let247 let3))
(define-fun let249 () Int (ite let248 let2 let1))
(define-fun let250 () Int (+ let249 let246 let242 let238 let234 let230 let226 let222 let218 let214 let210 let206 let202 let198 let194 let190 let186 let182 let178 let174 let170 let166 let162 let158 let154 let150 let146))
(define-fun let251 () Int (- let250))
(define-fun let252 () (_ BitVec 1) ((_ extract 26 26) let5))
(define-fun let253 () Bool (= let252 let3))
(define-fun let254 () Int (ite let253 let143 let1))
(define-fun let255 () (_ BitVec 1) ((_ extract 25 25) let5))
(define-fun let256 () Bool (= let255 let3))
(define-fun let257 () Int (ite let256 let147 let1))
(define-fun let258 () (_ BitVec 1) ((_ extract 24 24) let5))
(define-fun let259 () Bool (= let258 let3))
(define-fun let260 () Int (ite let259 let151 let1))
(define-fun let261 () (_ BitVec 1) ((_ extract 23 23) let5))
(define-fun let262 () Bool (= let261 let3))
(define-fun let263 () Int (ite let262 let155 let1))
(define-fun let264 () (_ BitVec 1) ((_ extract 22 22) let5))
(define-fun let265 () Bool (= let264 let3))
(define-fun let266 () Int (ite let265 let159 let1))
(define-fun let267 () (_ BitVec 1) ((_ extract 21 21) let5))
(define-fun let268 () Bool (= let267 let3))
(define-fun let269 () Int (ite let268 let163 let1))
(define-fun let270 () (_ BitVec 1) ((_ extract 20 20) let5))
(define-fun let271 () Bool (= let270 let3))
(define-fun let272 () Int (ite let271 let167 let1))
(define-fun let273 () (_ BitVec 1) ((_ extract 19 19) let5))
(define-fun let274 () Bool (= let273 let3))
(define-fun let275 () Int (ite let274 let171 let1))
(define-fun let276 () (_ BitVec 1) ((_ extract 18 18) let5))
(define-fun let277 () Bool (= let276 let3))
(define-fun let278 () Int (ite let277 let175 let1))
(define-fun let279 () (_ BitVec 1) ((_ extract 17 17) let5))
(define-fun let280 () Bool (= let279 let3))
(define-fun let281 () Int (ite let280 let179 let1))
(define-fun let282 () (_ BitVec 1) ((_ extract 16 16) let5))
(define-fun let283 () Bool (= let282 let3))
(define-fun let284 () Int (ite let283 let183 let1))
(define-fun let285 () (_ BitVec 1) ((_ extract 15 15) let5))
(define-fun let286 () Bool (= let285 let3))
(define-fun let287 () Int (ite let286 let187 let1))
(define-fun let288 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let289 () Bool (= let288 let3))
(define-fun let290 () Int (ite let289 let191 let1))
(define-fun let291 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let292 () Bool (= let291 let3))
(define-fun let293 () Int (ite let292 let195 let1))
(define-fun let294 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let295 () Bool (= let294 let3))
(define-fun let296 () Int (ite let295 let199 let1))
(define-fun let297 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let298 () Bool (= let297 let3))
(define-fun let299 () Int (ite let298 let203 let1))
(define-fun let300 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let301 () Bool (= let300 let3))
(define-fun let302 () Int (ite let301 let207 let1))
(define-fun let303 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let304 () Bool (= let303 let3))
(define-fun let305 () Int (ite let304 let211 let1))
(define-fun let306 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let307 () Bool (= let306 let3))
(define-fun let308 () Int (ite let307 let215 let1))
(define-fun let309 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let310 () Bool (= let309 let3))
(define-fun let311 () Int (ite let310 let219 let1))
(define-fun let312 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let313 () Bool (= let312 let3))
(define-fun let314 () Int (ite let313 let223 let1))
(define-fun let315 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let316 () Bool (= let315 let3))
(define-fun let317 () Int (ite let316 let227 let1))
(define-fun let318 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let319 () Bool (= let318 let3))
(define-fun let320 () Int (ite let319 let231 let1))
(define-fun let321 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let322 () Bool (= let321 let3))
(define-fun let323 () Int (ite let322 let235 let1))
(define-fun let324 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let325 () Bool (= let324 let3))
(define-fun let326 () Int (ite let325 let239 let1))
(define-fun let327 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let328 () Bool (= let327 let3))
(define-fun let329 () Int (ite let328 let243 let1))
(define-fun let330 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let331 () Bool (= let330 let3))
(define-fun let332 () Int (ite let331 let2 let1))
(define-fun let333 () Int (+ let332 let329 let326 let323 let320 let317 let314 let311 let308 let305 let302 let299 let296 let293 let290 let287 let284 let281 let278 let275 let272 let269 let266 let263 let260 let257 let254))
(define-fun let334 () Int (+ let333 let251 let142))
(define-fun let335 () Int fresh_pf27_sub_bit27)
(define-fun let336 () Int (* let335 let142))
(define-fun let337 () Int (* let0 let143))
(define-fun let338 () Int (* let11 let147))
(define-fun let339 () Int (* let16 let151))
(define-fun let340 () Int (* let21 let155))
(define-fun let341 () Int (* let26 let159))
(define-fun let342 () Int (* let31 let163))
(define-fun let343 () Int (* let36 let167))
(define-fun let344 () Int (* let41 let171))
(define-fun let345 () Int (* let46 let175))
(define-fun let346 () Int (* let51 let179))
(define-fun let347 () Int (* let56 let183))
(define-fun let348 () Int (* let61 let187))
(define-fun let349 () Int (* let66 let191))
(define-fun let350 () Int (* let71 let195))
(define-fun let351 () Int (* let76 let199))
(define-fun let352 () Int (* let81 let203))
(define-fun let353 () Int (* let86 let207))
(define-fun let354 () Int (* let91 let211))
(define-fun let355 () Int (* let96 let215))
(define-fun let356 () Int (* let101 let219))
(define-fun let357 () Int (* let106 let223))
(define-fun let358 () Int (* let111 let227))
(define-fun let359 () Int (* let116 let231))
(define-fun let360 () Int (* let121 let235))
(define-fun let361 () Int (* let126 let239))
(define-fun let362 () Int (* let131 let243))
(define-fun let363 () Int (+ let136 let362 let361 let360 let359 let358 let357 let356 let355 let354 let353 let352 let351 let350 let349 let348 let347 let346 let345 let344 let343 let342 let341 let340 let339 let338 let337 let336))
(define-fun let364 () Bool (= (mod (- let363 let334) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Int (* let335 let335))
(define-fun let366 () Bool (= (mod (- let365 let335) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let367 () Int (* let0 let0))
(define-fun let368 () Bool (= (mod (- let367 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let369 () Int (* let11 let11))
(define-fun let370 () Bool (= (mod (- let369 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let371 () Int (* let16 let16))
(define-fun let372 () Bool (= (mod (- let371 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let373 () Int (* let21 let21))
(define-fun let374 () Bool (= (mod (- let373 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let375 () Int (* let26 let26))
(define-fun let376 () Bool (= (mod (- let375 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let377 () Int (* let31 let31))
(define-fun let378 () Bool (= (mod (- let377 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let379 () Int (* let36 let36))
(define-fun let380 () Bool (= (mod (- let379 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let381 () Int (* let41 let41))
(define-fun let382 () Bool (= (mod (- let381 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let383 () Int (* let46 let46))
(define-fun let384 () Bool (= (mod (- let383 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let385 () Int (* let51 let51))
(define-fun let386 () Bool (= (mod (- let385 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let387 () Int (* let56 let56))
(define-fun let388 () Bool (= (mod (- let387 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let389 () Int (* let61 let61))
(define-fun let390 () Bool (= (mod (- let389 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let391 () Int (* let66 let66))
(define-fun let392 () Bool (= (mod (- let391 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let393 () Int (* let71 let71))
(define-fun let394 () Bool (= (mod (- let393 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let395 () Int (* let76 let76))
(define-fun let396 () Bool (= (mod (- let395 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let397 () Int (* let81 let81))
(define-fun let398 () Bool (= (mod (- let397 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let399 () Int (* let86 let86))
(define-fun let400 () Bool (= (mod (- let399 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let401 () Int (* let91 let91))
(define-fun let402 () Bool (= (mod (- let401 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let403 () Int (* let96 let96))
(define-fun let404 () Bool (= (mod (- let403 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let405 () Int (* let101 let101))
(define-fun let406 () Bool (= (mod (- let405 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let407 () Int (* let106 let106))
(define-fun let408 () Bool (= (mod (- let407 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let409 () Int (* let111 let111))
(define-fun let410 () Bool (= (mod (- let409 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let411 () Int (* let116 let116))
(define-fun let412 () Bool (= (mod (- let411 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let413 () Int (* let121 let121))
(define-fun let414 () Bool (= (mod (- let413 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let415 () Int (* let126 let126))
(define-fun let416 () Bool (= (mod (- let415 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let417 () Int (* let131 let131))
(define-fun let418 () Bool (= (mod (- let417 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let419 () Int (* let136 let136))
(define-fun let420 () Bool (= (mod (- let419 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let421 () Bool (and let420 let418 let416 let414 let412 let410 let408 let406 let404 let402 let400 let398 let396 let394 let392 let390 let388 let386 let384 let382 let380 let378 let376 let374 let372 let370 let368 let366 let364))
(define-fun let422 () Bool (=> let421 let141))
(define-fun let423 () Bool (not let422))
(define-fun let136!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let419!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let417!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let415!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let413!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let411!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let409!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let407!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let405!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let403!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let401!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let399!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let397!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let395!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let393!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let391!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let389!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf16_sub_bit16))
(define-fun let387!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf17_sub_bit17))
(define-fun let385!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf18_sub_bit18))
(define-fun let383!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf19_sub_bit19))
(define-fun let381!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf20_sub_bit20))
(define-fun let379!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf21_sub_bit21))
(define-fun let377!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf22_sub_bit22))
(define-fun let375!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf23_sub_bit23))
(define-fun let373!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf24_sub_bit24))
(define-fun let371!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf25_sub_bit25))
(define-fun let369!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf26_sub_bit26))
(define-fun let367!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let335!p () (Poly Int) (PConst fresh_pf27_sub_bit27))
(define-fun let365!p () (Poly Int) (PMul let335!p let335!p))
(define-fun let243!p () (Poly Int) (PConst 2))
(define-fun let362!p () (Poly Int) (PMul let131!p let243!p))
(define-fun let239!p () (Poly Int) (PConst 4))
(define-fun let361!p () (Poly Int) (PMul let126!p let239!p))
(define-fun let235!p () (Poly Int) (PConst 8))
(define-fun let360!p () (Poly Int) (PMul let121!p let235!p))
(define-fun let231!p () (Poly Int) (PConst 16))
(define-fun let359!p () (Poly Int) (PMul let116!p let231!p))
(define-fun let227!p () (Poly Int) (PConst 32))
(define-fun let358!p () (Poly Int) (PMul let111!p let227!p))
(define-fun let223!p () (Poly Int) (PConst 64))
(define-fun let357!p () (Poly Int) (PMul let106!p let223!p))
(define-fun let219!p () (Poly Int) (PConst 128))
(define-fun let356!p () (Poly Int) (PMul let101!p let219!p))
(define-fun let215!p () (Poly Int) (PConst 256))
(define-fun let355!p () (Poly Int) (PMul let96!p let215!p))
(define-fun let211!p () (Poly Int) (PConst 512))
(define-fun let354!p () (Poly Int) (PMul let91!p let211!p))
(define-fun let207!p () (Poly Int) (PConst 1024))
(define-fun let353!p () (Poly Int) (PMul let86!p let207!p))
(define-fun let203!p () (Poly Int) (PConst 2048))
(define-fun let352!p () (Poly Int) (PMul let81!p let203!p))
(define-fun let199!p () (Poly Int) (PConst 4096))
(define-fun let351!p () (Poly Int) (PMul let76!p let199!p))
(define-fun let195!p () (Poly Int) (PConst 8192))
(define-fun let350!p () (Poly Int) (PMul let71!p let195!p))
(define-fun let191!p () (Poly Int) (PConst 16384))
(define-fun let349!p () (Poly Int) (PMul let66!p let191!p))
(define-fun let187!p () (Poly Int) (PConst 32768))
(define-fun let348!p () (Poly Int) (PMul let61!p let187!p))
(define-fun let183!p () (Poly Int) (PConst 65536))
(define-fun let347!p () (Poly Int) (PMul let56!p let183!p))
(define-fun let179!p () (Poly Int) (PConst 131072))
(define-fun let346!p () (Poly Int) (PMul let51!p let179!p))
(define-fun let175!p () (Poly Int) (PConst 262144))
(define-fun let345!p () (Poly Int) (PMul let46!p let175!p))
(define-fun let171!p () (Poly Int) (PConst 524288))
(define-fun let344!p () (Poly Int) (PMul let41!p let171!p))
(define-fun let167!p () (Poly Int) (PConst 1048576))
(define-fun let343!p () (Poly Int) (PMul let36!p let167!p))
(define-fun let163!p () (Poly Int) (PConst 2097152))
(define-fun let342!p () (Poly Int) (PMul let31!p let163!p))
(define-fun let159!p () (Poly Int) (PConst 4194304))
(define-fun let341!p () (Poly Int) (PMul let26!p let159!p))
(define-fun let155!p () (Poly Int) (PConst 8388608))
(define-fun let340!p () (Poly Int) (PMul let21!p let155!p))
(define-fun let151!p () (Poly Int) (PConst 16777216))
(define-fun let339!p () (Poly Int) (PMul let16!p let151!p))
(define-fun let147!p () (Poly Int) (PConst 33554432))
(define-fun let338!p () (Poly Int) (PMul let11!p let147!p))
(define-fun let143!p () (Poly Int) (PConst 67108864))
(define-fun let337!p () (Poly Int) (PMul let0!p let143!p))
(define-fun let142!p () (Poly Int) (PConst 134217728))
(define-fun let336!p () (Poly Int) (PMul let335!p let142!p))
(define-fun let363!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let136!p let362!p) let361!p) let360!p) let359!p) let358!p) let357!p) let356!p) let355!p) let354!p) let353!p) let352!p) let351!p) let350!p) let349!p) let348!p) let347!p) let346!p) let345!p) let344!p) let343!p) let342!p) let341!p) let340!p) let339!p) let338!p) let337!p) let336!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let332!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let329!p () (Poly Int) (PAdd (PMul (PConst sel_2) let243!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let326!p () (Poly Int) (PAdd (PMul (PConst sel_3) let239!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let323!p () (Poly Int) (PAdd (PMul (PConst sel_4) let235!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let320!p () (Poly Int) (PAdd (PMul (PConst sel_5) let231!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let317!p () (Poly Int) (PAdd (PMul (PConst sel_6) let227!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let314!p () (Poly Int) (PAdd (PMul (PConst sel_7) let223!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let311!p () (Poly Int) (PAdd (PMul (PConst sel_8) let219!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let308!p () (Poly Int) (PAdd (PMul (PConst sel_9) let215!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let305!p () (Poly Int) (PAdd (PMul (PConst sel_10) let211!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let302!p () (Poly Int) (PAdd (PMul (PConst sel_11) let207!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let299!p () (Poly Int) (PAdd (PMul (PConst sel_12) let203!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let296!p () (Poly Int) (PAdd (PMul (PConst sel_13) let199!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let293!p () (Poly Int) (PAdd (PMul (PConst sel_14) let195!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let290!p () (Poly Int) (PAdd (PMul (PConst sel_15) let191!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let287!p () (Poly Int) (PAdd (PMul (PConst sel_16) let187!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let284!p () (Poly Int) (PAdd (PMul (PConst sel_17) let183!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let281!p () (Poly Int) (PAdd (PMul (PConst sel_18) let179!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let278!p () (Poly Int) (PAdd (PMul (PConst sel_19) let175!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let275!p () (Poly Int) (PAdd (PMul (PConst sel_20) let171!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let272!p () (Poly Int) (PAdd (PMul (PConst sel_21) let167!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let269!p () (Poly Int) (PAdd (PMul (PConst sel_22) let163!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let266!p () (Poly Int) (PAdd (PMul (PConst sel_23) let159!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let263!p () (Poly Int) (PAdd (PMul (PConst sel_24) let155!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let260!p () (Poly Int) (PAdd (PMul (PConst sel_25) let151!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let257!p () (Poly Int) (PAdd (PMul (PConst sel_26) let147!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let254!p () (Poly Int) (PAdd (PMul (PConst sel_27) let143!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let333!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let332!p let329!p) let326!p) let323!p) let320!p) let317!p) let314!p) let311!p) let308!p) let305!p) let302!p) let299!p) let296!p) let293!p) let290!p) let287!p) let284!p) let281!p) let278!p) let275!p) let272!p) let269!p) let266!p) let263!p) let260!p) let257!p) let254!p))
(define-fun let249!p () (Poly Int) (PAdd (PMul (PConst sel_28) let2!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let246!p () (Poly Int) (PAdd (PMul (PConst sel_29) let243!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let242!p () (Poly Int) (PAdd (PMul (PConst sel_30) let239!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let238!p () (Poly Int) (PAdd (PMul (PConst sel_31) let235!p) (PMul (PSub (PConst 1) (PConst sel_31)) let1!p)))
(define-fun let234!p () (Poly Int) (PAdd (PMul (PConst sel_32) let231!p) (PMul (PSub (PConst 1) (PConst sel_32)) let1!p)))
(define-fun let230!p () (Poly Int) (PAdd (PMul (PConst sel_33) let227!p) (PMul (PSub (PConst 1) (PConst sel_33)) let1!p)))
(define-fun let226!p () (Poly Int) (PAdd (PMul (PConst sel_34) let223!p) (PMul (PSub (PConst 1) (PConst sel_34)) let1!p)))
(define-fun let222!p () (Poly Int) (PAdd (PMul (PConst sel_35) let219!p) (PMul (PSub (PConst 1) (PConst sel_35)) let1!p)))
(define-fun let218!p () (Poly Int) (PAdd (PMul (PConst sel_36) let215!p) (PMul (PSub (PConst 1) (PConst sel_36)) let1!p)))
(define-fun let214!p () (Poly Int) (PAdd (PMul (PConst sel_37) let211!p) (PMul (PSub (PConst 1) (PConst sel_37)) let1!p)))
(define-fun let210!p () (Poly Int) (PAdd (PMul (PConst sel_38) let207!p) (PMul (PSub (PConst 1) (PConst sel_38)) let1!p)))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_39) let203!p) (PMul (PSub (PConst 1) (PConst sel_39)) let1!p)))
(define-fun let202!p () (Poly Int) (PAdd (PMul (PConst sel_40) let199!p) (PMul (PSub (PConst 1) (PConst sel_40)) let1!p)))
(define-fun let198!p () (Poly Int) (PAdd (PMul (PConst sel_41) let195!p) (PMul (PSub (PConst 1) (PConst sel_41)) let1!p)))
(define-fun let194!p () (Poly Int) (PAdd (PMul (PConst sel_42) let191!p) (PMul (PSub (PConst 1) (PConst sel_42)) let1!p)))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_43) let187!p) (PMul (PSub (PConst 1) (PConst sel_43)) let1!p)))
(define-fun let186!p () (Poly Int) (PAdd (PMul (PConst sel_44) let183!p) (PMul (PSub (PConst 1) (PConst sel_44)) let1!p)))
(define-fun let182!p () (Poly Int) (PAdd (PMul (PConst sel_45) let179!p) (PMul (PSub (PConst 1) (PConst sel_45)) let1!p)))
(define-fun let178!p () (Poly Int) (PAdd (PMul (PConst sel_46) let175!p) (PMul (PSub (PConst 1) (PConst sel_46)) let1!p)))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_47) let171!p) (PMul (PSub (PConst 1) (PConst sel_47)) let1!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_48) let167!p) (PMul (PSub (PConst 1) (PConst sel_48)) let1!p)))
(define-fun let166!p () (Poly Int) (PAdd (PMul (PConst sel_49) let163!p) (PMul (PSub (PConst 1) (PConst sel_49)) let1!p)))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_50) let159!p) (PMul (PSub (PConst 1) (PConst sel_50)) let1!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_51) let155!p) (PMul (PSub (PConst 1) (PConst sel_51)) let1!p)))
(define-fun let154!p () (Poly Int) (PAdd (PMul (PConst sel_52) let151!p) (PMul (PSub (PConst 1) (PConst sel_52)) let1!p)))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_53) let147!p) (PMul (PSub (PConst 1) (PConst sel_53)) let1!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_54) let143!p) (PMul (PSub (PConst 1) (PConst sel_54)) let1!p)))
(define-fun let250!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let249!p let246!p) let242!p) let238!p) let234!p) let230!p) let226!p) let222!p) let218!p) let214!p) let210!p) let206!p) let202!p) let198!p) let194!p) let190!p) let186!p) let182!p) let178!p) let174!p) let170!p) let166!p) let162!p) let158!p) let154!p) let150!p) let146!p))
(define-fun let251!p () (Poly Int) (PNeg let250!p))
(define-fun let334!p () (Poly Int) (PAdd (PAdd let333!p let251!p) let142!p))
; native part
(assert (>= fresh_pf26_sub_bit26 0)) ; native 0
(assert (< fresh_pf26_sub_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf25_sub_bit25 0)) ; native 2
(assert (< fresh_pf25_sub_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf24_sub_bit24 0)) ; native 4
(assert (< fresh_pf24_sub_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf23_sub_bit23 0)) ; native 6
(assert (< fresh_pf23_sub_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf22_sub_bit22 0)) ; native 8
(assert (< fresh_pf22_sub_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf21_sub_bit21 0)) ; native 10
(assert (< fresh_pf21_sub_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf20_sub_bit20 0)) ; native 12
(assert (< fresh_pf20_sub_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf19_sub_bit19 0)) ; native 14
(assert (< fresh_pf19_sub_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf18_sub_bit18 0)) ; native 16
(assert (< fresh_pf18_sub_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf17_sub_bit17 0)) ; native 18
(assert (< fresh_pf17_sub_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf16_sub_bit16 0)) ; native 20
(assert (< fresh_pf16_sub_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf15_sub_bit15 0)) ; native 22
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf14_sub_bit14 0)) ; native 24
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf13_sub_bit13 0)) ; native 26
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf12_sub_bit12 0)) ; native 28
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf11_sub_bit11 0)) ; native 30
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf10_sub_bit10 0)) ; native 32
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf9_sub_bit9 0)) ; native 34
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf8_sub_bit8 0)) ; native 36
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf7_sub_bit7 0)) ; native 38
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf6_sub_bit6 0)) ; native 40
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf5_sub_bit5 0)) ; native 42
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf4_sub_bit4 0)) ; native 44
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf3_sub_bit3 0)) ; native 46
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf2_sub_bit2 0)) ; native 48
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf1_sub_bit1 0)) ; native 50
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf0_sub_bit0 0)) ; native 52
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf27_sub_bit27 0)) ; native 54
(assert (< fresh_pf27_sub_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let420) ; native 56
(assert let418) ; native 57
(assert let416) ; native 58
(assert let414) ; native 59
(assert let412) ; native 60
(assert let410) ; native 61
(assert let408) ; native 62
(assert let406) ; native 63
(assert let404) ; native 64
(assert let402) ; native 65
(assert let400) ; native 66
(assert let398) ; native 67
(assert let396) ; native 68
(assert let394) ; native 69
(assert let392) ; native 70
(assert let390) ; native 71
(assert let388) ; native 72
(assert let386) ; native 73
(assert let384) ; native 74
(assert let382) ; native 75
(assert let380) ; native 76
(assert let378) ; native 77
(assert let376) ; native 78
(assert let374) ; native 79
(assert let372) ; native 80
(assert let370) ; native 81
(assert let368) ; native 82
(assert let366) ; native 83
(assert let364) ; native 84
(assert (not let141)) ; native 85
; selector definitions
(assert (= sel_1 (ite let331 1 0))) ; def sel_1
(assert (= sel_2 (ite let328 1 0))) ; def sel_2
(assert (= sel_3 (ite let325 1 0))) ; def sel_3
(assert (= sel_4 (ite let322 1 0))) ; def sel_4
(assert (= sel_5 (ite let319 1 0))) ; def sel_5
(assert (= sel_6 (ite let316 1 0))) ; def sel_6
(assert (= sel_7 (ite let313 1 0))) ; def sel_7
(assert (= sel_8 (ite let310 1 0))) ; def sel_8
(assert (= sel_9 (ite let307 1 0))) ; def sel_9
(assert (= sel_10 (ite let304 1 0))) ; def sel_10
(assert (= sel_11 (ite let301 1 0))) ; def sel_11
(assert (= sel_12 (ite let298 1 0))) ; def sel_12
(assert (= sel_13 (ite let295 1 0))) ; def sel_13
(assert (= sel_14 (ite let292 1 0))) ; def sel_14
(assert (= sel_15 (ite let289 1 0))) ; def sel_15
(assert (= sel_16 (ite let286 1 0))) ; def sel_16
(assert (= sel_17 (ite let283 1 0))) ; def sel_17
(assert (= sel_18 (ite let280 1 0))) ; def sel_18
(assert (= sel_19 (ite let277 1 0))) ; def sel_19
(assert (= sel_20 (ite let274 1 0))) ; def sel_20
(assert (= sel_21 (ite let271 1 0))) ; def sel_21
(assert (= sel_22 (ite let268 1 0))) ; def sel_22
(assert (= sel_23 (ite let265 1 0))) ; def sel_23
(assert (= sel_24 (ite let262 1 0))) ; def sel_24
(assert (= sel_25 (ite let259 1 0))) ; def sel_25
(assert (= sel_26 (ite let256 1 0))) ; def sel_26
(assert (= sel_27 (ite let253 1 0))) ; def sel_27
(assert (= sel_28 (ite let248 1 0))) ; def sel_28
(assert (= sel_29 (ite let245 1 0))) ; def sel_29
(assert (= sel_30 (ite let241 1 0))) ; def sel_30
(assert (= sel_31 (ite let237 1 0))) ; def sel_31
(assert (= sel_32 (ite let233 1 0))) ; def sel_32
(assert (= sel_33 (ite let229 1 0))) ; def sel_33
(assert (= sel_34 (ite let225 1 0))) ; def sel_34
(assert (= sel_35 (ite let221 1 0))) ; def sel_35
(assert (= sel_36 (ite let217 1 0))) ; def sel_36
(assert (= sel_37 (ite let213 1 0))) ; def sel_37
(assert (= sel_38 (ite let209 1 0))) ; def sel_38
(assert (= sel_39 (ite let205 1 0))) ; def sel_39
(assert (= sel_40 (ite let201 1 0))) ; def sel_40
(assert (= sel_41 (ite let197 1 0))) ; def sel_41
(assert (= sel_42 (ite let193 1 0))) ; def sel_42
(assert (= sel_43 (ite let189 1 0))) ; def sel_43
(assert (= sel_44 (ite let185 1 0))) ; def sel_44
(assert (= sel_45 (ite let181 1 0))) ; def sel_45
(assert (= sel_46 (ite let177 1 0))) ; def sel_46
(assert (= sel_47 (ite let173 1 0))) ; def sel_47
(assert (= sel_48 (ite let169 1 0))) ; def sel_48
(assert (= sel_49 (ite let165 1 0))) ; def sel_49
(assert (= sel_50 (ite let161 1 0))) ; def sel_50
(assert (= sel_51 (ite let157 1 0))) ; def sel_51
(assert (= sel_52 (ite let153 1 0))) ; def sel_52
(assert (= sel_53 (ite let149 1 0))) ; def sel_53
(assert (= sel_54 (ite let145 1 0))) ; def sel_54
; algebraic part
(assert (eqmodP1 let419!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let417!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let415!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let413!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let411!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let409!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let407!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let405!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let403!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let401!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let399!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let397!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let395!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let393!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let391!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let389!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let387!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let385!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let383!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let381!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let379!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let377!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let375!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let373!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let371!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let369!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let367!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let365!p let335!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let363!p let334!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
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
(check-sat)
(exit)
