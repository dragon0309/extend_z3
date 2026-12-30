; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_18.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 144/0/144/0; selectors 0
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
(declare-fun a_def_2_bit17 () Int)
(declare-fun b_def_2_bit17 () Int)
(declare-fun a_def_2_bit16 () Int)
(declare-fun b_def_2_bit16 () Int)
(declare-fun a_def_2_bit15 () Int)
(declare-fun b_def_2_bit15 () Int)
(declare-fun a_def_2_bit14 () Int)
(declare-fun b_def_2_bit14 () Int)
(declare-fun a_def_2_bit13 () Int)
(declare-fun b_def_2_bit13 () Int)
(declare-fun a_def_2_bit12 () Int)
(declare-fun b_def_2_bit12 () Int)
(declare-fun a_def_2_bit11 () Int)
(declare-fun b_def_2_bit11 () Int)
(declare-fun a_def_2_bit10 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit17 () Int)
(declare-fun b_def_1_bit17 () Int)
(declare-fun a_def_1_bit16 () Int)
(declare-fun b_def_1_bit16 () Int)
(declare-fun a_def_1_bit15 () Int)
(declare-fun b_def_1_bit15 () Int)
(declare-fun a_def_1_bit14 () Int)
(declare-fun b_def_1_bit14 () Int)
(declare-fun a_def_1_bit13 () Int)
(declare-fun b_def_1_bit13 () Int)
(declare-fun a_def_1_bit12 () Int)
(declare-fun b_def_1_bit12 () Int)
(declare-fun a_def_1_bit11 () Int)
(declare-fun b_def_1_bit11 () Int)
(declare-fun a_def_1_bit10 () Int)
(declare-fun b_def_1_bit10 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 131072)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit17)
(define-fun let3 () Int b_def_2_bit17)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 65536)
(define-fun let9 () Int a_def_2_bit16)
(define-fun let10 () Int b_def_2_bit16)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 32768)
(define-fun let16 () Int a_def_2_bit15)
(define-fun let17 () Int b_def_2_bit15)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 16384)
(define-fun let23 () Int a_def_2_bit14)
(define-fun let24 () Int b_def_2_bit14)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 8192)
(define-fun let30 () Int a_def_2_bit13)
(define-fun let31 () Int b_def_2_bit13)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 4096)
(define-fun let37 () Int a_def_2_bit12)
(define-fun let38 () Int b_def_2_bit12)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 2048)
(define-fun let44 () Int a_def_2_bit11)
(define-fun let45 () Int b_def_2_bit11)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 1024)
(define-fun let51 () Int a_def_2_bit10)
(define-fun let52 () Int b_def_2_bit10)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 512)
(define-fun let58 () Int a_def_2_bit9)
(define-fun let59 () Int b_def_2_bit9)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 256)
(define-fun let65 () Int a_def_2_bit8)
(define-fun let66 () Int b_def_2_bit8)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int 128)
(define-fun let72 () Int a_def_2_bit7)
(define-fun let73 () Int b_def_2_bit7)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Int 64)
(define-fun let79 () Int a_def_2_bit6)
(define-fun let80 () Int b_def_2_bit6)
(define-fun let81 () Int (* let80 let79 let1))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let80 let79 let82))
(define-fun let84 () Int (* let83 let78))
(define-fun let85 () Int 32)
(define-fun let86 () Int a_def_2_bit5)
(define-fun let87 () Int b_def_2_bit5)
(define-fun let88 () Int (* let87 let86 let1))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let87 let86 let89))
(define-fun let91 () Int (* let90 let85))
(define-fun let92 () Int 16)
(define-fun let93 () Int a_def_2_bit4)
(define-fun let94 () Int b_def_2_bit4)
(define-fun let95 () Int (* let94 let93 let1))
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let94 let93 let96))
(define-fun let98 () Int (* let97 let92))
(define-fun let99 () Int 8)
(define-fun let100 () Int a_def_2_bit3)
(define-fun let101 () Int b_def_2_bit3)
(define-fun let102 () Int (* let101 let100 let1))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (+ let101 let100 let103))
(define-fun let105 () Int (* let104 let99))
(define-fun let106 () Int 4)
(define-fun let107 () Int a_def_2_bit2)
(define-fun let108 () Int b_def_2_bit2)
(define-fun let109 () Int (* let108 let107 let1))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let108 let107 let110))
(define-fun let112 () Int (* let111 let106))
(define-fun let113 () Int a_def_2_bit1)
(define-fun let114 () Int b_def_2_bit1)
(define-fun let115 () Int (* let114 let113 let1))
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let114 let113 let116))
(define-fun let118 () Int (* let117 let1))
(define-fun let119 () Int a_def_2_bit0)
(define-fun let120 () Int b_def_2_bit0)
(define-fun let121 () Int (* let120 let119 let1))
(define-fun let122 () Int (- let121))
(define-fun let123 () Int (+ let120 let119 let122))
(define-fun let124 () Int (+ let123 let118 let112 let105 let98 let91 let84 let77 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let125 () Int a_def_1_bit17)
(define-fun let126 () Int b_def_1_bit17)
(define-fun let127 () Int (* let126 let125 let1))
(define-fun let128 () Int (- let127))
(define-fun let129 () Int (+ let126 let125 let128))
(define-fun let130 () Int (* let129 let0))
(define-fun let131 () Int a_def_1_bit16)
(define-fun let132 () Int b_def_1_bit16)
(define-fun let133 () Int (* let132 let131 let1))
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (+ let132 let131 let134))
(define-fun let136 () Int (* let135 let8))
(define-fun let137 () Int a_def_1_bit15)
(define-fun let138 () Int b_def_1_bit15)
(define-fun let139 () Int (* let138 let137 let1))
(define-fun let140 () Int (- let139))
(define-fun let141 () Int (+ let138 let137 let140))
(define-fun let142 () Int (* let141 let15))
(define-fun let143 () Int a_def_1_bit14)
(define-fun let144 () Int b_def_1_bit14)
(define-fun let145 () Int (* let144 let143 let1))
(define-fun let146 () Int (- let145))
(define-fun let147 () Int (+ let144 let143 let146))
(define-fun let148 () Int (* let147 let22))
(define-fun let149 () Int a_def_1_bit13)
(define-fun let150 () Int b_def_1_bit13)
(define-fun let151 () Int (* let150 let149 let1))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let150 let149 let152))
(define-fun let154 () Int (* let153 let29))
(define-fun let155 () Int a_def_1_bit12)
(define-fun let156 () Int b_def_1_bit12)
(define-fun let157 () Int (* let156 let155 let1))
(define-fun let158 () Int (- let157))
(define-fun let159 () Int (+ let156 let155 let158))
(define-fun let160 () Int (* let159 let36))
(define-fun let161 () Int a_def_1_bit11)
(define-fun let162 () Int b_def_1_bit11)
(define-fun let163 () Int (* let162 let161 let1))
(define-fun let164 () Int (- let163))
(define-fun let165 () Int (+ let162 let161 let164))
(define-fun let166 () Int (* let165 let43))
(define-fun let167 () Int a_def_1_bit10)
(define-fun let168 () Int b_def_1_bit10)
(define-fun let169 () Int (* let168 let167 let1))
(define-fun let170 () Int (- let169))
(define-fun let171 () Int (+ let168 let167 let170))
(define-fun let172 () Int (* let171 let50))
(define-fun let173 () Int a_def_1_bit9)
(define-fun let174 () Int b_def_1_bit9)
(define-fun let175 () Int (* let174 let173 let1))
(define-fun let176 () Int (- let175))
(define-fun let177 () Int (+ let174 let173 let176))
(define-fun let178 () Int (* let177 let57))
(define-fun let179 () Int a_def_1_bit8)
(define-fun let180 () Int b_def_1_bit8)
(define-fun let181 () Int (* let180 let179 let1))
(define-fun let182 () Int (- let181))
(define-fun let183 () Int (+ let180 let179 let182))
(define-fun let184 () Int (* let183 let64))
(define-fun let185 () Int a_def_1_bit7)
(define-fun let186 () Int b_def_1_bit7)
(define-fun let187 () Int (* let186 let185 let1))
(define-fun let188 () Int (- let187))
(define-fun let189 () Int (+ let186 let185 let188))
(define-fun let190 () Int (* let189 let71))
(define-fun let191 () Int a_def_1_bit6)
(define-fun let192 () Int b_def_1_bit6)
(define-fun let193 () Int (* let192 let191 let1))
(define-fun let194 () Int (- let193))
(define-fun let195 () Int (+ let192 let191 let194))
(define-fun let196 () Int (* let195 let78))
(define-fun let197 () Int a_def_1_bit5)
(define-fun let198 () Int b_def_1_bit5)
(define-fun let199 () Int (* let198 let197 let1))
(define-fun let200 () Int (- let199))
(define-fun let201 () Int (+ let198 let197 let200))
(define-fun let202 () Int (* let201 let85))
(define-fun let203 () Int a_def_1_bit4)
(define-fun let204 () Int b_def_1_bit4)
(define-fun let205 () Int (* let204 let203 let1))
(define-fun let206 () Int (- let205))
(define-fun let207 () Int (+ let204 let203 let206))
(define-fun let208 () Int (* let207 let92))
(define-fun let209 () Int a_def_1_bit3)
(define-fun let210 () Int b_def_1_bit3)
(define-fun let211 () Int (* let210 let209 let1))
(define-fun let212 () Int (- let211))
(define-fun let213 () Int (+ let210 let209 let212))
(define-fun let214 () Int (* let213 let99))
(define-fun let215 () Int a_def_1_bit2)
(define-fun let216 () Int b_def_1_bit2)
(define-fun let217 () Int (* let216 let215 let1))
(define-fun let218 () Int (- let217))
(define-fun let219 () Int (+ let216 let215 let218))
(define-fun let220 () Int (* let219 let106))
(define-fun let221 () Int a_def_1_bit1)
(define-fun let222 () Int b_def_1_bit1)
(define-fun let223 () Int (* let222 let221 let1))
(define-fun let224 () Int (- let223))
(define-fun let225 () Int (+ let222 let221 let224))
(define-fun let226 () Int (* let225 let1))
(define-fun let227 () Int a_def_1_bit0)
(define-fun let228 () Int b_def_1_bit0)
(define-fun let229 () Int (* let228 let227 let1))
(define-fun let230 () Int (- let229))
(define-fun let231 () Int (+ let228 let227 let230))
(define-fun let232 () Int (+ let231 let226 let220 let214 let208 let202 let196 let190 let184 let178 let172 let166 let160 let154 let148 let142 let136 let130))
(define-fun let233 () Bool (= (mod (- let232 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Bool (= (mod (- let126 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Bool (= (mod (- let132 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Bool (= (mod (- let138 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Bool (= (mod (- let144 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let238 () Bool (= (mod (- let150 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (= (mod (- let156 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Bool (= (mod (- let162 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Bool (= (mod (- let168 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Bool (= (mod (- let174 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Bool (= (mod (- let180 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let244 () Bool (= (mod (- let186 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Bool (= (mod (- let192 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Bool (= (mod (- let198 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Bool (= (mod (- let204 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let248 () Bool (= (mod (- let210 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Bool (= (mod (- let216 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Bool (= (mod (- let222 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Bool (= (mod (- let228 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Bool (and let251 let250 let249 let248 let247 let246 let245 let244 let243 let242 let241 let240 let239 let238 let237 let236 let235 let234))
(define-fun let253 () Bool (= (mod (- let125 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Bool (= (mod (- let131 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Bool (= (mod (- let137 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Bool (= (mod (- let143 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Bool (= (mod (- let149 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Bool (= (mod (- let155 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Bool (= (mod (- let161 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Bool (= (mod (- let167 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Bool (= (mod (- let173 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Bool (= (mod (- let179 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Bool (= (mod (- let185 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Bool (= (mod (- let191 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Bool (= (mod (- let197 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Bool (= (mod (- let203 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Bool (= (mod (- let209 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Bool (= (mod (- let215 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Bool (= (mod (- let221 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Bool (= (mod (- let227 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Bool (and let270 let269 let268 let267 let266 let265 let264 let263 let262 let261 let260 let259 let258 let257 let256 let255 let254 let253))
(define-fun let272 () Bool (and let271 let252))
(define-fun let273 () Bool (=> let272 let233))
(define-fun let274 () Bool (not let273))
(define-fun let227!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let119!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let221!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let113!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let215!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let107!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let209!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let100!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let203!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let197!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let86!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let191!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let185!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let179!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let173!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let167!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let161!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let155!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let149!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let143!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let137!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit15))
(define-fun let131!p () (Poly Int) (PConst a_def_1_bit16))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit16))
(define-fun let125!p () (Poly Int) (PConst a_def_1_bit17))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit17))
(define-fun let228!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let120!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let222!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let114!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let216!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let108!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let210!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let204!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let94!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let198!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let87!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let192!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let80!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let186!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let73!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let180!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let174!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let168!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let162!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let156!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let150!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let144!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let138!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit15))
(define-fun let132!p () (Poly Int) (PConst b_def_1_bit16))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit16))
(define-fun let126!p () (Poly Int) (PConst b_def_1_bit17))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit17))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let229!p () (Poly Int) (PMul (PMul let228!p let227!p) let1!p))
(define-fun let230!p () (Poly Int) (PNeg let229!p))
(define-fun let231!p () (Poly Int) (PAdd (PAdd let228!p let227!p) let230!p))
(define-fun let223!p () (Poly Int) (PMul (PMul let222!p let221!p) let1!p))
(define-fun let224!p () (Poly Int) (PNeg let223!p))
(define-fun let225!p () (Poly Int) (PAdd (PAdd let222!p let221!p) let224!p))
(define-fun let226!p () (Poly Int) (PMul let225!p let1!p))
(define-fun let217!p () (Poly Int) (PMul (PMul let216!p let215!p) let1!p))
(define-fun let218!p () (Poly Int) (PNeg let217!p))
(define-fun let219!p () (Poly Int) (PAdd (PAdd let216!p let215!p) let218!p))
(define-fun let106!p () (Poly Int) (PConst 4))
(define-fun let220!p () (Poly Int) (PMul let219!p let106!p))
(define-fun let211!p () (Poly Int) (PMul (PMul let210!p let209!p) let1!p))
(define-fun let212!p () (Poly Int) (PNeg let211!p))
(define-fun let213!p () (Poly Int) (PAdd (PAdd let210!p let209!p) let212!p))
(define-fun let99!p () (Poly Int) (PConst 8))
(define-fun let214!p () (Poly Int) (PMul let213!p let99!p))
(define-fun let205!p () (Poly Int) (PMul (PMul let204!p let203!p) let1!p))
(define-fun let206!p () (Poly Int) (PNeg let205!p))
(define-fun let207!p () (Poly Int) (PAdd (PAdd let204!p let203!p) let206!p))
(define-fun let92!p () (Poly Int) (PConst 16))
(define-fun let208!p () (Poly Int) (PMul let207!p let92!p))
(define-fun let199!p () (Poly Int) (PMul (PMul let198!p let197!p) let1!p))
(define-fun let200!p () (Poly Int) (PNeg let199!p))
(define-fun let201!p () (Poly Int) (PAdd (PAdd let198!p let197!p) let200!p))
(define-fun let85!p () (Poly Int) (PConst 32))
(define-fun let202!p () (Poly Int) (PMul let201!p let85!p))
(define-fun let193!p () (Poly Int) (PMul (PMul let192!p let191!p) let1!p))
(define-fun let194!p () (Poly Int) (PNeg let193!p))
(define-fun let195!p () (Poly Int) (PAdd (PAdd let192!p let191!p) let194!p))
(define-fun let78!p () (Poly Int) (PConst 64))
(define-fun let196!p () (Poly Int) (PMul let195!p let78!p))
(define-fun let187!p () (Poly Int) (PMul (PMul let186!p let185!p) let1!p))
(define-fun let188!p () (Poly Int) (PNeg let187!p))
(define-fun let189!p () (Poly Int) (PAdd (PAdd let186!p let185!p) let188!p))
(define-fun let71!p () (Poly Int) (PConst 128))
(define-fun let190!p () (Poly Int) (PMul let189!p let71!p))
(define-fun let181!p () (Poly Int) (PMul (PMul let180!p let179!p) let1!p))
(define-fun let182!p () (Poly Int) (PNeg let181!p))
(define-fun let183!p () (Poly Int) (PAdd (PAdd let180!p let179!p) let182!p))
(define-fun let64!p () (Poly Int) (PConst 256))
(define-fun let184!p () (Poly Int) (PMul let183!p let64!p))
(define-fun let175!p () (Poly Int) (PMul (PMul let174!p let173!p) let1!p))
(define-fun let176!p () (Poly Int) (PNeg let175!p))
(define-fun let177!p () (Poly Int) (PAdd (PAdd let174!p let173!p) let176!p))
(define-fun let57!p () (Poly Int) (PConst 512))
(define-fun let178!p () (Poly Int) (PMul let177!p let57!p))
(define-fun let169!p () (Poly Int) (PMul (PMul let168!p let167!p) let1!p))
(define-fun let170!p () (Poly Int) (PNeg let169!p))
(define-fun let171!p () (Poly Int) (PAdd (PAdd let168!p let167!p) let170!p))
(define-fun let50!p () (Poly Int) (PConst 1024))
(define-fun let172!p () (Poly Int) (PMul let171!p let50!p))
(define-fun let163!p () (Poly Int) (PMul (PMul let162!p let161!p) let1!p))
(define-fun let164!p () (Poly Int) (PNeg let163!p))
(define-fun let165!p () (Poly Int) (PAdd (PAdd let162!p let161!p) let164!p))
(define-fun let43!p () (Poly Int) (PConst 2048))
(define-fun let166!p () (Poly Int) (PMul let165!p let43!p))
(define-fun let157!p () (Poly Int) (PMul (PMul let156!p let155!p) let1!p))
(define-fun let158!p () (Poly Int) (PNeg let157!p))
(define-fun let159!p () (Poly Int) (PAdd (PAdd let156!p let155!p) let158!p))
(define-fun let36!p () (Poly Int) (PConst 4096))
(define-fun let160!p () (Poly Int) (PMul let159!p let36!p))
(define-fun let151!p () (Poly Int) (PMul (PMul let150!p let149!p) let1!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd let150!p let149!p) let152!p))
(define-fun let29!p () (Poly Int) (PConst 8192))
(define-fun let154!p () (Poly Int) (PMul let153!p let29!p))
(define-fun let145!p () (Poly Int) (PMul (PMul let144!p let143!p) let1!p))
(define-fun let146!p () (Poly Int) (PNeg let145!p))
(define-fun let147!p () (Poly Int) (PAdd (PAdd let144!p let143!p) let146!p))
(define-fun let22!p () (Poly Int) (PConst 16384))
(define-fun let148!p () (Poly Int) (PMul let147!p let22!p))
(define-fun let139!p () (Poly Int) (PMul (PMul let138!p let137!p) let1!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd let138!p let137!p) let140!p))
(define-fun let15!p () (Poly Int) (PConst 32768))
(define-fun let142!p () (Poly Int) (PMul let141!p let15!p))
(define-fun let133!p () (Poly Int) (PMul (PMul let132!p let131!p) let1!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let135!p () (Poly Int) (PAdd (PAdd let132!p let131!p) let134!p))
(define-fun let8!p () (Poly Int) (PConst 65536))
(define-fun let136!p () (Poly Int) (PMul let135!p let8!p))
(define-fun let127!p () (Poly Int) (PMul (PMul let126!p let125!p) let1!p))
(define-fun let128!p () (Poly Int) (PNeg let127!p))
(define-fun let129!p () (Poly Int) (PAdd (PAdd let126!p let125!p) let128!p))
(define-fun let0!p () (Poly Int) (PConst 131072))
(define-fun let130!p () (Poly Int) (PMul let129!p let0!p))
(define-fun let232!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let231!p let226!p) let220!p) let214!p) let208!p) let202!p) let196!p) let190!p) let184!p) let178!p) let172!p) let166!p) let160!p) let154!p) let148!p) let142!p) let136!p) let130!p))
(define-fun let121!p () (Poly Int) (PMul (PMul let120!p let119!p) let1!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let123!p () (Poly Int) (PAdd (PAdd let120!p let119!p) let122!p))
(define-fun let115!p () (Poly Int) (PMul (PMul let114!p let113!p) let1!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let117!p () (Poly Int) (PAdd (PAdd let114!p let113!p) let116!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let1!p))
(define-fun let109!p () (Poly Int) (PMul (PMul let108!p let107!p) let1!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd let108!p let107!p) let110!p))
(define-fun let112!p () (Poly Int) (PMul let111!p let106!p))
(define-fun let102!p () (Poly Int) (PMul (PMul let101!p let100!p) let1!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd let101!p let100!p) let103!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let99!p))
(define-fun let95!p () (Poly Int) (PMul (PMul let94!p let93!p) let1!p))
(define-fun let96!p () (Poly Int) (PNeg let95!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let94!p let93!p) let96!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let92!p))
(define-fun let88!p () (Poly Int) (PMul (PMul let87!p let86!p) let1!p))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd let87!p let86!p) let89!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let85!p))
(define-fun let81!p () (Poly Int) (PMul (PMul let80!p let79!p) let1!p))
(define-fun let82!p () (Poly Int) (PNeg let81!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd let80!p let79!p) let82!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let78!p))
(define-fun let74!p () (Poly Int) (PMul (PMul let73!p let72!p) let1!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd let73!p let72!p) let75!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let71!p))
(define-fun let67!p () (Poly Int) (PMul (PMul let66!p let65!p) let1!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd let66!p let65!p) let68!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let64!p))
(define-fun let60!p () (Poly Int) (PMul (PMul let59!p let58!p) let1!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let59!p let58!p) let61!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let57!p))
(define-fun let53!p () (Poly Int) (PMul (PMul let52!p let51!p) let1!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let54!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let50!p))
(define-fun let46!p () (Poly Int) (PMul (PMul let45!p let44!p) let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let45!p let44!p) let47!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let43!p))
(define-fun let39!p () (Poly Int) (PMul (PMul let38!p let37!p) let1!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd let38!p let37!p) let40!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let36!p))
(define-fun let32!p () (Poly Int) (PMul (PMul let31!p let30!p) let1!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let31!p let30!p) let33!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let29!p))
(define-fun let25!p () (Poly Int) (PMul (PMul let24!p let23!p) let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let22!p))
(define-fun let18!p () (Poly Int) (PMul (PMul let17!p let16!p) let1!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let19!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let15!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let123!p let118!p) let112!p) let105!p) let98!p) let91!p) let84!p) let77!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit17 0)) ; native 0
(assert (< a_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit17 0)) ; native 2
(assert (< b_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit16 0)) ; native 4
(assert (< a_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit16 0)) ; native 6
(assert (< b_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit15 0)) ; native 8
(assert (< a_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit15 0)) ; native 10
(assert (< b_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit14 0)) ; native 12
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit14 0)) ; native 14
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit13 0)) ; native 16
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit13 0)) ; native 18
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit12 0)) ; native 20
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit12 0)) ; native 22
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit11 0)) ; native 24
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit11 0)) ; native 26
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit10 0)) ; native 28
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit10 0)) ; native 30
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit9 0)) ; native 32
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit9 0)) ; native 34
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit8 0)) ; native 36
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit8 0)) ; native 38
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit7 0)) ; native 40
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit7 0)) ; native 42
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit6 0)) ; native 44
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit6 0)) ; native 46
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit5 0)) ; native 48
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_2_bit5 0)) ; native 50
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit4 0)) ; native 52
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_2_bit4 0)) ; native 54
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit3 0)) ; native 56
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_2_bit3 0)) ; native 58
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit2 0)) ; native 60
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_2_bit2 0)) ; native 62
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit1 0)) ; native 64
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_2_bit1 0)) ; native 66
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit0 0)) ; native 68
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_2_bit0 0)) ; native 70
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_1_bit17 0)) ; native 72
(assert (< a_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_bit17 0)) ; native 74
(assert (< b_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_1_bit16 0)) ; native 76
(assert (< a_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_1_bit16 0)) ; native 78
(assert (< b_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_1_bit15 0)) ; native 80
(assert (< a_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_1_bit15 0)) ; native 82
(assert (< b_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_1_bit14 0)) ; native 84
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_1_bit14 0)) ; native 86
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_1_bit13 0)) ; native 88
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_1_bit13 0)) ; native 90
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_1_bit12 0)) ; native 92
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_1_bit12 0)) ; native 94
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_1_bit11 0)) ; native 96
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= b_def_1_bit11 0)) ; native 98
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_1_bit10 0)) ; native 100
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= b_def_1_bit10 0)) ; native 102
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_1_bit9 0)) ; native 104
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= b_def_1_bit9 0)) ; native 106
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_1_bit8 0)) ; native 108
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= b_def_1_bit8 0)) ; native 110
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_1_bit7 0)) ; native 112
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= b_def_1_bit7 0)) ; native 114
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= a_def_1_bit6 0)) ; native 116
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= b_def_1_bit6 0)) ; native 118
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_1_bit5 0)) ; native 120
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= b_def_1_bit5 0)) ; native 122
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= a_def_1_bit4 0)) ; native 124
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= b_def_1_bit4 0)) ; native 126
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= a_def_1_bit3 0)) ; native 128
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= b_def_1_bit3 0)) ; native 130
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= a_def_1_bit2 0)) ; native 132
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= b_def_1_bit2 0)) ; native 134
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= a_def_1_bit1 0)) ; native 136
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= b_def_1_bit1 0)) ; native 138
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= a_def_1_bit0 0)) ; native 140
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= b_def_1_bit0 0)) ; native 142
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert let270) ; native 144
(assert let269) ; native 145
(assert let268) ; native 146
(assert let267) ; native 147
(assert let266) ; native 148
(assert let265) ; native 149
(assert let264) ; native 150
(assert let263) ; native 151
(assert let262) ; native 152
(assert let261) ; native 153
(assert let260) ; native 154
(assert let259) ; native 155
(assert let258) ; native 156
(assert let257) ; native 157
(assert let256) ; native 158
(assert let255) ; native 159
(assert let254) ; native 160
(assert let253) ; native 161
(assert let251) ; native 162
(assert let250) ; native 163
(assert let249) ; native 164
(assert let248) ; native 165
(assert let247) ; native 166
(assert let246) ; native 167
(assert let245) ; native 168
(assert let244) ; native 169
(assert let243) ; native 170
(assert let242) ; native 171
(assert let241) ; native 172
(assert let240) ; native 173
(assert let239) ; native 174
(assert let238) ; native 175
(assert let237) ; native 176
(assert let236) ; native 177
(assert let235) ; native 178
(assert let234) ; native 179
(assert (not let233)) ; native 180
; algebraic part
(assert (eqmodP1 let227!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let221!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let215!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let209!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let203!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let197!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let191!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let185!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let179!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let173!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let167!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let161!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let155!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let149!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let143!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let137!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let131!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let125!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let228!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let222!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let216!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let210!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let204!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let198!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let192!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let186!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let180!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let174!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let168!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let162!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let156!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let150!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let144!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let138!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let132!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let126!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (not (eqmodP1 let232!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 180
(check-sat)
(exit)
