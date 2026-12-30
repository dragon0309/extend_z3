; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_22.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/1/1/1 other 176/0/176/0; selectors 0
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
(declare-fun a_def_2_bit21 () Int)
(declare-fun b_def_2_bit21 () Int)
(declare-fun a_def_2_bit20 () Int)
(declare-fun b_def_2_bit20 () Int)
(declare-fun a_def_2_bit19 () Int)
(declare-fun b_def_2_bit19 () Int)
(declare-fun a_def_2_bit18 () Int)
(declare-fun b_def_2_bit18 () Int)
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
(declare-fun a_def_1_bit21 () Int)
(declare-fun b_def_1_bit21 () Int)
(declare-fun a_def_1_bit20 () Int)
(declare-fun b_def_1_bit20 () Int)
(declare-fun a_def_1_bit19 () Int)
(declare-fun b_def_1_bit19 () Int)
(declare-fun a_def_1_bit18 () Int)
(declare-fun b_def_1_bit18 () Int)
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
(define-fun let0 () Int 2097152)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit21)
(define-fun let3 () Int b_def_2_bit21)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 1048576)
(define-fun let9 () Int a_def_2_bit20)
(define-fun let10 () Int b_def_2_bit20)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 524288)
(define-fun let16 () Int a_def_2_bit19)
(define-fun let17 () Int b_def_2_bit19)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 262144)
(define-fun let23 () Int a_def_2_bit18)
(define-fun let24 () Int b_def_2_bit18)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 131072)
(define-fun let30 () Int a_def_2_bit17)
(define-fun let31 () Int b_def_2_bit17)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 65536)
(define-fun let37 () Int a_def_2_bit16)
(define-fun let38 () Int b_def_2_bit16)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 32768)
(define-fun let44 () Int a_def_2_bit15)
(define-fun let45 () Int b_def_2_bit15)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 16384)
(define-fun let51 () Int a_def_2_bit14)
(define-fun let52 () Int b_def_2_bit14)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 8192)
(define-fun let58 () Int a_def_2_bit13)
(define-fun let59 () Int b_def_2_bit13)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 4096)
(define-fun let65 () Int a_def_2_bit12)
(define-fun let66 () Int b_def_2_bit12)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int 2048)
(define-fun let72 () Int a_def_2_bit11)
(define-fun let73 () Int b_def_2_bit11)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Int 1024)
(define-fun let79 () Int a_def_2_bit10)
(define-fun let80 () Int b_def_2_bit10)
(define-fun let81 () Int (* let80 let79 let1))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let80 let79 let82))
(define-fun let84 () Int (* let83 let78))
(define-fun let85 () Int 512)
(define-fun let86 () Int a_def_2_bit9)
(define-fun let87 () Int b_def_2_bit9)
(define-fun let88 () Int (* let87 let86 let1))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let87 let86 let89))
(define-fun let91 () Int (* let90 let85))
(define-fun let92 () Int 256)
(define-fun let93 () Int a_def_2_bit8)
(define-fun let94 () Int b_def_2_bit8)
(define-fun let95 () Int (* let94 let93 let1))
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let94 let93 let96))
(define-fun let98 () Int (* let97 let92))
(define-fun let99 () Int 128)
(define-fun let100 () Int a_def_2_bit7)
(define-fun let101 () Int b_def_2_bit7)
(define-fun let102 () Int (* let101 let100 let1))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (+ let101 let100 let103))
(define-fun let105 () Int (* let104 let99))
(define-fun let106 () Int 64)
(define-fun let107 () Int a_def_2_bit6)
(define-fun let108 () Int b_def_2_bit6)
(define-fun let109 () Int (* let108 let107 let1))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let108 let107 let110))
(define-fun let112 () Int (* let111 let106))
(define-fun let113 () Int 32)
(define-fun let114 () Int a_def_2_bit5)
(define-fun let115 () Int b_def_2_bit5)
(define-fun let116 () Int (* let115 let114 let1))
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (+ let115 let114 let117))
(define-fun let119 () Int (* let118 let113))
(define-fun let120 () Int 16)
(define-fun let121 () Int a_def_2_bit4)
(define-fun let122 () Int b_def_2_bit4)
(define-fun let123 () Int (* let122 let121 let1))
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let122 let121 let124))
(define-fun let126 () Int (* let125 let120))
(define-fun let127 () Int 8)
(define-fun let128 () Int a_def_2_bit3)
(define-fun let129 () Int b_def_2_bit3)
(define-fun let130 () Int (* let129 let128 let1))
(define-fun let131 () Int (- let130))
(define-fun let132 () Int (+ let129 let128 let131))
(define-fun let133 () Int (* let132 let127))
(define-fun let134 () Int 4)
(define-fun let135 () Int a_def_2_bit2)
(define-fun let136 () Int b_def_2_bit2)
(define-fun let137 () Int (* let136 let135 let1))
(define-fun let138 () Int (- let137))
(define-fun let139 () Int (+ let136 let135 let138))
(define-fun let140 () Int (* let139 let134))
(define-fun let141 () Int a_def_2_bit1)
(define-fun let142 () Int b_def_2_bit1)
(define-fun let143 () Int (* let142 let141 let1))
(define-fun let144 () Int (- let143))
(define-fun let145 () Int (+ let142 let141 let144))
(define-fun let146 () Int (* let145 let1))
(define-fun let147 () Int a_def_2_bit0)
(define-fun let148 () Int b_def_2_bit0)
(define-fun let149 () Int (* let148 let147 let1))
(define-fun let150 () Int (- let149))
(define-fun let151 () Int (+ let148 let147 let150))
(define-fun let152 () Int (+ let151 let146 let140 let133 let126 let119 let112 let105 let98 let91 let84 let77 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let153 () Int a_def_1_bit21)
(define-fun let154 () Int b_def_1_bit21)
(define-fun let155 () Int (* let154 let153 let1))
(define-fun let156 () Int (- let155))
(define-fun let157 () Int (+ let154 let153 let156))
(define-fun let158 () Int (* let157 let0))
(define-fun let159 () Int a_def_1_bit20)
(define-fun let160 () Int b_def_1_bit20)
(define-fun let161 () Int (* let160 let159 let1))
(define-fun let162 () Int (- let161))
(define-fun let163 () Int (+ let160 let159 let162))
(define-fun let164 () Int (* let163 let8))
(define-fun let165 () Int a_def_1_bit19)
(define-fun let166 () Int b_def_1_bit19)
(define-fun let167 () Int (* let166 let165 let1))
(define-fun let168 () Int (- let167))
(define-fun let169 () Int (+ let166 let165 let168))
(define-fun let170 () Int (* let169 let15))
(define-fun let171 () Int a_def_1_bit18)
(define-fun let172 () Int b_def_1_bit18)
(define-fun let173 () Int (* let172 let171 let1))
(define-fun let174 () Int (- let173))
(define-fun let175 () Int (+ let172 let171 let174))
(define-fun let176 () Int (* let175 let22))
(define-fun let177 () Int a_def_1_bit17)
(define-fun let178 () Int b_def_1_bit17)
(define-fun let179 () Int (* let178 let177 let1))
(define-fun let180 () Int (- let179))
(define-fun let181 () Int (+ let178 let177 let180))
(define-fun let182 () Int (* let181 let29))
(define-fun let183 () Int a_def_1_bit16)
(define-fun let184 () Int b_def_1_bit16)
(define-fun let185 () Int (* let184 let183 let1))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (+ let184 let183 let186))
(define-fun let188 () Int (* let187 let36))
(define-fun let189 () Int a_def_1_bit15)
(define-fun let190 () Int b_def_1_bit15)
(define-fun let191 () Int (* let190 let189 let1))
(define-fun let192 () Int (- let191))
(define-fun let193 () Int (+ let190 let189 let192))
(define-fun let194 () Int (* let193 let43))
(define-fun let195 () Int a_def_1_bit14)
(define-fun let196 () Int b_def_1_bit14)
(define-fun let197 () Int (* let196 let195 let1))
(define-fun let198 () Int (- let197))
(define-fun let199 () Int (+ let196 let195 let198))
(define-fun let200 () Int (* let199 let50))
(define-fun let201 () Int a_def_1_bit13)
(define-fun let202 () Int b_def_1_bit13)
(define-fun let203 () Int (* let202 let201 let1))
(define-fun let204 () Int (- let203))
(define-fun let205 () Int (+ let202 let201 let204))
(define-fun let206 () Int (* let205 let57))
(define-fun let207 () Int a_def_1_bit12)
(define-fun let208 () Int b_def_1_bit12)
(define-fun let209 () Int (* let208 let207 let1))
(define-fun let210 () Int (- let209))
(define-fun let211 () Int (+ let208 let207 let210))
(define-fun let212 () Int (* let211 let64))
(define-fun let213 () Int a_def_1_bit11)
(define-fun let214 () Int b_def_1_bit11)
(define-fun let215 () Int (* let214 let213 let1))
(define-fun let216 () Int (- let215))
(define-fun let217 () Int (+ let214 let213 let216))
(define-fun let218 () Int (* let217 let71))
(define-fun let219 () Int a_def_1_bit10)
(define-fun let220 () Int b_def_1_bit10)
(define-fun let221 () Int (* let220 let219 let1))
(define-fun let222 () Int (- let221))
(define-fun let223 () Int (+ let220 let219 let222))
(define-fun let224 () Int (* let223 let78))
(define-fun let225 () Int a_def_1_bit9)
(define-fun let226 () Int b_def_1_bit9)
(define-fun let227 () Int (* let226 let225 let1))
(define-fun let228 () Int (- let227))
(define-fun let229 () Int (+ let226 let225 let228))
(define-fun let230 () Int (* let229 let85))
(define-fun let231 () Int a_def_1_bit8)
(define-fun let232 () Int b_def_1_bit8)
(define-fun let233 () Int (* let232 let231 let1))
(define-fun let234 () Int (- let233))
(define-fun let235 () Int (+ let232 let231 let234))
(define-fun let236 () Int (* let235 let92))
(define-fun let237 () Int a_def_1_bit7)
(define-fun let238 () Int b_def_1_bit7)
(define-fun let239 () Int (* let238 let237 let1))
(define-fun let240 () Int (- let239))
(define-fun let241 () Int (+ let238 let237 let240))
(define-fun let242 () Int (* let241 let99))
(define-fun let243 () Int a_def_1_bit6)
(define-fun let244 () Int b_def_1_bit6)
(define-fun let245 () Int (* let244 let243 let1))
(define-fun let246 () Int (- let245))
(define-fun let247 () Int (+ let244 let243 let246))
(define-fun let248 () Int (* let247 let106))
(define-fun let249 () Int a_def_1_bit5)
(define-fun let250 () Int b_def_1_bit5)
(define-fun let251 () Int (* let250 let249 let1))
(define-fun let252 () Int (- let251))
(define-fun let253 () Int (+ let250 let249 let252))
(define-fun let254 () Int (* let253 let113))
(define-fun let255 () Int a_def_1_bit4)
(define-fun let256 () Int b_def_1_bit4)
(define-fun let257 () Int (* let256 let255 let1))
(define-fun let258 () Int (- let257))
(define-fun let259 () Int (+ let256 let255 let258))
(define-fun let260 () Int (* let259 let120))
(define-fun let261 () Int a_def_1_bit3)
(define-fun let262 () Int b_def_1_bit3)
(define-fun let263 () Int (* let262 let261 let1))
(define-fun let264 () Int (- let263))
(define-fun let265 () Int (+ let262 let261 let264))
(define-fun let266 () Int (* let265 let127))
(define-fun let267 () Int a_def_1_bit2)
(define-fun let268 () Int b_def_1_bit2)
(define-fun let269 () Int (* let268 let267 let1))
(define-fun let270 () Int (- let269))
(define-fun let271 () Int (+ let268 let267 let270))
(define-fun let272 () Int (* let271 let134))
(define-fun let273 () Int a_def_1_bit1)
(define-fun let274 () Int b_def_1_bit1)
(define-fun let275 () Int (* let274 let273 let1))
(define-fun let276 () Int (- let275))
(define-fun let277 () Int (+ let274 let273 let276))
(define-fun let278 () Int (* let277 let1))
(define-fun let279 () Int a_def_1_bit0)
(define-fun let280 () Int b_def_1_bit0)
(define-fun let281 () Int (* let280 let279 let1))
(define-fun let282 () Int (- let281))
(define-fun let283 () Int (+ let280 let279 let282))
(define-fun let284 () Int (+ let283 let278 let272 let266 let260 let254 let248 let242 let236 let230 let224 let218 let212 let206 let200 let194 let188 let182 let176 let170 let164 let158))
(define-fun let285 () Bool (= (mod (- let284 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Bool (= (mod (- let154 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Bool (= (mod (- let160 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Bool (= (mod (- let166 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Bool (= (mod (- let172 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Bool (= (mod (- let178 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Bool (= (mod (- let184 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let292 () Bool (= (mod (- let190 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Bool (= (mod (- let196 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Bool (= (mod (- let202 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Bool (= (mod (- let208 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Bool (= (mod (- let214 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Bool (= (mod (- let220 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Bool (= (mod (- let226 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Bool (= (mod (- let232 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Bool (= (mod (- let238 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Bool (= (mod (- let244 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Bool (= (mod (- let250 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Bool (= (mod (- let256 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Bool (= (mod (- let262 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Bool (= (mod (- let268 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Bool (= (mod (- let274 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Bool (= (mod (- let280 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Bool (and let307 let306 let305 let304 let303 let302 let301 let300 let299 let298 let297 let296 let295 let294 let293 let292 let291 let290 let289 let288 let287 let286))
(define-fun let309 () Bool (= (mod (- let153 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Bool (= (mod (- let159 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Bool (= (mod (- let165 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Bool (= (mod (- let171 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Bool (= (mod (- let177 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Bool (= (mod (- let183 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Bool (= (mod (- let189 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Bool (= (mod (- let195 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Bool (= (mod (- let201 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Bool (= (mod (- let207 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Bool (= (mod (- let213 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Bool (= (mod (- let219 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Bool (= (mod (- let225 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Bool (= (mod (- let231 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Bool (= (mod (- let237 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Bool (= (mod (- let243 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Bool (= (mod (- let249 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Bool (= (mod (- let255 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Bool (= (mod (- let261 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Bool (= (mod (- let267 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () Bool (= (mod (- let273 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Bool (= (mod (- let279 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Bool (and let330 let329 let328 let327 let326 let325 let324 let323 let322 let321 let320 let319 let318 let317 let316 let315 let314 let313 let312 let311 let310 let309))
(define-fun let332 () Bool (and let331 let308))
(define-fun let333 () Bool (=> let332 let285))
(define-fun let334 () Bool (not let333))
(define-fun let279!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let147!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let273!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let141!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let267!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let135!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let261!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let128!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let255!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let121!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let249!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let114!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let243!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let107!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let237!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let100!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let231!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let225!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let86!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let219!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let213!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let207!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let201!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let195!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let189!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit15))
(define-fun let183!p () (Poly Int) (PConst a_def_1_bit16))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit16))
(define-fun let177!p () (Poly Int) (PConst a_def_1_bit17))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit17))
(define-fun let171!p () (Poly Int) (PConst a_def_1_bit18))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit18))
(define-fun let165!p () (Poly Int) (PConst a_def_1_bit19))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit19))
(define-fun let159!p () (Poly Int) (PConst a_def_1_bit20))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit20))
(define-fun let153!p () (Poly Int) (PConst a_def_1_bit21))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit21))
(define-fun let280!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let148!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let274!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let142!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let268!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let136!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let262!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let129!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let256!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let122!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let250!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let115!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let244!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let108!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let238!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let232!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let94!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let226!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let87!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let220!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let80!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let214!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let73!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let208!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let202!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let196!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let190!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit15))
(define-fun let184!p () (Poly Int) (PConst b_def_1_bit16))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit16))
(define-fun let178!p () (Poly Int) (PConst b_def_1_bit17))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit17))
(define-fun let172!p () (Poly Int) (PConst b_def_1_bit18))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit18))
(define-fun let166!p () (Poly Int) (PConst b_def_1_bit19))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit19))
(define-fun let160!p () (Poly Int) (PConst b_def_1_bit20))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit20))
(define-fun let154!p () (Poly Int) (PConst b_def_1_bit21))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit21))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let281!p () (Poly Int) (PMul (PMul let280!p let279!p) let1!p))
(define-fun let282!p () (Poly Int) (PNeg let281!p))
(define-fun let283!p () (Poly Int) (PAdd (PAdd let280!p let279!p) let282!p))
(define-fun let275!p () (Poly Int) (PMul (PMul let274!p let273!p) let1!p))
(define-fun let276!p () (Poly Int) (PNeg let275!p))
(define-fun let277!p () (Poly Int) (PAdd (PAdd let274!p let273!p) let276!p))
(define-fun let278!p () (Poly Int) (PMul let277!p let1!p))
(define-fun let269!p () (Poly Int) (PMul (PMul let268!p let267!p) let1!p))
(define-fun let270!p () (Poly Int) (PNeg let269!p))
(define-fun let271!p () (Poly Int) (PAdd (PAdd let268!p let267!p) let270!p))
(define-fun let134!p () (Poly Int) (PConst 4))
(define-fun let272!p () (Poly Int) (PMul let271!p let134!p))
(define-fun let263!p () (Poly Int) (PMul (PMul let262!p let261!p) let1!p))
(define-fun let264!p () (Poly Int) (PNeg let263!p))
(define-fun let265!p () (Poly Int) (PAdd (PAdd let262!p let261!p) let264!p))
(define-fun let127!p () (Poly Int) (PConst 8))
(define-fun let266!p () (Poly Int) (PMul let265!p let127!p))
(define-fun let257!p () (Poly Int) (PMul (PMul let256!p let255!p) let1!p))
(define-fun let258!p () (Poly Int) (PNeg let257!p))
(define-fun let259!p () (Poly Int) (PAdd (PAdd let256!p let255!p) let258!p))
(define-fun let120!p () (Poly Int) (PConst 16))
(define-fun let260!p () (Poly Int) (PMul let259!p let120!p))
(define-fun let251!p () (Poly Int) (PMul (PMul let250!p let249!p) let1!p))
(define-fun let252!p () (Poly Int) (PNeg let251!p))
(define-fun let253!p () (Poly Int) (PAdd (PAdd let250!p let249!p) let252!p))
(define-fun let113!p () (Poly Int) (PConst 32))
(define-fun let254!p () (Poly Int) (PMul let253!p let113!p))
(define-fun let245!p () (Poly Int) (PMul (PMul let244!p let243!p) let1!p))
(define-fun let246!p () (Poly Int) (PNeg let245!p))
(define-fun let247!p () (Poly Int) (PAdd (PAdd let244!p let243!p) let246!p))
(define-fun let106!p () (Poly Int) (PConst 64))
(define-fun let248!p () (Poly Int) (PMul let247!p let106!p))
(define-fun let239!p () (Poly Int) (PMul (PMul let238!p let237!p) let1!p))
(define-fun let240!p () (Poly Int) (PNeg let239!p))
(define-fun let241!p () (Poly Int) (PAdd (PAdd let238!p let237!p) let240!p))
(define-fun let99!p () (Poly Int) (PConst 128))
(define-fun let242!p () (Poly Int) (PMul let241!p let99!p))
(define-fun let233!p () (Poly Int) (PMul (PMul let232!p let231!p) let1!p))
(define-fun let234!p () (Poly Int) (PNeg let233!p))
(define-fun let235!p () (Poly Int) (PAdd (PAdd let232!p let231!p) let234!p))
(define-fun let92!p () (Poly Int) (PConst 256))
(define-fun let236!p () (Poly Int) (PMul let235!p let92!p))
(define-fun let227!p () (Poly Int) (PMul (PMul let226!p let225!p) let1!p))
(define-fun let228!p () (Poly Int) (PNeg let227!p))
(define-fun let229!p () (Poly Int) (PAdd (PAdd let226!p let225!p) let228!p))
(define-fun let85!p () (Poly Int) (PConst 512))
(define-fun let230!p () (Poly Int) (PMul let229!p let85!p))
(define-fun let221!p () (Poly Int) (PMul (PMul let220!p let219!p) let1!p))
(define-fun let222!p () (Poly Int) (PNeg let221!p))
(define-fun let223!p () (Poly Int) (PAdd (PAdd let220!p let219!p) let222!p))
(define-fun let78!p () (Poly Int) (PConst 1024))
(define-fun let224!p () (Poly Int) (PMul let223!p let78!p))
(define-fun let215!p () (Poly Int) (PMul (PMul let214!p let213!p) let1!p))
(define-fun let216!p () (Poly Int) (PNeg let215!p))
(define-fun let217!p () (Poly Int) (PAdd (PAdd let214!p let213!p) let216!p))
(define-fun let71!p () (Poly Int) (PConst 2048))
(define-fun let218!p () (Poly Int) (PMul let217!p let71!p))
(define-fun let209!p () (Poly Int) (PMul (PMul let208!p let207!p) let1!p))
(define-fun let210!p () (Poly Int) (PNeg let209!p))
(define-fun let211!p () (Poly Int) (PAdd (PAdd let208!p let207!p) let210!p))
(define-fun let64!p () (Poly Int) (PConst 4096))
(define-fun let212!p () (Poly Int) (PMul let211!p let64!p))
(define-fun let203!p () (Poly Int) (PMul (PMul let202!p let201!p) let1!p))
(define-fun let204!p () (Poly Int) (PNeg let203!p))
(define-fun let205!p () (Poly Int) (PAdd (PAdd let202!p let201!p) let204!p))
(define-fun let57!p () (Poly Int) (PConst 8192))
(define-fun let206!p () (Poly Int) (PMul let205!p let57!p))
(define-fun let197!p () (Poly Int) (PMul (PMul let196!p let195!p) let1!p))
(define-fun let198!p () (Poly Int) (PNeg let197!p))
(define-fun let199!p () (Poly Int) (PAdd (PAdd let196!p let195!p) let198!p))
(define-fun let50!p () (Poly Int) (PConst 16384))
(define-fun let200!p () (Poly Int) (PMul let199!p let50!p))
(define-fun let191!p () (Poly Int) (PMul (PMul let190!p let189!p) let1!p))
(define-fun let192!p () (Poly Int) (PNeg let191!p))
(define-fun let193!p () (Poly Int) (PAdd (PAdd let190!p let189!p) let192!p))
(define-fun let43!p () (Poly Int) (PConst 32768))
(define-fun let194!p () (Poly Int) (PMul let193!p let43!p))
(define-fun let185!p () (Poly Int) (PMul (PMul let184!p let183!p) let1!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let187!p () (Poly Int) (PAdd (PAdd let184!p let183!p) let186!p))
(define-fun let36!p () (Poly Int) (PConst 65536))
(define-fun let188!p () (Poly Int) (PMul let187!p let36!p))
(define-fun let179!p () (Poly Int) (PMul (PMul let178!p let177!p) let1!p))
(define-fun let180!p () (Poly Int) (PNeg let179!p))
(define-fun let181!p () (Poly Int) (PAdd (PAdd let178!p let177!p) let180!p))
(define-fun let29!p () (Poly Int) (PConst 131072))
(define-fun let182!p () (Poly Int) (PMul let181!p let29!p))
(define-fun let173!p () (Poly Int) (PMul (PMul let172!p let171!p) let1!p))
(define-fun let174!p () (Poly Int) (PNeg let173!p))
(define-fun let175!p () (Poly Int) (PAdd (PAdd let172!p let171!p) let174!p))
(define-fun let22!p () (Poly Int) (PConst 262144))
(define-fun let176!p () (Poly Int) (PMul let175!p let22!p))
(define-fun let167!p () (Poly Int) (PMul (PMul let166!p let165!p) let1!p))
(define-fun let168!p () (Poly Int) (PNeg let167!p))
(define-fun let169!p () (Poly Int) (PAdd (PAdd let166!p let165!p) let168!p))
(define-fun let15!p () (Poly Int) (PConst 524288))
(define-fun let170!p () (Poly Int) (PMul let169!p let15!p))
(define-fun let161!p () (Poly Int) (PMul (PMul let160!p let159!p) let1!p))
(define-fun let162!p () (Poly Int) (PNeg let161!p))
(define-fun let163!p () (Poly Int) (PAdd (PAdd let160!p let159!p) let162!p))
(define-fun let8!p () (Poly Int) (PConst 1048576))
(define-fun let164!p () (Poly Int) (PMul let163!p let8!p))
(define-fun let155!p () (Poly Int) (PMul (PMul let154!p let153!p) let1!p))
(define-fun let156!p () (Poly Int) (PNeg let155!p))
(define-fun let157!p () (Poly Int) (PAdd (PAdd let154!p let153!p) let156!p))
(define-fun let0!p () (Poly Int) (PConst 2097152))
(define-fun let158!p () (Poly Int) (PMul let157!p let0!p))
(define-fun let284!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let283!p let278!p) let272!p) let266!p) let260!p) let254!p) let248!p) let242!p) let236!p) let230!p) let224!p) let218!p) let212!p) let206!p) let200!p) let194!p) let188!p) let182!p) let176!p) let170!p) let164!p) let158!p))
(define-fun let149!p () (Poly Int) (PMul (PMul let148!p let147!p) let1!p))
(define-fun let150!p () (Poly Int) (PNeg let149!p))
(define-fun let151!p () (Poly Int) (PAdd (PAdd let148!p let147!p) let150!p))
(define-fun let143!p () (Poly Int) (PMul (PMul let142!p let141!p) let1!p))
(define-fun let144!p () (Poly Int) (PNeg let143!p))
(define-fun let145!p () (Poly Int) (PAdd (PAdd let142!p let141!p) let144!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let1!p))
(define-fun let137!p () (Poly Int) (PMul (PMul let136!p let135!p) let1!p))
(define-fun let138!p () (Poly Int) (PNeg let137!p))
(define-fun let139!p () (Poly Int) (PAdd (PAdd let136!p let135!p) let138!p))
(define-fun let140!p () (Poly Int) (PMul let139!p let134!p))
(define-fun let130!p () (Poly Int) (PMul (PMul let129!p let128!p) let1!p))
(define-fun let131!p () (Poly Int) (PNeg let130!p))
(define-fun let132!p () (Poly Int) (PAdd (PAdd let129!p let128!p) let131!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let127!p))
(define-fun let123!p () (Poly Int) (PMul (PMul let122!p let121!p) let1!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd let122!p let121!p) let124!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let120!p))
(define-fun let116!p () (Poly Int) (PMul (PMul let115!p let114!p) let1!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd let115!p let114!p) let117!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let113!p))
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
(define-fun let152!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let151!p let146!p) let140!p) let133!p) let126!p) let119!p) let112!p) let105!p) let98!p) let91!p) let84!p) let77!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit21 0)) ; native 0
(assert (< a_def_2_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit21 0)) ; native 2
(assert (< b_def_2_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit20 0)) ; native 4
(assert (< a_def_2_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit20 0)) ; native 6
(assert (< b_def_2_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit19 0)) ; native 8
(assert (< a_def_2_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit19 0)) ; native 10
(assert (< b_def_2_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit18 0)) ; native 12
(assert (< a_def_2_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit18 0)) ; native 14
(assert (< b_def_2_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit17 0)) ; native 16
(assert (< a_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit17 0)) ; native 18
(assert (< b_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit16 0)) ; native 20
(assert (< a_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit16 0)) ; native 22
(assert (< b_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit15 0)) ; native 24
(assert (< a_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit15 0)) ; native 26
(assert (< b_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit14 0)) ; native 28
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit14 0)) ; native 30
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit13 0)) ; native 32
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit13 0)) ; native 34
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit12 0)) ; native 36
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit12 0)) ; native 38
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit11 0)) ; native 40
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit11 0)) ; native 42
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit10 0)) ; native 44
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit10 0)) ; native 46
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit9 0)) ; native 48
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_2_bit9 0)) ; native 50
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit8 0)) ; native 52
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_2_bit8 0)) ; native 54
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit7 0)) ; native 56
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_2_bit7 0)) ; native 58
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit6 0)) ; native 60
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_2_bit6 0)) ; native 62
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit5 0)) ; native 64
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_2_bit5 0)) ; native 66
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit4 0)) ; native 68
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_2_bit4 0)) ; native 70
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit3 0)) ; native 72
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_2_bit3 0)) ; native 74
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit2 0)) ; native 76
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_2_bit2 0)) ; native 78
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit1 0)) ; native 80
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_2_bit1 0)) ; native 82
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit0 0)) ; native 84
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_2_bit0 0)) ; native 86
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_1_bit21 0)) ; native 88
(assert (< a_def_1_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_1_bit21 0)) ; native 90
(assert (< b_def_1_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_1_bit20 0)) ; native 92
(assert (< a_def_1_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_1_bit20 0)) ; native 94
(assert (< b_def_1_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_1_bit19 0)) ; native 96
(assert (< a_def_1_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= b_def_1_bit19 0)) ; native 98
(assert (< b_def_1_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_1_bit18 0)) ; native 100
(assert (< a_def_1_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= b_def_1_bit18 0)) ; native 102
(assert (< b_def_1_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_1_bit17 0)) ; native 104
(assert (< a_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= b_def_1_bit17 0)) ; native 106
(assert (< b_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_1_bit16 0)) ; native 108
(assert (< a_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= b_def_1_bit16 0)) ; native 110
(assert (< b_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_1_bit15 0)) ; native 112
(assert (< a_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= b_def_1_bit15 0)) ; native 114
(assert (< b_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= a_def_1_bit14 0)) ; native 116
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= b_def_1_bit14 0)) ; native 118
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_1_bit13 0)) ; native 120
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= b_def_1_bit13 0)) ; native 122
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= a_def_1_bit12 0)) ; native 124
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= b_def_1_bit12 0)) ; native 126
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= a_def_1_bit11 0)) ; native 128
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= b_def_1_bit11 0)) ; native 130
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= a_def_1_bit10 0)) ; native 132
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= b_def_1_bit10 0)) ; native 134
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= a_def_1_bit9 0)) ; native 136
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= b_def_1_bit9 0)) ; native 138
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= a_def_1_bit8 0)) ; native 140
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= b_def_1_bit8 0)) ; native 142
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= a_def_1_bit7 0)) ; native 144
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= b_def_1_bit7 0)) ; native 146
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= a_def_1_bit6 0)) ; native 148
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= b_def_1_bit6 0)) ; native 150
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= a_def_1_bit5 0)) ; native 152
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= b_def_1_bit5 0)) ; native 154
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= a_def_1_bit4 0)) ; native 156
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= b_def_1_bit4 0)) ; native 158
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= a_def_1_bit3 0)) ; native 160
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= b_def_1_bit3 0)) ; native 162
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= a_def_1_bit2 0)) ; native 164
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= b_def_1_bit2 0)) ; native 166
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= a_def_1_bit1 0)) ; native 168
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= b_def_1_bit1 0)) ; native 170
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert (>= a_def_1_bit0 0)) ; native 172
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 173
(assert (>= b_def_1_bit0 0)) ; native 174
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 175
(assert let330) ; native 176
(assert let329) ; native 177
(assert let328) ; native 178
(assert let327) ; native 179
(assert let326) ; native 180
(assert let325) ; native 181
(assert let324) ; native 182
(assert let323) ; native 183
(assert let322) ; native 184
(assert let321) ; native 185
(assert let320) ; native 186
(assert let319) ; native 187
(assert let318) ; native 188
(assert let317) ; native 189
(assert let316) ; native 190
(assert let315) ; native 191
(assert let314) ; native 192
(assert let313) ; native 193
(assert let312) ; native 194
(assert let311) ; native 195
(assert let310) ; native 196
(assert let309) ; native 197
(assert let307) ; native 198
(assert let306) ; native 199
(assert let305) ; native 200
(assert let304) ; native 201
(assert let303) ; native 202
(assert let302) ; native 203
(assert let301) ; native 204
(assert let300) ; native 205
(assert let299) ; native 206
(assert let298) ; native 207
(assert let297) ; native 208
(assert let296) ; native 209
(assert let295) ; native 210
(assert let294) ; native 211
(assert let293) ; native 212
(assert let292) ; native 213
(assert let291) ; native 214
(assert let290) ; native 215
(assert let289) ; native 216
(assert let288) ; native 217
(assert let287) ; native 218
(assert let286) ; native 219
(assert (not let285)) ; native 220
; algebraic part
(assert (eqmodP1 let279!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let273!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let267!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let261!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let255!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let249!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let243!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let237!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let231!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let225!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let219!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let213!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let207!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let201!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let195!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let189!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let183!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let177!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let171!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let165!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let159!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let153!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let280!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let274!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let268!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let262!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let256!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let250!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let244!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let238!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let232!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let226!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let220!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let214!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let208!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let202!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let196!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let190!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let184!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let178!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let172!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let166!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let160!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let154!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (not (eqmodP1 let284!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 220
(check-sat)
(exit)
