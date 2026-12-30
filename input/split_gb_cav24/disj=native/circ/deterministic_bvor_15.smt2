; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/1/1/1 other 120/0/120/0; selectors 0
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
(declare-fun b_def_2_bit14 () Int)
(declare-fun a_def_2_bit14 () Int)
(declare-fun b_def_2_bit13 () Int)
(declare-fun a_def_2_bit13 () Int)
(declare-fun b_def_2_bit12 () Int)
(declare-fun a_def_2_bit12 () Int)
(declare-fun b_def_2_bit11 () Int)
(declare-fun a_def_2_bit11 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun a_def_2_bit10 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit14 () Int)
(declare-fun a_def_1_bit14 () Int)
(declare-fun b_def_1_bit13 () Int)
(declare-fun a_def_1_bit13 () Int)
(declare-fun b_def_1_bit12 () Int)
(declare-fun a_def_1_bit12 () Int)
(declare-fun b_def_1_bit11 () Int)
(declare-fun a_def_1_bit11 () Int)
(declare-fun b_def_1_bit10 () Int)
(declare-fun a_def_1_bit10 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 16384)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit14)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit14)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 8192)
(define-fun let13 () Int b_def_2_bit13)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit13)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 4096)
(define-fun let24 () Int b_def_2_bit12)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit12)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 2048)
(define-fun let35 () Int b_def_2_bit11)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit11)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 1024)
(define-fun let46 () Int b_def_2_bit10)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit10)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 512)
(define-fun let57 () Int b_def_2_bit9)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit9)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 256)
(define-fun let68 () Int b_def_2_bit8)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit8)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int 128)
(define-fun let79 () Int b_def_2_bit7)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int a_def_2_bit7)
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int (* let87 let78))
(define-fun let89 () Int 64)
(define-fun let90 () Int b_def_2_bit6)
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (+ let91 let1))
(define-fun let93 () Int a_def_2_bit6)
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let94 let1))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (+ let97 let1))
(define-fun let99 () Int (* let98 let89))
(define-fun let100 () Int 32)
(define-fun let101 () Int b_def_2_bit5)
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let102 let1))
(define-fun let104 () Int a_def_2_bit5)
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let105 let1))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int (+ let108 let1))
(define-fun let110 () Int (* let109 let100))
(define-fun let111 () Int 16)
(define-fun let112 () Int b_def_2_bit4)
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let113 let1))
(define-fun let115 () Int a_def_2_bit4)
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let116 let1))
(define-fun let118 () Int (* let117 let114))
(define-fun let119 () Int (- let118))
(define-fun let120 () Int (+ let119 let1))
(define-fun let121 () Int (* let120 let111))
(define-fun let122 () Int 8)
(define-fun let123 () Int b_def_2_bit3)
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let124 let1))
(define-fun let126 () Int a_def_2_bit3)
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (+ let127 let1))
(define-fun let129 () Int (* let128 let125))
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let130 let1))
(define-fun let132 () Int (* let131 let122))
(define-fun let133 () Int 4)
(define-fun let134 () Int b_def_2_bit2)
(define-fun let135 () Int (- let134))
(define-fun let136 () Int (+ let135 let1))
(define-fun let137 () Int a_def_2_bit2)
(define-fun let138 () Int (- let137))
(define-fun let139 () Int (+ let138 let1))
(define-fun let140 () Int (* let139 let136))
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (+ let141 let1))
(define-fun let143 () Int (* let142 let133))
(define-fun let144 () Int 2)
(define-fun let145 () Int b_def_2_bit1)
(define-fun let146 () Int (- let145))
(define-fun let147 () Int (+ let146 let1))
(define-fun let148 () Int a_def_2_bit1)
(define-fun let149 () Int (- let148))
(define-fun let150 () Int (+ let149 let1))
(define-fun let151 () Int (* let150 let147))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let152 let1))
(define-fun let154 () Int (* let153 let144))
(define-fun let155 () Int b_def_2_bit0)
(define-fun let156 () Int (- let155))
(define-fun let157 () Int (+ let156 let1))
(define-fun let158 () Int a_def_2_bit0)
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (+ let159 let1))
(define-fun let161 () Int (* let160 let157))
(define-fun let162 () Int (- let161))
(define-fun let163 () Int (+ let162 let1))
(define-fun let164 () Int (+ let163 let154 let143 let132 let121 let110 let99 let88 let77 let66 let55 let44 let33 let22 let11))
(define-fun let165 () Int b_def_1_bit14)
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (+ let166 let1))
(define-fun let168 () Int a_def_1_bit14)
(define-fun let169 () Int (- let168))
(define-fun let170 () Int (+ let169 let1))
(define-fun let171 () Int (* let170 let167))
(define-fun let172 () Int (- let171))
(define-fun let173 () Int (+ let172 let1))
(define-fun let174 () Int (* let173 let0))
(define-fun let175 () Int b_def_1_bit13)
(define-fun let176 () Int (- let175))
(define-fun let177 () Int (+ let176 let1))
(define-fun let178 () Int a_def_1_bit13)
(define-fun let179 () Int (- let178))
(define-fun let180 () Int (+ let179 let1))
(define-fun let181 () Int (* let180 let177))
(define-fun let182 () Int (- let181))
(define-fun let183 () Int (+ let182 let1))
(define-fun let184 () Int (* let183 let12))
(define-fun let185 () Int b_def_1_bit12)
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (+ let186 let1))
(define-fun let188 () Int a_def_1_bit12)
(define-fun let189 () Int (- let188))
(define-fun let190 () Int (+ let189 let1))
(define-fun let191 () Int (* let190 let187))
(define-fun let192 () Int (- let191))
(define-fun let193 () Int (+ let192 let1))
(define-fun let194 () Int (* let193 let23))
(define-fun let195 () Int b_def_1_bit11)
(define-fun let196 () Int (- let195))
(define-fun let197 () Int (+ let196 let1))
(define-fun let198 () Int a_def_1_bit11)
(define-fun let199 () Int (- let198))
(define-fun let200 () Int (+ let199 let1))
(define-fun let201 () Int (* let200 let197))
(define-fun let202 () Int (- let201))
(define-fun let203 () Int (+ let202 let1))
(define-fun let204 () Int (* let203 let34))
(define-fun let205 () Int b_def_1_bit10)
(define-fun let206 () Int (- let205))
(define-fun let207 () Int (+ let206 let1))
(define-fun let208 () Int a_def_1_bit10)
(define-fun let209 () Int (- let208))
(define-fun let210 () Int (+ let209 let1))
(define-fun let211 () Int (* let210 let207))
(define-fun let212 () Int (- let211))
(define-fun let213 () Int (+ let212 let1))
(define-fun let214 () Int (* let213 let45))
(define-fun let215 () Int b_def_1_bit9)
(define-fun let216 () Int (- let215))
(define-fun let217 () Int (+ let216 let1))
(define-fun let218 () Int a_def_1_bit9)
(define-fun let219 () Int (- let218))
(define-fun let220 () Int (+ let219 let1))
(define-fun let221 () Int (* let220 let217))
(define-fun let222 () Int (- let221))
(define-fun let223 () Int (+ let222 let1))
(define-fun let224 () Int (* let223 let56))
(define-fun let225 () Int b_def_1_bit8)
(define-fun let226 () Int (- let225))
(define-fun let227 () Int (+ let226 let1))
(define-fun let228 () Int a_def_1_bit8)
(define-fun let229 () Int (- let228))
(define-fun let230 () Int (+ let229 let1))
(define-fun let231 () Int (* let230 let227))
(define-fun let232 () Int (- let231))
(define-fun let233 () Int (+ let232 let1))
(define-fun let234 () Int (* let233 let67))
(define-fun let235 () Int b_def_1_bit7)
(define-fun let236 () Int (- let235))
(define-fun let237 () Int (+ let236 let1))
(define-fun let238 () Int a_def_1_bit7)
(define-fun let239 () Int (- let238))
(define-fun let240 () Int (+ let239 let1))
(define-fun let241 () Int (* let240 let237))
(define-fun let242 () Int (- let241))
(define-fun let243 () Int (+ let242 let1))
(define-fun let244 () Int (* let243 let78))
(define-fun let245 () Int b_def_1_bit6)
(define-fun let246 () Int (- let245))
(define-fun let247 () Int (+ let246 let1))
(define-fun let248 () Int a_def_1_bit6)
(define-fun let249 () Int (- let248))
(define-fun let250 () Int (+ let249 let1))
(define-fun let251 () Int (* let250 let247))
(define-fun let252 () Int (- let251))
(define-fun let253 () Int (+ let252 let1))
(define-fun let254 () Int (* let253 let89))
(define-fun let255 () Int b_def_1_bit5)
(define-fun let256 () Int (- let255))
(define-fun let257 () Int (+ let256 let1))
(define-fun let258 () Int a_def_1_bit5)
(define-fun let259 () Int (- let258))
(define-fun let260 () Int (+ let259 let1))
(define-fun let261 () Int (* let260 let257))
(define-fun let262 () Int (- let261))
(define-fun let263 () Int (+ let262 let1))
(define-fun let264 () Int (* let263 let100))
(define-fun let265 () Int b_def_1_bit4)
(define-fun let266 () Int (- let265))
(define-fun let267 () Int (+ let266 let1))
(define-fun let268 () Int a_def_1_bit4)
(define-fun let269 () Int (- let268))
(define-fun let270 () Int (+ let269 let1))
(define-fun let271 () Int (* let270 let267))
(define-fun let272 () Int (- let271))
(define-fun let273 () Int (+ let272 let1))
(define-fun let274 () Int (* let273 let111))
(define-fun let275 () Int b_def_1_bit3)
(define-fun let276 () Int (- let275))
(define-fun let277 () Int (+ let276 let1))
(define-fun let278 () Int a_def_1_bit3)
(define-fun let279 () Int (- let278))
(define-fun let280 () Int (+ let279 let1))
(define-fun let281 () Int (* let280 let277))
(define-fun let282 () Int (- let281))
(define-fun let283 () Int (+ let282 let1))
(define-fun let284 () Int (* let283 let122))
(define-fun let285 () Int b_def_1_bit2)
(define-fun let286 () Int (- let285))
(define-fun let287 () Int (+ let286 let1))
(define-fun let288 () Int a_def_1_bit2)
(define-fun let289 () Int (- let288))
(define-fun let290 () Int (+ let289 let1))
(define-fun let291 () Int (* let290 let287))
(define-fun let292 () Int (- let291))
(define-fun let293 () Int (+ let292 let1))
(define-fun let294 () Int (* let293 let133))
(define-fun let295 () Int b_def_1_bit1)
(define-fun let296 () Int (- let295))
(define-fun let297 () Int (+ let296 let1))
(define-fun let298 () Int a_def_1_bit1)
(define-fun let299 () Int (- let298))
(define-fun let300 () Int (+ let299 let1))
(define-fun let301 () Int (* let300 let297))
(define-fun let302 () Int (- let301))
(define-fun let303 () Int (+ let302 let1))
(define-fun let304 () Int (* let303 let144))
(define-fun let305 () Int b_def_1_bit0)
(define-fun let306 () Int (- let305))
(define-fun let307 () Int (+ let306 let1))
(define-fun let308 () Int a_def_1_bit0)
(define-fun let309 () Int (- let308))
(define-fun let310 () Int (+ let309 let1))
(define-fun let311 () Int (* let310 let307))
(define-fun let312 () Int (- let311))
(define-fun let313 () Int (+ let312 let1))
(define-fun let314 () Int (+ let313 let304 let294 let284 let274 let264 let254 let244 let234 let224 let214 let204 let194 let184 let174))
(define-fun let315 () Bool (= (mod (- let314 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Bool (= (mod (- let165 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Bool (= (mod (- let175 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Bool (= (mod (- let185 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Bool (= (mod (- let195 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Bool (= (mod (- let205 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Bool (= (mod (- let215 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Bool (= (mod (- let225 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Bool (= (mod (- let235 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Bool (= (mod (- let245 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Bool (= (mod (- let255 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Bool (= (mod (- let265 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Bool (= (mod (- let275 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Bool (= (mod (- let285 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () Bool (= (mod (- let295 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Bool (= (mod (- let305 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Bool (and let330 let329 let328 let327 let326 let325 let324 let323 let322 let321 let320 let319 let318 let317 let316))
(define-fun let332 () Bool (= (mod (- let168 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let333 () Bool (= (mod (- let178 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Bool (= (mod (- let188 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let335 () Bool (= (mod (- let198 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Bool (= (mod (- let208 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Bool (= (mod (- let218 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Bool (= (mod (- let228 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let339 () Bool (= (mod (- let238 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Bool (= (mod (- let248 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let341 () Bool (= (mod (- let258 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Bool (= (mod (- let268 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let343 () Bool (= (mod (- let278 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Bool (= (mod (- let288 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let345 () Bool (= (mod (- let298 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Bool (= (mod (- let308 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let347 () Bool (and let346 let345 let344 let343 let342 let341 let340 let339 let338 let337 let336 let335 let334 let333 let332))
(define-fun let348 () Bool (and let347 let331))
(define-fun let349 () Bool (=> let348 let315))
(define-fun let350 () Bool (not let349))
(define-fun let308!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let158!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let298!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let148!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let288!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let137!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let278!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let126!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let268!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let115!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let258!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let104!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let248!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let238!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let228!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let218!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let208!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let198!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let188!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let178!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let168!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let305!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let155!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let295!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let145!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let285!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let134!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let275!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let123!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let265!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let112!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let255!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let245!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let90!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let235!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let225!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let215!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let205!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let195!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let185!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let175!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let165!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let309!p () (Poly Int) (PNeg let308!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let310!p () (Poly Int) (PAdd let309!p let1!p))
(define-fun let306!p () (Poly Int) (PNeg let305!p))
(define-fun let307!p () (Poly Int) (PAdd let306!p let1!p))
(define-fun let311!p () (Poly Int) (PMul let310!p let307!p))
(define-fun let312!p () (Poly Int) (PNeg let311!p))
(define-fun let313!p () (Poly Int) (PAdd let312!p let1!p))
(define-fun let299!p () (Poly Int) (PNeg let298!p))
(define-fun let300!p () (Poly Int) (PAdd let299!p let1!p))
(define-fun let296!p () (Poly Int) (PNeg let295!p))
(define-fun let297!p () (Poly Int) (PAdd let296!p let1!p))
(define-fun let301!p () (Poly Int) (PMul let300!p let297!p))
(define-fun let302!p () (Poly Int) (PNeg let301!p))
(define-fun let303!p () (Poly Int) (PAdd let302!p let1!p))
(define-fun let144!p () (Poly Int) (PConst 2))
(define-fun let304!p () (Poly Int) (PMul let303!p let144!p))
(define-fun let289!p () (Poly Int) (PNeg let288!p))
(define-fun let290!p () (Poly Int) (PAdd let289!p let1!p))
(define-fun let286!p () (Poly Int) (PNeg let285!p))
(define-fun let287!p () (Poly Int) (PAdd let286!p let1!p))
(define-fun let291!p () (Poly Int) (PMul let290!p let287!p))
(define-fun let292!p () (Poly Int) (PNeg let291!p))
(define-fun let293!p () (Poly Int) (PAdd let292!p let1!p))
(define-fun let133!p () (Poly Int) (PConst 4))
(define-fun let294!p () (Poly Int) (PMul let293!p let133!p))
(define-fun let279!p () (Poly Int) (PNeg let278!p))
(define-fun let280!p () (Poly Int) (PAdd let279!p let1!p))
(define-fun let276!p () (Poly Int) (PNeg let275!p))
(define-fun let277!p () (Poly Int) (PAdd let276!p let1!p))
(define-fun let281!p () (Poly Int) (PMul let280!p let277!p))
(define-fun let282!p () (Poly Int) (PNeg let281!p))
(define-fun let283!p () (Poly Int) (PAdd let282!p let1!p))
(define-fun let122!p () (Poly Int) (PConst 8))
(define-fun let284!p () (Poly Int) (PMul let283!p let122!p))
(define-fun let269!p () (Poly Int) (PNeg let268!p))
(define-fun let270!p () (Poly Int) (PAdd let269!p let1!p))
(define-fun let266!p () (Poly Int) (PNeg let265!p))
(define-fun let267!p () (Poly Int) (PAdd let266!p let1!p))
(define-fun let271!p () (Poly Int) (PMul let270!p let267!p))
(define-fun let272!p () (Poly Int) (PNeg let271!p))
(define-fun let273!p () (Poly Int) (PAdd let272!p let1!p))
(define-fun let111!p () (Poly Int) (PConst 16))
(define-fun let274!p () (Poly Int) (PMul let273!p let111!p))
(define-fun let259!p () (Poly Int) (PNeg let258!p))
(define-fun let260!p () (Poly Int) (PAdd let259!p let1!p))
(define-fun let256!p () (Poly Int) (PNeg let255!p))
(define-fun let257!p () (Poly Int) (PAdd let256!p let1!p))
(define-fun let261!p () (Poly Int) (PMul let260!p let257!p))
(define-fun let262!p () (Poly Int) (PNeg let261!p))
(define-fun let263!p () (Poly Int) (PAdd let262!p let1!p))
(define-fun let100!p () (Poly Int) (PConst 32))
(define-fun let264!p () (Poly Int) (PMul let263!p let100!p))
(define-fun let249!p () (Poly Int) (PNeg let248!p))
(define-fun let250!p () (Poly Int) (PAdd let249!p let1!p))
(define-fun let246!p () (Poly Int) (PNeg let245!p))
(define-fun let247!p () (Poly Int) (PAdd let246!p let1!p))
(define-fun let251!p () (Poly Int) (PMul let250!p let247!p))
(define-fun let252!p () (Poly Int) (PNeg let251!p))
(define-fun let253!p () (Poly Int) (PAdd let252!p let1!p))
(define-fun let89!p () (Poly Int) (PConst 64))
(define-fun let254!p () (Poly Int) (PMul let253!p let89!p))
(define-fun let239!p () (Poly Int) (PNeg let238!p))
(define-fun let240!p () (Poly Int) (PAdd let239!p let1!p))
(define-fun let236!p () (Poly Int) (PNeg let235!p))
(define-fun let237!p () (Poly Int) (PAdd let236!p let1!p))
(define-fun let241!p () (Poly Int) (PMul let240!p let237!p))
(define-fun let242!p () (Poly Int) (PNeg let241!p))
(define-fun let243!p () (Poly Int) (PAdd let242!p let1!p))
(define-fun let78!p () (Poly Int) (PConst 128))
(define-fun let244!p () (Poly Int) (PMul let243!p let78!p))
(define-fun let229!p () (Poly Int) (PNeg let228!p))
(define-fun let230!p () (Poly Int) (PAdd let229!p let1!p))
(define-fun let226!p () (Poly Int) (PNeg let225!p))
(define-fun let227!p () (Poly Int) (PAdd let226!p let1!p))
(define-fun let231!p () (Poly Int) (PMul let230!p let227!p))
(define-fun let232!p () (Poly Int) (PNeg let231!p))
(define-fun let233!p () (Poly Int) (PAdd let232!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 256))
(define-fun let234!p () (Poly Int) (PMul let233!p let67!p))
(define-fun let219!p () (Poly Int) (PNeg let218!p))
(define-fun let220!p () (Poly Int) (PAdd let219!p let1!p))
(define-fun let216!p () (Poly Int) (PNeg let215!p))
(define-fun let217!p () (Poly Int) (PAdd let216!p let1!p))
(define-fun let221!p () (Poly Int) (PMul let220!p let217!p))
(define-fun let222!p () (Poly Int) (PNeg let221!p))
(define-fun let223!p () (Poly Int) (PAdd let222!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 512))
(define-fun let224!p () (Poly Int) (PMul let223!p let56!p))
(define-fun let209!p () (Poly Int) (PNeg let208!p))
(define-fun let210!p () (Poly Int) (PAdd let209!p let1!p))
(define-fun let206!p () (Poly Int) (PNeg let205!p))
(define-fun let207!p () (Poly Int) (PAdd let206!p let1!p))
(define-fun let211!p () (Poly Int) (PMul let210!p let207!p))
(define-fun let212!p () (Poly Int) (PNeg let211!p))
(define-fun let213!p () (Poly Int) (PAdd let212!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 1024))
(define-fun let214!p () (Poly Int) (PMul let213!p let45!p))
(define-fun let199!p () (Poly Int) (PNeg let198!p))
(define-fun let200!p () (Poly Int) (PAdd let199!p let1!p))
(define-fun let196!p () (Poly Int) (PNeg let195!p))
(define-fun let197!p () (Poly Int) (PAdd let196!p let1!p))
(define-fun let201!p () (Poly Int) (PMul let200!p let197!p))
(define-fun let202!p () (Poly Int) (PNeg let201!p))
(define-fun let203!p () (Poly Int) (PAdd let202!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 2048))
(define-fun let204!p () (Poly Int) (PMul let203!p let34!p))
(define-fun let189!p () (Poly Int) (PNeg let188!p))
(define-fun let190!p () (Poly Int) (PAdd let189!p let1!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let187!p () (Poly Int) (PAdd let186!p let1!p))
(define-fun let191!p () (Poly Int) (PMul let190!p let187!p))
(define-fun let192!p () (Poly Int) (PNeg let191!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 4096))
(define-fun let194!p () (Poly Int) (PMul let193!p let23!p))
(define-fun let179!p () (Poly Int) (PNeg let178!p))
(define-fun let180!p () (Poly Int) (PAdd let179!p let1!p))
(define-fun let176!p () (Poly Int) (PNeg let175!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let1!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let177!p))
(define-fun let182!p () (Poly Int) (PNeg let181!p))
(define-fun let183!p () (Poly Int) (PAdd let182!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 8192))
(define-fun let184!p () (Poly Int) (PMul let183!p let12!p))
(define-fun let169!p () (Poly Int) (PNeg let168!p))
(define-fun let170!p () (Poly Int) (PAdd let169!p let1!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let167!p () (Poly Int) (PAdd let166!p let1!p))
(define-fun let171!p () (Poly Int) (PMul let170!p let167!p))
(define-fun let172!p () (Poly Int) (PNeg let171!p))
(define-fun let173!p () (Poly Int) (PAdd let172!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 16384))
(define-fun let174!p () (Poly Int) (PMul let173!p let0!p))
(define-fun let314!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let313!p let304!p) let294!p) let284!p) let274!p) let264!p) let254!p) let244!p) let234!p) let224!p) let214!p) let204!p) let194!p) let184!p) let174!p))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let1!p))
(define-fun let156!p () (Poly Int) (PNeg let155!p))
(define-fun let157!p () (Poly Int) (PAdd let156!p let1!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let157!p))
(define-fun let162!p () (Poly Int) (PNeg let161!p))
(define-fun let163!p () (Poly Int) (PAdd let162!p let1!p))
(define-fun let149!p () (Poly Int) (PNeg let148!p))
(define-fun let150!p () (Poly Int) (PAdd let149!p let1!p))
(define-fun let146!p () (Poly Int) (PNeg let145!p))
(define-fun let147!p () (Poly Int) (PAdd let146!p let1!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let147!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let1!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let144!p))
(define-fun let138!p () (Poly Int) (PNeg let137!p))
(define-fun let139!p () (Poly Int) (PAdd let138!p let1!p))
(define-fun let135!p () (Poly Int) (PNeg let134!p))
(define-fun let136!p () (Poly Int) (PAdd let135!p let1!p))
(define-fun let140!p () (Poly Int) (PMul let139!p let136!p))
(define-fun let141!p () (Poly Int) (PNeg let140!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let1!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let133!p))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let1!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let1!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let125!p))
(define-fun let130!p () (Poly Int) (PNeg let129!p))
(define-fun let131!p () (Poly Int) (PAdd let130!p let1!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let122!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let1!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let1!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let114!p))
(define-fun let119!p () (Poly Int) (PNeg let118!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let1!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let111!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let1!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let1!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let108!p () (Poly Int) (PNeg let107!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let1!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let100!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let1!p))
(define-fun let91!p () (Poly Int) (PNeg let90!p))
(define-fun let92!p () (Poly Int) (PAdd let91!p let1!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let92!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let1!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let89!p))
(define-fun let83!p () (Poly Int) (PNeg let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let1!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let1!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let81!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let1!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let78!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let1!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let1!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let70!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let1!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let67!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let1!p))
(define-fun let58!p () (Poly Int) (PNeg let57!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let1!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let59!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let1!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let56!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let1!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let45!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let1!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let34!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let23!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let1!p))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let1!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let12!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let164!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let163!p let154!p) let143!p) let132!p) let121!p) let110!p) let99!p) let88!p) let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit14 0)) ; native 0
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit14 0)) ; native 2
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit13 0)) ; native 4
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit13 0)) ; native 6
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit12 0)) ; native 8
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit12 0)) ; native 10
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit11 0)) ; native 12
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit11 0)) ; native 14
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit10 0)) ; native 16
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit10 0)) ; native 18
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit9 0)) ; native 20
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit9 0)) ; native 22
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit8 0)) ; native 24
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit8 0)) ; native 26
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit7 0)) ; native 28
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit7 0)) ; native 30
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit6 0)) ; native 32
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_2_bit6 0)) ; native 34
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit5 0)) ; native 36
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_2_bit5 0)) ; native 38
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit4 0)) ; native 40
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_2_bit4 0)) ; native 42
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit3 0)) ; native 44
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_2_bit3 0)) ; native 46
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit2 0)) ; native 48
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_2_bit2 0)) ; native 50
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit1 0)) ; native 52
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_2_bit1 0)) ; native 54
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit0 0)) ; native 56
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_2_bit0 0)) ; native 58
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_1_bit14 0)) ; native 60
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit14 0)) ; native 62
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_1_bit13 0)) ; native 64
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit13 0)) ; native 66
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_1_bit12 0)) ; native 68
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit12 0)) ; native 70
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_def_1_bit11 0)) ; native 72
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit11 0)) ; native 74
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= b_def_1_bit10 0)) ; native 76
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit10 0)) ; native 78
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= b_def_1_bit9 0)) ; native 80
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit9 0)) ; native 82
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= b_def_1_bit8 0)) ; native 84
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit8 0)) ; native 86
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= b_def_1_bit7 0)) ; native 88
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit7 0)) ; native 90
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= b_def_1_bit6 0)) ; native 92
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit6 0)) ; native 94
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= b_def_1_bit5 0)) ; native 96
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit5 0)) ; native 98
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= b_def_1_bit4 0)) ; native 100
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit4 0)) ; native 102
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= b_def_1_bit3 0)) ; native 104
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit3 0)) ; native 106
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= b_def_1_bit2 0)) ; native 108
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit2 0)) ; native 110
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= b_def_1_bit1 0)) ; native 112
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= a_def_1_bit1 0)) ; native 114
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= b_def_1_bit0 0)) ; native 116
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= a_def_1_bit0 0)) ; native 118
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert let346) ; native 120
(assert let345) ; native 121
(assert let344) ; native 122
(assert let343) ; native 123
(assert let342) ; native 124
(assert let341) ; native 125
(assert let340) ; native 126
(assert let339) ; native 127
(assert let338) ; native 128
(assert let337) ; native 129
(assert let336) ; native 130
(assert let335) ; native 131
(assert let334) ; native 132
(assert let333) ; native 133
(assert let332) ; native 134
(assert let330) ; native 135
(assert let329) ; native 136
(assert let328) ; native 137
(assert let327) ; native 138
(assert let326) ; native 139
(assert let325) ; native 140
(assert let324) ; native 141
(assert let323) ; native 142
(assert let322) ; native 143
(assert let321) ; native 144
(assert let320) ; native 145
(assert let319) ; native 146
(assert let318) ; native 147
(assert let317) ; native 148
(assert let316) ; native 149
(assert (not let315)) ; native 150
; algebraic part
(assert (eqmodP1 let308!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let298!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let288!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let278!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let268!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let258!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let248!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let238!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let228!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let218!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let208!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let198!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let188!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let178!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let168!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let305!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let295!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let285!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let275!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let265!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let255!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let245!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let235!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let225!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let215!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let205!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let195!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let185!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let175!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let165!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (not (eqmodP1 let314!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 150
(check-sat)
(exit)
