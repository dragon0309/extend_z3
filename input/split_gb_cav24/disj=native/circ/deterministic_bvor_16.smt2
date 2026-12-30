; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_16.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/1/1/1 other 128/0/128/0; selectors 0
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
(declare-fun b_def_2_bit15 () Int)
(declare-fun a_def_2_bit15 () Int)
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
(declare-fun b_def_1_bit15 () Int)
(declare-fun a_def_1_bit15 () Int)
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
(define-fun let0 () Int 32768)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit15)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit15)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 16384)
(define-fun let13 () Int b_def_2_bit14)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit14)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 8192)
(define-fun let24 () Int b_def_2_bit13)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit13)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 4096)
(define-fun let35 () Int b_def_2_bit12)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit12)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 2048)
(define-fun let46 () Int b_def_2_bit11)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit11)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 1024)
(define-fun let57 () Int b_def_2_bit10)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit10)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 512)
(define-fun let68 () Int b_def_2_bit9)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit9)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int 256)
(define-fun let79 () Int b_def_2_bit8)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int a_def_2_bit8)
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int (* let87 let78))
(define-fun let89 () Int 128)
(define-fun let90 () Int b_def_2_bit7)
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (+ let91 let1))
(define-fun let93 () Int a_def_2_bit7)
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let94 let1))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (+ let97 let1))
(define-fun let99 () Int (* let98 let89))
(define-fun let100 () Int 64)
(define-fun let101 () Int b_def_2_bit6)
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let102 let1))
(define-fun let104 () Int a_def_2_bit6)
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let105 let1))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int (+ let108 let1))
(define-fun let110 () Int (* let109 let100))
(define-fun let111 () Int 32)
(define-fun let112 () Int b_def_2_bit5)
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let113 let1))
(define-fun let115 () Int a_def_2_bit5)
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let116 let1))
(define-fun let118 () Int (* let117 let114))
(define-fun let119 () Int (- let118))
(define-fun let120 () Int (+ let119 let1))
(define-fun let121 () Int (* let120 let111))
(define-fun let122 () Int 16)
(define-fun let123 () Int b_def_2_bit4)
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let124 let1))
(define-fun let126 () Int a_def_2_bit4)
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (+ let127 let1))
(define-fun let129 () Int (* let128 let125))
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let130 let1))
(define-fun let132 () Int (* let131 let122))
(define-fun let133 () Int 8)
(define-fun let134 () Int b_def_2_bit3)
(define-fun let135 () Int (- let134))
(define-fun let136 () Int (+ let135 let1))
(define-fun let137 () Int a_def_2_bit3)
(define-fun let138 () Int (- let137))
(define-fun let139 () Int (+ let138 let1))
(define-fun let140 () Int (* let139 let136))
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (+ let141 let1))
(define-fun let143 () Int (* let142 let133))
(define-fun let144 () Int 4)
(define-fun let145 () Int b_def_2_bit2)
(define-fun let146 () Int (- let145))
(define-fun let147 () Int (+ let146 let1))
(define-fun let148 () Int a_def_2_bit2)
(define-fun let149 () Int (- let148))
(define-fun let150 () Int (+ let149 let1))
(define-fun let151 () Int (* let150 let147))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let152 let1))
(define-fun let154 () Int (* let153 let144))
(define-fun let155 () Int 2)
(define-fun let156 () Int b_def_2_bit1)
(define-fun let157 () Int (- let156))
(define-fun let158 () Int (+ let157 let1))
(define-fun let159 () Int a_def_2_bit1)
(define-fun let160 () Int (- let159))
(define-fun let161 () Int (+ let160 let1))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () Int (- let162))
(define-fun let164 () Int (+ let163 let1))
(define-fun let165 () Int (* let164 let155))
(define-fun let166 () Int b_def_2_bit0)
(define-fun let167 () Int (- let166))
(define-fun let168 () Int (+ let167 let1))
(define-fun let169 () Int a_def_2_bit0)
(define-fun let170 () Int (- let169))
(define-fun let171 () Int (+ let170 let1))
(define-fun let172 () Int (* let171 let168))
(define-fun let173 () Int (- let172))
(define-fun let174 () Int (+ let173 let1))
(define-fun let175 () Int (+ let174 let165 let154 let143 let132 let121 let110 let99 let88 let77 let66 let55 let44 let33 let22 let11))
(define-fun let176 () Int b_def_1_bit15)
(define-fun let177 () Int (- let176))
(define-fun let178 () Int (+ let177 let1))
(define-fun let179 () Int a_def_1_bit15)
(define-fun let180 () Int (- let179))
(define-fun let181 () Int (+ let180 let1))
(define-fun let182 () Int (* let181 let178))
(define-fun let183 () Int (- let182))
(define-fun let184 () Int (+ let183 let1))
(define-fun let185 () Int (* let184 let0))
(define-fun let186 () Int b_def_1_bit14)
(define-fun let187 () Int (- let186))
(define-fun let188 () Int (+ let187 let1))
(define-fun let189 () Int a_def_1_bit14)
(define-fun let190 () Int (- let189))
(define-fun let191 () Int (+ let190 let1))
(define-fun let192 () Int (* let191 let188))
(define-fun let193 () Int (- let192))
(define-fun let194 () Int (+ let193 let1))
(define-fun let195 () Int (* let194 let12))
(define-fun let196 () Int b_def_1_bit13)
(define-fun let197 () Int (- let196))
(define-fun let198 () Int (+ let197 let1))
(define-fun let199 () Int a_def_1_bit13)
(define-fun let200 () Int (- let199))
(define-fun let201 () Int (+ let200 let1))
(define-fun let202 () Int (* let201 let198))
(define-fun let203 () Int (- let202))
(define-fun let204 () Int (+ let203 let1))
(define-fun let205 () Int (* let204 let23))
(define-fun let206 () Int b_def_1_bit12)
(define-fun let207 () Int (- let206))
(define-fun let208 () Int (+ let207 let1))
(define-fun let209 () Int a_def_1_bit12)
(define-fun let210 () Int (- let209))
(define-fun let211 () Int (+ let210 let1))
(define-fun let212 () Int (* let211 let208))
(define-fun let213 () Int (- let212))
(define-fun let214 () Int (+ let213 let1))
(define-fun let215 () Int (* let214 let34))
(define-fun let216 () Int b_def_1_bit11)
(define-fun let217 () Int (- let216))
(define-fun let218 () Int (+ let217 let1))
(define-fun let219 () Int a_def_1_bit11)
(define-fun let220 () Int (- let219))
(define-fun let221 () Int (+ let220 let1))
(define-fun let222 () Int (* let221 let218))
(define-fun let223 () Int (- let222))
(define-fun let224 () Int (+ let223 let1))
(define-fun let225 () Int (* let224 let45))
(define-fun let226 () Int b_def_1_bit10)
(define-fun let227 () Int (- let226))
(define-fun let228 () Int (+ let227 let1))
(define-fun let229 () Int a_def_1_bit10)
(define-fun let230 () Int (- let229))
(define-fun let231 () Int (+ let230 let1))
(define-fun let232 () Int (* let231 let228))
(define-fun let233 () Int (- let232))
(define-fun let234 () Int (+ let233 let1))
(define-fun let235 () Int (* let234 let56))
(define-fun let236 () Int b_def_1_bit9)
(define-fun let237 () Int (- let236))
(define-fun let238 () Int (+ let237 let1))
(define-fun let239 () Int a_def_1_bit9)
(define-fun let240 () Int (- let239))
(define-fun let241 () Int (+ let240 let1))
(define-fun let242 () Int (* let241 let238))
(define-fun let243 () Int (- let242))
(define-fun let244 () Int (+ let243 let1))
(define-fun let245 () Int (* let244 let67))
(define-fun let246 () Int b_def_1_bit8)
(define-fun let247 () Int (- let246))
(define-fun let248 () Int (+ let247 let1))
(define-fun let249 () Int a_def_1_bit8)
(define-fun let250 () Int (- let249))
(define-fun let251 () Int (+ let250 let1))
(define-fun let252 () Int (* let251 let248))
(define-fun let253 () Int (- let252))
(define-fun let254 () Int (+ let253 let1))
(define-fun let255 () Int (* let254 let78))
(define-fun let256 () Int b_def_1_bit7)
(define-fun let257 () Int (- let256))
(define-fun let258 () Int (+ let257 let1))
(define-fun let259 () Int a_def_1_bit7)
(define-fun let260 () Int (- let259))
(define-fun let261 () Int (+ let260 let1))
(define-fun let262 () Int (* let261 let258))
(define-fun let263 () Int (- let262))
(define-fun let264 () Int (+ let263 let1))
(define-fun let265 () Int (* let264 let89))
(define-fun let266 () Int b_def_1_bit6)
(define-fun let267 () Int (- let266))
(define-fun let268 () Int (+ let267 let1))
(define-fun let269 () Int a_def_1_bit6)
(define-fun let270 () Int (- let269))
(define-fun let271 () Int (+ let270 let1))
(define-fun let272 () Int (* let271 let268))
(define-fun let273 () Int (- let272))
(define-fun let274 () Int (+ let273 let1))
(define-fun let275 () Int (* let274 let100))
(define-fun let276 () Int b_def_1_bit5)
(define-fun let277 () Int (- let276))
(define-fun let278 () Int (+ let277 let1))
(define-fun let279 () Int a_def_1_bit5)
(define-fun let280 () Int (- let279))
(define-fun let281 () Int (+ let280 let1))
(define-fun let282 () Int (* let281 let278))
(define-fun let283 () Int (- let282))
(define-fun let284 () Int (+ let283 let1))
(define-fun let285 () Int (* let284 let111))
(define-fun let286 () Int b_def_1_bit4)
(define-fun let287 () Int (- let286))
(define-fun let288 () Int (+ let287 let1))
(define-fun let289 () Int a_def_1_bit4)
(define-fun let290 () Int (- let289))
(define-fun let291 () Int (+ let290 let1))
(define-fun let292 () Int (* let291 let288))
(define-fun let293 () Int (- let292))
(define-fun let294 () Int (+ let293 let1))
(define-fun let295 () Int (* let294 let122))
(define-fun let296 () Int b_def_1_bit3)
(define-fun let297 () Int (- let296))
(define-fun let298 () Int (+ let297 let1))
(define-fun let299 () Int a_def_1_bit3)
(define-fun let300 () Int (- let299))
(define-fun let301 () Int (+ let300 let1))
(define-fun let302 () Int (* let301 let298))
(define-fun let303 () Int (- let302))
(define-fun let304 () Int (+ let303 let1))
(define-fun let305 () Int (* let304 let133))
(define-fun let306 () Int b_def_1_bit2)
(define-fun let307 () Int (- let306))
(define-fun let308 () Int (+ let307 let1))
(define-fun let309 () Int a_def_1_bit2)
(define-fun let310 () Int (- let309))
(define-fun let311 () Int (+ let310 let1))
(define-fun let312 () Int (* let311 let308))
(define-fun let313 () Int (- let312))
(define-fun let314 () Int (+ let313 let1))
(define-fun let315 () Int (* let314 let144))
(define-fun let316 () Int b_def_1_bit1)
(define-fun let317 () Int (- let316))
(define-fun let318 () Int (+ let317 let1))
(define-fun let319 () Int a_def_1_bit1)
(define-fun let320 () Int (- let319))
(define-fun let321 () Int (+ let320 let1))
(define-fun let322 () Int (* let321 let318))
(define-fun let323 () Int (- let322))
(define-fun let324 () Int (+ let323 let1))
(define-fun let325 () Int (* let324 let155))
(define-fun let326 () Int b_def_1_bit0)
(define-fun let327 () Int (- let326))
(define-fun let328 () Int (+ let327 let1))
(define-fun let329 () Int a_def_1_bit0)
(define-fun let330 () Int (- let329))
(define-fun let331 () Int (+ let330 let1))
(define-fun let332 () Int (* let331 let328))
(define-fun let333 () Int (- let332))
(define-fun let334 () Int (+ let333 let1))
(define-fun let335 () Int (+ let334 let325 let315 let305 let295 let285 let275 let265 let255 let245 let235 let225 let215 let205 let195 let185))
(define-fun let336 () Bool (= (mod (- let335 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Bool (= (mod (- let176 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Bool (= (mod (- let186 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let339 () Bool (= (mod (- let196 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Bool (= (mod (- let206 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let341 () Bool (= (mod (- let216 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Bool (= (mod (- let226 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let343 () Bool (= (mod (- let236 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Bool (= (mod (- let246 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let345 () Bool (= (mod (- let256 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Bool (= (mod (- let266 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let347 () Bool (= (mod (- let276 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let348 () Bool (= (mod (- let286 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let349 () Bool (= (mod (- let296 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Bool (= (mod (- let306 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let351 () Bool (= (mod (- let316 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let352 () Bool (= (mod (- let326 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let353 () Bool (and let352 let351 let350 let349 let348 let347 let346 let345 let344 let343 let342 let341 let340 let339 let338 let337))
(define-fun let354 () Bool (= (mod (- let179 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Bool (= (mod (- let189 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let356 () Bool (= (mod (- let199 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let357 () Bool (= (mod (- let209 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let358 () Bool (= (mod (- let219 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let359 () Bool (= (mod (- let229 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let360 () Bool (= (mod (- let239 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let361 () Bool (= (mod (- let249 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let362 () Bool (= (mod (- let259 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let363 () Bool (= (mod (- let269 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let364 () Bool (= (mod (- let279 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Bool (= (mod (- let289 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let366 () Bool (= (mod (- let299 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let367 () Bool (= (mod (- let309 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let368 () Bool (= (mod (- let319 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let369 () Bool (= (mod (- let329 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let370 () Bool (and let369 let368 let367 let366 let365 let364 let363 let362 let361 let360 let359 let358 let357 let356 let355 let354))
(define-fun let371 () Bool (and let370 let353))
(define-fun let372 () Bool (=> let371 let336))
(define-fun let373 () Bool (not let372))
(define-fun let329!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let169!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let319!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let159!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let309!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let148!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let299!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let137!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let289!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let126!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let279!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let115!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let269!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let104!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let259!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let249!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let239!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let229!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let219!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let209!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let199!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let189!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let179!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit15))
(define-fun let326!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let166!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let316!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let156!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let306!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let145!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let296!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let134!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let286!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let123!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let276!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let112!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let266!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let256!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let90!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let246!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let236!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let226!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let216!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let206!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let196!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let186!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let176!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit15))
(define-fun let330!p () (Poly Int) (PNeg let329!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let331!p () (Poly Int) (PAdd let330!p let1!p))
(define-fun let327!p () (Poly Int) (PNeg let326!p))
(define-fun let328!p () (Poly Int) (PAdd let327!p let1!p))
(define-fun let332!p () (Poly Int) (PMul let331!p let328!p))
(define-fun let333!p () (Poly Int) (PNeg let332!p))
(define-fun let334!p () (Poly Int) (PAdd let333!p let1!p))
(define-fun let320!p () (Poly Int) (PNeg let319!p))
(define-fun let321!p () (Poly Int) (PAdd let320!p let1!p))
(define-fun let317!p () (Poly Int) (PNeg let316!p))
(define-fun let318!p () (Poly Int) (PAdd let317!p let1!p))
(define-fun let322!p () (Poly Int) (PMul let321!p let318!p))
(define-fun let323!p () (Poly Int) (PNeg let322!p))
(define-fun let324!p () (Poly Int) (PAdd let323!p let1!p))
(define-fun let155!p () (Poly Int) (PConst 2))
(define-fun let325!p () (Poly Int) (PMul let324!p let155!p))
(define-fun let310!p () (Poly Int) (PNeg let309!p))
(define-fun let311!p () (Poly Int) (PAdd let310!p let1!p))
(define-fun let307!p () (Poly Int) (PNeg let306!p))
(define-fun let308!p () (Poly Int) (PAdd let307!p let1!p))
(define-fun let312!p () (Poly Int) (PMul let311!p let308!p))
(define-fun let313!p () (Poly Int) (PNeg let312!p))
(define-fun let314!p () (Poly Int) (PAdd let313!p let1!p))
(define-fun let144!p () (Poly Int) (PConst 4))
(define-fun let315!p () (Poly Int) (PMul let314!p let144!p))
(define-fun let300!p () (Poly Int) (PNeg let299!p))
(define-fun let301!p () (Poly Int) (PAdd let300!p let1!p))
(define-fun let297!p () (Poly Int) (PNeg let296!p))
(define-fun let298!p () (Poly Int) (PAdd let297!p let1!p))
(define-fun let302!p () (Poly Int) (PMul let301!p let298!p))
(define-fun let303!p () (Poly Int) (PNeg let302!p))
(define-fun let304!p () (Poly Int) (PAdd let303!p let1!p))
(define-fun let133!p () (Poly Int) (PConst 8))
(define-fun let305!p () (Poly Int) (PMul let304!p let133!p))
(define-fun let290!p () (Poly Int) (PNeg let289!p))
(define-fun let291!p () (Poly Int) (PAdd let290!p let1!p))
(define-fun let287!p () (Poly Int) (PNeg let286!p))
(define-fun let288!p () (Poly Int) (PAdd let287!p let1!p))
(define-fun let292!p () (Poly Int) (PMul let291!p let288!p))
(define-fun let293!p () (Poly Int) (PNeg let292!p))
(define-fun let294!p () (Poly Int) (PAdd let293!p let1!p))
(define-fun let122!p () (Poly Int) (PConst 16))
(define-fun let295!p () (Poly Int) (PMul let294!p let122!p))
(define-fun let280!p () (Poly Int) (PNeg let279!p))
(define-fun let281!p () (Poly Int) (PAdd let280!p let1!p))
(define-fun let277!p () (Poly Int) (PNeg let276!p))
(define-fun let278!p () (Poly Int) (PAdd let277!p let1!p))
(define-fun let282!p () (Poly Int) (PMul let281!p let278!p))
(define-fun let283!p () (Poly Int) (PNeg let282!p))
(define-fun let284!p () (Poly Int) (PAdd let283!p let1!p))
(define-fun let111!p () (Poly Int) (PConst 32))
(define-fun let285!p () (Poly Int) (PMul let284!p let111!p))
(define-fun let270!p () (Poly Int) (PNeg let269!p))
(define-fun let271!p () (Poly Int) (PAdd let270!p let1!p))
(define-fun let267!p () (Poly Int) (PNeg let266!p))
(define-fun let268!p () (Poly Int) (PAdd let267!p let1!p))
(define-fun let272!p () (Poly Int) (PMul let271!p let268!p))
(define-fun let273!p () (Poly Int) (PNeg let272!p))
(define-fun let274!p () (Poly Int) (PAdd let273!p let1!p))
(define-fun let100!p () (Poly Int) (PConst 64))
(define-fun let275!p () (Poly Int) (PMul let274!p let100!p))
(define-fun let260!p () (Poly Int) (PNeg let259!p))
(define-fun let261!p () (Poly Int) (PAdd let260!p let1!p))
(define-fun let257!p () (Poly Int) (PNeg let256!p))
(define-fun let258!p () (Poly Int) (PAdd let257!p let1!p))
(define-fun let262!p () (Poly Int) (PMul let261!p let258!p))
(define-fun let263!p () (Poly Int) (PNeg let262!p))
(define-fun let264!p () (Poly Int) (PAdd let263!p let1!p))
(define-fun let89!p () (Poly Int) (PConst 128))
(define-fun let265!p () (Poly Int) (PMul let264!p let89!p))
(define-fun let250!p () (Poly Int) (PNeg let249!p))
(define-fun let251!p () (Poly Int) (PAdd let250!p let1!p))
(define-fun let247!p () (Poly Int) (PNeg let246!p))
(define-fun let248!p () (Poly Int) (PAdd let247!p let1!p))
(define-fun let252!p () (Poly Int) (PMul let251!p let248!p))
(define-fun let253!p () (Poly Int) (PNeg let252!p))
(define-fun let254!p () (Poly Int) (PAdd let253!p let1!p))
(define-fun let78!p () (Poly Int) (PConst 256))
(define-fun let255!p () (Poly Int) (PMul let254!p let78!p))
(define-fun let240!p () (Poly Int) (PNeg let239!p))
(define-fun let241!p () (Poly Int) (PAdd let240!p let1!p))
(define-fun let237!p () (Poly Int) (PNeg let236!p))
(define-fun let238!p () (Poly Int) (PAdd let237!p let1!p))
(define-fun let242!p () (Poly Int) (PMul let241!p let238!p))
(define-fun let243!p () (Poly Int) (PNeg let242!p))
(define-fun let244!p () (Poly Int) (PAdd let243!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 512))
(define-fun let245!p () (Poly Int) (PMul let244!p let67!p))
(define-fun let230!p () (Poly Int) (PNeg let229!p))
(define-fun let231!p () (Poly Int) (PAdd let230!p let1!p))
(define-fun let227!p () (Poly Int) (PNeg let226!p))
(define-fun let228!p () (Poly Int) (PAdd let227!p let1!p))
(define-fun let232!p () (Poly Int) (PMul let231!p let228!p))
(define-fun let233!p () (Poly Int) (PNeg let232!p))
(define-fun let234!p () (Poly Int) (PAdd let233!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 1024))
(define-fun let235!p () (Poly Int) (PMul let234!p let56!p))
(define-fun let220!p () (Poly Int) (PNeg let219!p))
(define-fun let221!p () (Poly Int) (PAdd let220!p let1!p))
(define-fun let217!p () (Poly Int) (PNeg let216!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let1!p))
(define-fun let222!p () (Poly Int) (PMul let221!p let218!p))
(define-fun let223!p () (Poly Int) (PNeg let222!p))
(define-fun let224!p () (Poly Int) (PAdd let223!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 2048))
(define-fun let225!p () (Poly Int) (PMul let224!p let45!p))
(define-fun let210!p () (Poly Int) (PNeg let209!p))
(define-fun let211!p () (Poly Int) (PAdd let210!p let1!p))
(define-fun let207!p () (Poly Int) (PNeg let206!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let1!p))
(define-fun let212!p () (Poly Int) (PMul let211!p let208!p))
(define-fun let213!p () (Poly Int) (PNeg let212!p))
(define-fun let214!p () (Poly Int) (PAdd let213!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 4096))
(define-fun let215!p () (Poly Int) (PMul let214!p let34!p))
(define-fun let200!p () (Poly Int) (PNeg let199!p))
(define-fun let201!p () (Poly Int) (PAdd let200!p let1!p))
(define-fun let197!p () (Poly Int) (PNeg let196!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let1!p))
(define-fun let202!p () (Poly Int) (PMul let201!p let198!p))
(define-fun let203!p () (Poly Int) (PNeg let202!p))
(define-fun let204!p () (Poly Int) (PAdd let203!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 8192))
(define-fun let205!p () (Poly Int) (PMul let204!p let23!p))
(define-fun let190!p () (Poly Int) (PNeg let189!p))
(define-fun let191!p () (Poly Int) (PAdd let190!p let1!p))
(define-fun let187!p () (Poly Int) (PNeg let186!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let1!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let188!p))
(define-fun let193!p () (Poly Int) (PNeg let192!p))
(define-fun let194!p () (Poly Int) (PAdd let193!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 16384))
(define-fun let195!p () (Poly Int) (PMul let194!p let12!p))
(define-fun let180!p () (Poly Int) (PNeg let179!p))
(define-fun let181!p () (Poly Int) (PAdd let180!p let1!p))
(define-fun let177!p () (Poly Int) (PNeg let176!p))
(define-fun let178!p () (Poly Int) (PAdd let177!p let1!p))
(define-fun let182!p () (Poly Int) (PMul let181!p let178!p))
(define-fun let183!p () (Poly Int) (PNeg let182!p))
(define-fun let184!p () (Poly Int) (PAdd let183!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 32768))
(define-fun let185!p () (Poly Int) (PMul let184!p let0!p))
(define-fun let335!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let334!p let325!p) let315!p) let305!p) let295!p) let285!p) let275!p) let265!p) let255!p) let245!p) let235!p) let225!p) let215!p) let205!p) let195!p) let185!p))
(define-fun let170!p () (Poly Int) (PNeg let169!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let1!p))
(define-fun let167!p () (Poly Int) (PNeg let166!p))
(define-fun let168!p () (Poly Int) (PAdd let167!p let1!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let168!p))
(define-fun let173!p () (Poly Int) (PNeg let172!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let1!p))
(define-fun let160!p () (Poly Int) (PNeg let159!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let1!p))
(define-fun let157!p () (Poly Int) (PNeg let156!p))
(define-fun let158!p () (Poly Int) (PAdd let157!p let1!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let163!p () (Poly Int) (PNeg let162!p))
(define-fun let164!p () (Poly Int) (PAdd let163!p let1!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let155!p))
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
(define-fun let175!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let174!p let165!p) let154!p) let143!p) let132!p) let121!p) let110!p) let99!p) let88!p) let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit15 0)) ; native 0
(assert (< b_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit15 0)) ; native 2
(assert (< a_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit14 0)) ; native 4
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit14 0)) ; native 6
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit13 0)) ; native 8
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit13 0)) ; native 10
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit12 0)) ; native 12
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit12 0)) ; native 14
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit11 0)) ; native 16
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit11 0)) ; native 18
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit10 0)) ; native 20
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit10 0)) ; native 22
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit9 0)) ; native 24
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit9 0)) ; native 26
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit8 0)) ; native 28
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit8 0)) ; native 30
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit7 0)) ; native 32
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_2_bit7 0)) ; native 34
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit6 0)) ; native 36
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_2_bit6 0)) ; native 38
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit5 0)) ; native 40
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_2_bit5 0)) ; native 42
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit4 0)) ; native 44
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_2_bit4 0)) ; native 46
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit3 0)) ; native 48
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_2_bit3 0)) ; native 50
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit2 0)) ; native 52
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_2_bit2 0)) ; native 54
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit1 0)) ; native 56
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_2_bit1 0)) ; native 58
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_2_bit0 0)) ; native 60
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_2_bit0 0)) ; native 62
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_1_bit15 0)) ; native 64
(assert (< b_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit15 0)) ; native 66
(assert (< a_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_1_bit14 0)) ; native 68
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit14 0)) ; native 70
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_def_1_bit13 0)) ; native 72
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit13 0)) ; native 74
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= b_def_1_bit12 0)) ; native 76
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit12 0)) ; native 78
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= b_def_1_bit11 0)) ; native 80
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit11 0)) ; native 82
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= b_def_1_bit10 0)) ; native 84
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit10 0)) ; native 86
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= b_def_1_bit9 0)) ; native 88
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit9 0)) ; native 90
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= b_def_1_bit8 0)) ; native 92
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit8 0)) ; native 94
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= b_def_1_bit7 0)) ; native 96
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit7 0)) ; native 98
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= b_def_1_bit6 0)) ; native 100
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit6 0)) ; native 102
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= b_def_1_bit5 0)) ; native 104
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit5 0)) ; native 106
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= b_def_1_bit4 0)) ; native 108
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit4 0)) ; native 110
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= b_def_1_bit3 0)) ; native 112
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= a_def_1_bit3 0)) ; native 114
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= b_def_1_bit2 0)) ; native 116
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= a_def_1_bit2 0)) ; native 118
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= b_def_1_bit1 0)) ; native 120
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= a_def_1_bit1 0)) ; native 122
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= b_def_1_bit0 0)) ; native 124
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= a_def_1_bit0 0)) ; native 126
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert let369) ; native 128
(assert let368) ; native 129
(assert let367) ; native 130
(assert let366) ; native 131
(assert let365) ; native 132
(assert let364) ; native 133
(assert let363) ; native 134
(assert let362) ; native 135
(assert let361) ; native 136
(assert let360) ; native 137
(assert let359) ; native 138
(assert let358) ; native 139
(assert let357) ; native 140
(assert let356) ; native 141
(assert let355) ; native 142
(assert let354) ; native 143
(assert let352) ; native 144
(assert let351) ; native 145
(assert let350) ; native 146
(assert let349) ; native 147
(assert let348) ; native 148
(assert let347) ; native 149
(assert let346) ; native 150
(assert let345) ; native 151
(assert let344) ; native 152
(assert let343) ; native 153
(assert let342) ; native 154
(assert let341) ; native 155
(assert let340) ; native 156
(assert let339) ; native 157
(assert let338) ; native 158
(assert let337) ; native 159
(assert (not let336)) ; native 160
; algebraic part
(assert (eqmodP1 let329!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let319!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let309!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let299!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let289!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let279!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let269!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let259!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let249!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let239!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let229!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let219!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let209!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let199!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let189!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let179!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let326!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let316!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let306!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let296!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let286!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let276!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let266!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let256!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let246!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let236!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let226!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let216!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let206!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let196!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let186!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let176!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (not (eqmodP1 let335!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 160
(check-sat)
(exit)
