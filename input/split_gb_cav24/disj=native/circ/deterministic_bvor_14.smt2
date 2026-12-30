; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/1/1/1 other 112/0/112/0; selectors 0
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
(define-fun let0 () Int 8192)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit13)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit13)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 4096)
(define-fun let13 () Int b_def_2_bit12)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit12)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 2048)
(define-fun let24 () Int b_def_2_bit11)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit11)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 1024)
(define-fun let35 () Int b_def_2_bit10)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit10)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 512)
(define-fun let46 () Int b_def_2_bit9)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit9)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 256)
(define-fun let57 () Int b_def_2_bit8)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit8)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 128)
(define-fun let68 () Int b_def_2_bit7)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit7)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int 64)
(define-fun let79 () Int b_def_2_bit6)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int a_def_2_bit6)
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int (* let87 let78))
(define-fun let89 () Int 32)
(define-fun let90 () Int b_def_2_bit5)
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (+ let91 let1))
(define-fun let93 () Int a_def_2_bit5)
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let94 let1))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (+ let97 let1))
(define-fun let99 () Int (* let98 let89))
(define-fun let100 () Int 16)
(define-fun let101 () Int b_def_2_bit4)
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let102 let1))
(define-fun let104 () Int a_def_2_bit4)
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let105 let1))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int (+ let108 let1))
(define-fun let110 () Int (* let109 let100))
(define-fun let111 () Int 8)
(define-fun let112 () Int b_def_2_bit3)
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let113 let1))
(define-fun let115 () Int a_def_2_bit3)
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let116 let1))
(define-fun let118 () Int (* let117 let114))
(define-fun let119 () Int (- let118))
(define-fun let120 () Int (+ let119 let1))
(define-fun let121 () Int (* let120 let111))
(define-fun let122 () Int 4)
(define-fun let123 () Int b_def_2_bit2)
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let124 let1))
(define-fun let126 () Int a_def_2_bit2)
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (+ let127 let1))
(define-fun let129 () Int (* let128 let125))
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let130 let1))
(define-fun let132 () Int (* let131 let122))
(define-fun let133 () Int 2)
(define-fun let134 () Int b_def_2_bit1)
(define-fun let135 () Int (- let134))
(define-fun let136 () Int (+ let135 let1))
(define-fun let137 () Int a_def_2_bit1)
(define-fun let138 () Int (- let137))
(define-fun let139 () Int (+ let138 let1))
(define-fun let140 () Int (* let139 let136))
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (+ let141 let1))
(define-fun let143 () Int (* let142 let133))
(define-fun let144 () Int b_def_2_bit0)
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (+ let145 let1))
(define-fun let147 () Int a_def_2_bit0)
(define-fun let148 () Int (- let147))
(define-fun let149 () Int (+ let148 let1))
(define-fun let150 () Int (* let149 let146))
(define-fun let151 () Int (- let150))
(define-fun let152 () Int (+ let151 let1))
(define-fun let153 () Int (+ let152 let143 let132 let121 let110 let99 let88 let77 let66 let55 let44 let33 let22 let11))
(define-fun let154 () Int b_def_1_bit13)
(define-fun let155 () Int (- let154))
(define-fun let156 () Int (+ let155 let1))
(define-fun let157 () Int a_def_1_bit13)
(define-fun let158 () Int (- let157))
(define-fun let159 () Int (+ let158 let1))
(define-fun let160 () Int (* let159 let156))
(define-fun let161 () Int (- let160))
(define-fun let162 () Int (+ let161 let1))
(define-fun let163 () Int (* let162 let0))
(define-fun let164 () Int b_def_1_bit12)
(define-fun let165 () Int (- let164))
(define-fun let166 () Int (+ let165 let1))
(define-fun let167 () Int a_def_1_bit12)
(define-fun let168 () Int (- let167))
(define-fun let169 () Int (+ let168 let1))
(define-fun let170 () Int (* let169 let166))
(define-fun let171 () Int (- let170))
(define-fun let172 () Int (+ let171 let1))
(define-fun let173 () Int (* let172 let12))
(define-fun let174 () Int b_def_1_bit11)
(define-fun let175 () Int (- let174))
(define-fun let176 () Int (+ let175 let1))
(define-fun let177 () Int a_def_1_bit11)
(define-fun let178 () Int (- let177))
(define-fun let179 () Int (+ let178 let1))
(define-fun let180 () Int (* let179 let176))
(define-fun let181 () Int (- let180))
(define-fun let182 () Int (+ let181 let1))
(define-fun let183 () Int (* let182 let23))
(define-fun let184 () Int b_def_1_bit10)
(define-fun let185 () Int (- let184))
(define-fun let186 () Int (+ let185 let1))
(define-fun let187 () Int a_def_1_bit10)
(define-fun let188 () Int (- let187))
(define-fun let189 () Int (+ let188 let1))
(define-fun let190 () Int (* let189 let186))
(define-fun let191 () Int (- let190))
(define-fun let192 () Int (+ let191 let1))
(define-fun let193 () Int (* let192 let34))
(define-fun let194 () Int b_def_1_bit9)
(define-fun let195 () Int (- let194))
(define-fun let196 () Int (+ let195 let1))
(define-fun let197 () Int a_def_1_bit9)
(define-fun let198 () Int (- let197))
(define-fun let199 () Int (+ let198 let1))
(define-fun let200 () Int (* let199 let196))
(define-fun let201 () Int (- let200))
(define-fun let202 () Int (+ let201 let1))
(define-fun let203 () Int (* let202 let45))
(define-fun let204 () Int b_def_1_bit8)
(define-fun let205 () Int (- let204))
(define-fun let206 () Int (+ let205 let1))
(define-fun let207 () Int a_def_1_bit8)
(define-fun let208 () Int (- let207))
(define-fun let209 () Int (+ let208 let1))
(define-fun let210 () Int (* let209 let206))
(define-fun let211 () Int (- let210))
(define-fun let212 () Int (+ let211 let1))
(define-fun let213 () Int (* let212 let56))
(define-fun let214 () Int b_def_1_bit7)
(define-fun let215 () Int (- let214))
(define-fun let216 () Int (+ let215 let1))
(define-fun let217 () Int a_def_1_bit7)
(define-fun let218 () Int (- let217))
(define-fun let219 () Int (+ let218 let1))
(define-fun let220 () Int (* let219 let216))
(define-fun let221 () Int (- let220))
(define-fun let222 () Int (+ let221 let1))
(define-fun let223 () Int (* let222 let67))
(define-fun let224 () Int b_def_1_bit6)
(define-fun let225 () Int (- let224))
(define-fun let226 () Int (+ let225 let1))
(define-fun let227 () Int a_def_1_bit6)
(define-fun let228 () Int (- let227))
(define-fun let229 () Int (+ let228 let1))
(define-fun let230 () Int (* let229 let226))
(define-fun let231 () Int (- let230))
(define-fun let232 () Int (+ let231 let1))
(define-fun let233 () Int (* let232 let78))
(define-fun let234 () Int b_def_1_bit5)
(define-fun let235 () Int (- let234))
(define-fun let236 () Int (+ let235 let1))
(define-fun let237 () Int a_def_1_bit5)
(define-fun let238 () Int (- let237))
(define-fun let239 () Int (+ let238 let1))
(define-fun let240 () Int (* let239 let236))
(define-fun let241 () Int (- let240))
(define-fun let242 () Int (+ let241 let1))
(define-fun let243 () Int (* let242 let89))
(define-fun let244 () Int b_def_1_bit4)
(define-fun let245 () Int (- let244))
(define-fun let246 () Int (+ let245 let1))
(define-fun let247 () Int a_def_1_bit4)
(define-fun let248 () Int (- let247))
(define-fun let249 () Int (+ let248 let1))
(define-fun let250 () Int (* let249 let246))
(define-fun let251 () Int (- let250))
(define-fun let252 () Int (+ let251 let1))
(define-fun let253 () Int (* let252 let100))
(define-fun let254 () Int b_def_1_bit3)
(define-fun let255 () Int (- let254))
(define-fun let256 () Int (+ let255 let1))
(define-fun let257 () Int a_def_1_bit3)
(define-fun let258 () Int (- let257))
(define-fun let259 () Int (+ let258 let1))
(define-fun let260 () Int (* let259 let256))
(define-fun let261 () Int (- let260))
(define-fun let262 () Int (+ let261 let1))
(define-fun let263 () Int (* let262 let111))
(define-fun let264 () Int b_def_1_bit2)
(define-fun let265 () Int (- let264))
(define-fun let266 () Int (+ let265 let1))
(define-fun let267 () Int a_def_1_bit2)
(define-fun let268 () Int (- let267))
(define-fun let269 () Int (+ let268 let1))
(define-fun let270 () Int (* let269 let266))
(define-fun let271 () Int (- let270))
(define-fun let272 () Int (+ let271 let1))
(define-fun let273 () Int (* let272 let122))
(define-fun let274 () Int b_def_1_bit1)
(define-fun let275 () Int (- let274))
(define-fun let276 () Int (+ let275 let1))
(define-fun let277 () Int a_def_1_bit1)
(define-fun let278 () Int (- let277))
(define-fun let279 () Int (+ let278 let1))
(define-fun let280 () Int (* let279 let276))
(define-fun let281 () Int (- let280))
(define-fun let282 () Int (+ let281 let1))
(define-fun let283 () Int (* let282 let133))
(define-fun let284 () Int b_def_1_bit0)
(define-fun let285 () Int (- let284))
(define-fun let286 () Int (+ let285 let1))
(define-fun let287 () Int a_def_1_bit0)
(define-fun let288 () Int (- let287))
(define-fun let289 () Int (+ let288 let1))
(define-fun let290 () Int (* let289 let286))
(define-fun let291 () Int (- let290))
(define-fun let292 () Int (+ let291 let1))
(define-fun let293 () Int (+ let292 let283 let273 let263 let253 let243 let233 let223 let213 let203 let193 let183 let173 let163))
(define-fun let294 () Bool (= (mod (- let293 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Bool (= (mod (- let154 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Bool (= (mod (- let164 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Bool (= (mod (- let174 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let298 () Bool (= (mod (- let184 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Bool (= (mod (- let194 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let300 () Bool (= (mod (- let204 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Bool (= (mod (- let214 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let302 () Bool (= (mod (- let224 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Bool (= (mod (- let234 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let304 () Bool (= (mod (- let244 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Bool (= (mod (- let254 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Bool (= (mod (- let264 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Bool (= (mod (- let274 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Bool (= (mod (- let284 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Bool (and let308 let307 let306 let305 let304 let303 let302 let301 let300 let299 let298 let297 let296 let295))
(define-fun let310 () Bool (= (mod (- let157 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Bool (= (mod (- let167 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Bool (= (mod (- let177 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Bool (= (mod (- let187 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Bool (= (mod (- let197 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Bool (= (mod (- let207 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Bool (= (mod (- let217 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Bool (= (mod (- let227 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Bool (= (mod (- let237 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Bool (= (mod (- let247 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Bool (= (mod (- let257 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Bool (= (mod (- let267 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Bool (= (mod (- let277 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Bool (= (mod (- let287 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Bool (and let323 let322 let321 let320 let319 let318 let317 let316 let315 let314 let313 let312 let311 let310))
(define-fun let325 () Bool (and let324 let309))
(define-fun let326 () Bool (=> let325 let294))
(define-fun let327 () Bool (not let326))
(define-fun let287!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let147!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let277!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let137!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let267!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let126!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let257!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let115!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let247!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let104!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let237!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let227!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let217!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let207!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let197!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let187!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let177!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let167!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let157!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let284!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let144!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let274!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let134!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let264!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let123!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let254!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let112!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let244!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let234!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let90!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let224!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let214!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let204!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let194!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let184!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let174!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let164!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let154!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let288!p () (Poly Int) (PNeg let287!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let289!p () (Poly Int) (PAdd let288!p let1!p))
(define-fun let285!p () (Poly Int) (PNeg let284!p))
(define-fun let286!p () (Poly Int) (PAdd let285!p let1!p))
(define-fun let290!p () (Poly Int) (PMul let289!p let286!p))
(define-fun let291!p () (Poly Int) (PNeg let290!p))
(define-fun let292!p () (Poly Int) (PAdd let291!p let1!p))
(define-fun let278!p () (Poly Int) (PNeg let277!p))
(define-fun let279!p () (Poly Int) (PAdd let278!p let1!p))
(define-fun let275!p () (Poly Int) (PNeg let274!p))
(define-fun let276!p () (Poly Int) (PAdd let275!p let1!p))
(define-fun let280!p () (Poly Int) (PMul let279!p let276!p))
(define-fun let281!p () (Poly Int) (PNeg let280!p))
(define-fun let282!p () (Poly Int) (PAdd let281!p let1!p))
(define-fun let133!p () (Poly Int) (PConst 2))
(define-fun let283!p () (Poly Int) (PMul let282!p let133!p))
(define-fun let268!p () (Poly Int) (PNeg let267!p))
(define-fun let269!p () (Poly Int) (PAdd let268!p let1!p))
(define-fun let265!p () (Poly Int) (PNeg let264!p))
(define-fun let266!p () (Poly Int) (PAdd let265!p let1!p))
(define-fun let270!p () (Poly Int) (PMul let269!p let266!p))
(define-fun let271!p () (Poly Int) (PNeg let270!p))
(define-fun let272!p () (Poly Int) (PAdd let271!p let1!p))
(define-fun let122!p () (Poly Int) (PConst 4))
(define-fun let273!p () (Poly Int) (PMul let272!p let122!p))
(define-fun let258!p () (Poly Int) (PNeg let257!p))
(define-fun let259!p () (Poly Int) (PAdd let258!p let1!p))
(define-fun let255!p () (Poly Int) (PNeg let254!p))
(define-fun let256!p () (Poly Int) (PAdd let255!p let1!p))
(define-fun let260!p () (Poly Int) (PMul let259!p let256!p))
(define-fun let261!p () (Poly Int) (PNeg let260!p))
(define-fun let262!p () (Poly Int) (PAdd let261!p let1!p))
(define-fun let111!p () (Poly Int) (PConst 8))
(define-fun let263!p () (Poly Int) (PMul let262!p let111!p))
(define-fun let248!p () (Poly Int) (PNeg let247!p))
(define-fun let249!p () (Poly Int) (PAdd let248!p let1!p))
(define-fun let245!p () (Poly Int) (PNeg let244!p))
(define-fun let246!p () (Poly Int) (PAdd let245!p let1!p))
(define-fun let250!p () (Poly Int) (PMul let249!p let246!p))
(define-fun let251!p () (Poly Int) (PNeg let250!p))
(define-fun let252!p () (Poly Int) (PAdd let251!p let1!p))
(define-fun let100!p () (Poly Int) (PConst 16))
(define-fun let253!p () (Poly Int) (PMul let252!p let100!p))
(define-fun let238!p () (Poly Int) (PNeg let237!p))
(define-fun let239!p () (Poly Int) (PAdd let238!p let1!p))
(define-fun let235!p () (Poly Int) (PNeg let234!p))
(define-fun let236!p () (Poly Int) (PAdd let235!p let1!p))
(define-fun let240!p () (Poly Int) (PMul let239!p let236!p))
(define-fun let241!p () (Poly Int) (PNeg let240!p))
(define-fun let242!p () (Poly Int) (PAdd let241!p let1!p))
(define-fun let89!p () (Poly Int) (PConst 32))
(define-fun let243!p () (Poly Int) (PMul let242!p let89!p))
(define-fun let228!p () (Poly Int) (PNeg let227!p))
(define-fun let229!p () (Poly Int) (PAdd let228!p let1!p))
(define-fun let225!p () (Poly Int) (PNeg let224!p))
(define-fun let226!p () (Poly Int) (PAdd let225!p let1!p))
(define-fun let230!p () (Poly Int) (PMul let229!p let226!p))
(define-fun let231!p () (Poly Int) (PNeg let230!p))
(define-fun let232!p () (Poly Int) (PAdd let231!p let1!p))
(define-fun let78!p () (Poly Int) (PConst 64))
(define-fun let233!p () (Poly Int) (PMul let232!p let78!p))
(define-fun let218!p () (Poly Int) (PNeg let217!p))
(define-fun let219!p () (Poly Int) (PAdd let218!p let1!p))
(define-fun let215!p () (Poly Int) (PNeg let214!p))
(define-fun let216!p () (Poly Int) (PAdd let215!p let1!p))
(define-fun let220!p () (Poly Int) (PMul let219!p let216!p))
(define-fun let221!p () (Poly Int) (PNeg let220!p))
(define-fun let222!p () (Poly Int) (PAdd let221!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 128))
(define-fun let223!p () (Poly Int) (PMul let222!p let67!p))
(define-fun let208!p () (Poly Int) (PNeg let207!p))
(define-fun let209!p () (Poly Int) (PAdd let208!p let1!p))
(define-fun let205!p () (Poly Int) (PNeg let204!p))
(define-fun let206!p () (Poly Int) (PAdd let205!p let1!p))
(define-fun let210!p () (Poly Int) (PMul let209!p let206!p))
(define-fun let211!p () (Poly Int) (PNeg let210!p))
(define-fun let212!p () (Poly Int) (PAdd let211!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 256))
(define-fun let213!p () (Poly Int) (PMul let212!p let56!p))
(define-fun let198!p () (Poly Int) (PNeg let197!p))
(define-fun let199!p () (Poly Int) (PAdd let198!p let1!p))
(define-fun let195!p () (Poly Int) (PNeg let194!p))
(define-fun let196!p () (Poly Int) (PAdd let195!p let1!p))
(define-fun let200!p () (Poly Int) (PMul let199!p let196!p))
(define-fun let201!p () (Poly Int) (PNeg let200!p))
(define-fun let202!p () (Poly Int) (PAdd let201!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 512))
(define-fun let203!p () (Poly Int) (PMul let202!p let45!p))
(define-fun let188!p () (Poly Int) (PNeg let187!p))
(define-fun let189!p () (Poly Int) (PAdd let188!p let1!p))
(define-fun let185!p () (Poly Int) (PNeg let184!p))
(define-fun let186!p () (Poly Int) (PAdd let185!p let1!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let186!p))
(define-fun let191!p () (Poly Int) (PNeg let190!p))
(define-fun let192!p () (Poly Int) (PAdd let191!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 1024))
(define-fun let193!p () (Poly Int) (PMul let192!p let34!p))
(define-fun let178!p () (Poly Int) (PNeg let177!p))
(define-fun let179!p () (Poly Int) (PAdd let178!p let1!p))
(define-fun let175!p () (Poly Int) (PNeg let174!p))
(define-fun let176!p () (Poly Int) (PAdd let175!p let1!p))
(define-fun let180!p () (Poly Int) (PMul let179!p let176!p))
(define-fun let181!p () (Poly Int) (PNeg let180!p))
(define-fun let182!p () (Poly Int) (PAdd let181!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 2048))
(define-fun let183!p () (Poly Int) (PMul let182!p let23!p))
(define-fun let168!p () (Poly Int) (PNeg let167!p))
(define-fun let169!p () (Poly Int) (PAdd let168!p let1!p))
(define-fun let165!p () (Poly Int) (PNeg let164!p))
(define-fun let166!p () (Poly Int) (PAdd let165!p let1!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let166!p))
(define-fun let171!p () (Poly Int) (PNeg let170!p))
(define-fun let172!p () (Poly Int) (PAdd let171!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 4096))
(define-fun let173!p () (Poly Int) (PMul let172!p let12!p))
(define-fun let158!p () (Poly Int) (PNeg let157!p))
(define-fun let159!p () (Poly Int) (PAdd let158!p let1!p))
(define-fun let155!p () (Poly Int) (PNeg let154!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let1!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let156!p))
(define-fun let161!p () (Poly Int) (PNeg let160!p))
(define-fun let162!p () (Poly Int) (PAdd let161!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 8192))
(define-fun let163!p () (Poly Int) (PMul let162!p let0!p))
(define-fun let293!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let292!p let283!p) let273!p) let263!p) let253!p) let243!p) let233!p) let223!p) let213!p) let203!p) let193!p) let183!p) let173!p) let163!p))
(define-fun let148!p () (Poly Int) (PNeg let147!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let1!p))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let146!p () (Poly Int) (PAdd let145!p let1!p))
(define-fun let150!p () (Poly Int) (PMul let149!p let146!p))
(define-fun let151!p () (Poly Int) (PNeg let150!p))
(define-fun let152!p () (Poly Int) (PAdd let151!p let1!p))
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
(define-fun let153!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let152!p let143!p) let132!p) let121!p) let110!p) let99!p) let88!p) let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit13 0)) ; native 0
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit13 0)) ; native 2
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit12 0)) ; native 4
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit12 0)) ; native 6
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit11 0)) ; native 8
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit11 0)) ; native 10
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit10 0)) ; native 12
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit10 0)) ; native 14
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit9 0)) ; native 16
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit9 0)) ; native 18
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit8 0)) ; native 20
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit8 0)) ; native 22
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit7 0)) ; native 24
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit7 0)) ; native 26
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit6 0)) ; native 28
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit6 0)) ; native 30
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit5 0)) ; native 32
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_2_bit5 0)) ; native 34
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit4 0)) ; native 36
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_2_bit4 0)) ; native 38
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit3 0)) ; native 40
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_2_bit3 0)) ; native 42
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit2 0)) ; native 44
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_2_bit2 0)) ; native 46
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit1 0)) ; native 48
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_2_bit1 0)) ; native 50
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit0 0)) ; native 52
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_2_bit0 0)) ; native 54
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_1_bit13 0)) ; native 56
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit13 0)) ; native 58
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_1_bit12 0)) ; native 60
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit12 0)) ; native 62
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_1_bit11 0)) ; native 64
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit11 0)) ; native 66
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_1_bit10 0)) ; native 68
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit10 0)) ; native 70
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_def_1_bit9 0)) ; native 72
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit9 0)) ; native 74
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= b_def_1_bit8 0)) ; native 76
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit8 0)) ; native 78
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= b_def_1_bit7 0)) ; native 80
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit7 0)) ; native 82
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= b_def_1_bit6 0)) ; native 84
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit6 0)) ; native 86
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= b_def_1_bit5 0)) ; native 88
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit5 0)) ; native 90
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= b_def_1_bit4 0)) ; native 92
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit4 0)) ; native 94
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= b_def_1_bit3 0)) ; native 96
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit3 0)) ; native 98
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= b_def_1_bit2 0)) ; native 100
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit2 0)) ; native 102
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= b_def_1_bit1 0)) ; native 104
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit1 0)) ; native 106
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= b_def_1_bit0 0)) ; native 108
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit0 0)) ; native 110
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert let323) ; native 112
(assert let322) ; native 113
(assert let321) ; native 114
(assert let320) ; native 115
(assert let319) ; native 116
(assert let318) ; native 117
(assert let317) ; native 118
(assert let316) ; native 119
(assert let315) ; native 120
(assert let314) ; native 121
(assert let313) ; native 122
(assert let312) ; native 123
(assert let311) ; native 124
(assert let310) ; native 125
(assert let308) ; native 126
(assert let307) ; native 127
(assert let306) ; native 128
(assert let305) ; native 129
(assert let304) ; native 130
(assert let303) ; native 131
(assert let302) ; native 132
(assert let301) ; native 133
(assert let300) ; native 134
(assert let299) ; native 135
(assert let298) ; native 136
(assert let297) ; native 137
(assert let296) ; native 138
(assert let295) ; native 139
(assert (not let294)) ; native 140
; algebraic part
(assert (eqmodP1 let287!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let277!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let267!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let257!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let247!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let237!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let227!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let217!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let207!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let197!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let187!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let177!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let167!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let157!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let284!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let274!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let264!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let254!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let244!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let234!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let224!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let214!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let204!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let194!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let184!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let174!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let164!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let154!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (not (eqmodP1 let293!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 140
(check-sat)
(exit)
