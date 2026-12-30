; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_28.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 56/56/56/56 disj 0/0/0/0 neg 1/1/1/1 other 224/0/224/0; selectors 0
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
(declare-fun a_def_2_bit27 () Int)
(declare-fun b_def_2_bit27 () Int)
(declare-fun a_def_2_bit26 () Int)
(declare-fun b_def_2_bit26 () Int)
(declare-fun a_def_2_bit25 () Int)
(declare-fun b_def_2_bit25 () Int)
(declare-fun a_def_2_bit24 () Int)
(declare-fun b_def_2_bit24 () Int)
(declare-fun a_def_2_bit23 () Int)
(declare-fun b_def_2_bit23 () Int)
(declare-fun a_def_2_bit22 () Int)
(declare-fun b_def_2_bit22 () Int)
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
(declare-fun a_def_1_bit27 () Int)
(declare-fun b_def_1_bit27 () Int)
(declare-fun a_def_1_bit26 () Int)
(declare-fun b_def_1_bit26 () Int)
(declare-fun a_def_1_bit25 () Int)
(declare-fun b_def_1_bit25 () Int)
(declare-fun a_def_1_bit24 () Int)
(declare-fun b_def_1_bit24 () Int)
(declare-fun a_def_1_bit23 () Int)
(declare-fun b_def_1_bit23 () Int)
(declare-fun a_def_1_bit22 () Int)
(declare-fun b_def_1_bit22 () Int)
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
(define-fun let0 () Int 134217728)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit27)
(define-fun let3 () Int b_def_2_bit27)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 67108864)
(define-fun let9 () Int a_def_2_bit26)
(define-fun let10 () Int b_def_2_bit26)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 33554432)
(define-fun let16 () Int a_def_2_bit25)
(define-fun let17 () Int b_def_2_bit25)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 16777216)
(define-fun let23 () Int a_def_2_bit24)
(define-fun let24 () Int b_def_2_bit24)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 8388608)
(define-fun let30 () Int a_def_2_bit23)
(define-fun let31 () Int b_def_2_bit23)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 4194304)
(define-fun let37 () Int a_def_2_bit22)
(define-fun let38 () Int b_def_2_bit22)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 2097152)
(define-fun let44 () Int a_def_2_bit21)
(define-fun let45 () Int b_def_2_bit21)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 1048576)
(define-fun let51 () Int a_def_2_bit20)
(define-fun let52 () Int b_def_2_bit20)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 524288)
(define-fun let58 () Int a_def_2_bit19)
(define-fun let59 () Int b_def_2_bit19)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 262144)
(define-fun let65 () Int a_def_2_bit18)
(define-fun let66 () Int b_def_2_bit18)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int 131072)
(define-fun let72 () Int a_def_2_bit17)
(define-fun let73 () Int b_def_2_bit17)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Int 65536)
(define-fun let79 () Int a_def_2_bit16)
(define-fun let80 () Int b_def_2_bit16)
(define-fun let81 () Int (* let80 let79 let1))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let80 let79 let82))
(define-fun let84 () Int (* let83 let78))
(define-fun let85 () Int 32768)
(define-fun let86 () Int a_def_2_bit15)
(define-fun let87 () Int b_def_2_bit15)
(define-fun let88 () Int (* let87 let86 let1))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let87 let86 let89))
(define-fun let91 () Int (* let90 let85))
(define-fun let92 () Int 16384)
(define-fun let93 () Int a_def_2_bit14)
(define-fun let94 () Int b_def_2_bit14)
(define-fun let95 () Int (* let94 let93 let1))
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let94 let93 let96))
(define-fun let98 () Int (* let97 let92))
(define-fun let99 () Int 8192)
(define-fun let100 () Int a_def_2_bit13)
(define-fun let101 () Int b_def_2_bit13)
(define-fun let102 () Int (* let101 let100 let1))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (+ let101 let100 let103))
(define-fun let105 () Int (* let104 let99))
(define-fun let106 () Int 4096)
(define-fun let107 () Int a_def_2_bit12)
(define-fun let108 () Int b_def_2_bit12)
(define-fun let109 () Int (* let108 let107 let1))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let108 let107 let110))
(define-fun let112 () Int (* let111 let106))
(define-fun let113 () Int 2048)
(define-fun let114 () Int a_def_2_bit11)
(define-fun let115 () Int b_def_2_bit11)
(define-fun let116 () Int (* let115 let114 let1))
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (+ let115 let114 let117))
(define-fun let119 () Int (* let118 let113))
(define-fun let120 () Int 1024)
(define-fun let121 () Int a_def_2_bit10)
(define-fun let122 () Int b_def_2_bit10)
(define-fun let123 () Int (* let122 let121 let1))
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let122 let121 let124))
(define-fun let126 () Int (* let125 let120))
(define-fun let127 () Int 512)
(define-fun let128 () Int a_def_2_bit9)
(define-fun let129 () Int b_def_2_bit9)
(define-fun let130 () Int (* let129 let128 let1))
(define-fun let131 () Int (- let130))
(define-fun let132 () Int (+ let129 let128 let131))
(define-fun let133 () Int (* let132 let127))
(define-fun let134 () Int 256)
(define-fun let135 () Int a_def_2_bit8)
(define-fun let136 () Int b_def_2_bit8)
(define-fun let137 () Int (* let136 let135 let1))
(define-fun let138 () Int (- let137))
(define-fun let139 () Int (+ let136 let135 let138))
(define-fun let140 () Int (* let139 let134))
(define-fun let141 () Int 128)
(define-fun let142 () Int a_def_2_bit7)
(define-fun let143 () Int b_def_2_bit7)
(define-fun let144 () Int (* let143 let142 let1))
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (+ let143 let142 let145))
(define-fun let147 () Int (* let146 let141))
(define-fun let148 () Int 64)
(define-fun let149 () Int a_def_2_bit6)
(define-fun let150 () Int b_def_2_bit6)
(define-fun let151 () Int (* let150 let149 let1))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let150 let149 let152))
(define-fun let154 () Int (* let153 let148))
(define-fun let155 () Int 32)
(define-fun let156 () Int a_def_2_bit5)
(define-fun let157 () Int b_def_2_bit5)
(define-fun let158 () Int (* let157 let156 let1))
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (+ let157 let156 let159))
(define-fun let161 () Int (* let160 let155))
(define-fun let162 () Int 16)
(define-fun let163 () Int a_def_2_bit4)
(define-fun let164 () Int b_def_2_bit4)
(define-fun let165 () Int (* let164 let163 let1))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (+ let164 let163 let166))
(define-fun let168 () Int (* let167 let162))
(define-fun let169 () Int 8)
(define-fun let170 () Int a_def_2_bit3)
(define-fun let171 () Int b_def_2_bit3)
(define-fun let172 () Int (* let171 let170 let1))
(define-fun let173 () Int (- let172))
(define-fun let174 () Int (+ let171 let170 let173))
(define-fun let175 () Int (* let174 let169))
(define-fun let176 () Int 4)
(define-fun let177 () Int a_def_2_bit2)
(define-fun let178 () Int b_def_2_bit2)
(define-fun let179 () Int (* let178 let177 let1))
(define-fun let180 () Int (- let179))
(define-fun let181 () Int (+ let178 let177 let180))
(define-fun let182 () Int (* let181 let176))
(define-fun let183 () Int a_def_2_bit1)
(define-fun let184 () Int b_def_2_bit1)
(define-fun let185 () Int (* let184 let183 let1))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (+ let184 let183 let186))
(define-fun let188 () Int (* let187 let1))
(define-fun let189 () Int a_def_2_bit0)
(define-fun let190 () Int b_def_2_bit0)
(define-fun let191 () Int (* let190 let189 let1))
(define-fun let192 () Int (- let191))
(define-fun let193 () Int (+ let190 let189 let192))
(define-fun let194 () Int (+ let193 let188 let182 let175 let168 let161 let154 let147 let140 let133 let126 let119 let112 let105 let98 let91 let84 let77 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let195 () Int a_def_1_bit27)
(define-fun let196 () Int b_def_1_bit27)
(define-fun let197 () Int (* let196 let195 let1))
(define-fun let198 () Int (- let197))
(define-fun let199 () Int (+ let196 let195 let198))
(define-fun let200 () Int (* let199 let0))
(define-fun let201 () Int a_def_1_bit26)
(define-fun let202 () Int b_def_1_bit26)
(define-fun let203 () Int (* let202 let201 let1))
(define-fun let204 () Int (- let203))
(define-fun let205 () Int (+ let202 let201 let204))
(define-fun let206 () Int (* let205 let8))
(define-fun let207 () Int a_def_1_bit25)
(define-fun let208 () Int b_def_1_bit25)
(define-fun let209 () Int (* let208 let207 let1))
(define-fun let210 () Int (- let209))
(define-fun let211 () Int (+ let208 let207 let210))
(define-fun let212 () Int (* let211 let15))
(define-fun let213 () Int a_def_1_bit24)
(define-fun let214 () Int b_def_1_bit24)
(define-fun let215 () Int (* let214 let213 let1))
(define-fun let216 () Int (- let215))
(define-fun let217 () Int (+ let214 let213 let216))
(define-fun let218 () Int (* let217 let22))
(define-fun let219 () Int a_def_1_bit23)
(define-fun let220 () Int b_def_1_bit23)
(define-fun let221 () Int (* let220 let219 let1))
(define-fun let222 () Int (- let221))
(define-fun let223 () Int (+ let220 let219 let222))
(define-fun let224 () Int (* let223 let29))
(define-fun let225 () Int a_def_1_bit22)
(define-fun let226 () Int b_def_1_bit22)
(define-fun let227 () Int (* let226 let225 let1))
(define-fun let228 () Int (- let227))
(define-fun let229 () Int (+ let226 let225 let228))
(define-fun let230 () Int (* let229 let36))
(define-fun let231 () Int a_def_1_bit21)
(define-fun let232 () Int b_def_1_bit21)
(define-fun let233 () Int (* let232 let231 let1))
(define-fun let234 () Int (- let233))
(define-fun let235 () Int (+ let232 let231 let234))
(define-fun let236 () Int (* let235 let43))
(define-fun let237 () Int a_def_1_bit20)
(define-fun let238 () Int b_def_1_bit20)
(define-fun let239 () Int (* let238 let237 let1))
(define-fun let240 () Int (- let239))
(define-fun let241 () Int (+ let238 let237 let240))
(define-fun let242 () Int (* let241 let50))
(define-fun let243 () Int a_def_1_bit19)
(define-fun let244 () Int b_def_1_bit19)
(define-fun let245 () Int (* let244 let243 let1))
(define-fun let246 () Int (- let245))
(define-fun let247 () Int (+ let244 let243 let246))
(define-fun let248 () Int (* let247 let57))
(define-fun let249 () Int a_def_1_bit18)
(define-fun let250 () Int b_def_1_bit18)
(define-fun let251 () Int (* let250 let249 let1))
(define-fun let252 () Int (- let251))
(define-fun let253 () Int (+ let250 let249 let252))
(define-fun let254 () Int (* let253 let64))
(define-fun let255 () Int a_def_1_bit17)
(define-fun let256 () Int b_def_1_bit17)
(define-fun let257 () Int (* let256 let255 let1))
(define-fun let258 () Int (- let257))
(define-fun let259 () Int (+ let256 let255 let258))
(define-fun let260 () Int (* let259 let71))
(define-fun let261 () Int a_def_1_bit16)
(define-fun let262 () Int b_def_1_bit16)
(define-fun let263 () Int (* let262 let261 let1))
(define-fun let264 () Int (- let263))
(define-fun let265 () Int (+ let262 let261 let264))
(define-fun let266 () Int (* let265 let78))
(define-fun let267 () Int a_def_1_bit15)
(define-fun let268 () Int b_def_1_bit15)
(define-fun let269 () Int (* let268 let267 let1))
(define-fun let270 () Int (- let269))
(define-fun let271 () Int (+ let268 let267 let270))
(define-fun let272 () Int (* let271 let85))
(define-fun let273 () Int a_def_1_bit14)
(define-fun let274 () Int b_def_1_bit14)
(define-fun let275 () Int (* let274 let273 let1))
(define-fun let276 () Int (- let275))
(define-fun let277 () Int (+ let274 let273 let276))
(define-fun let278 () Int (* let277 let92))
(define-fun let279 () Int a_def_1_bit13)
(define-fun let280 () Int b_def_1_bit13)
(define-fun let281 () Int (* let280 let279 let1))
(define-fun let282 () Int (- let281))
(define-fun let283 () Int (+ let280 let279 let282))
(define-fun let284 () Int (* let283 let99))
(define-fun let285 () Int a_def_1_bit12)
(define-fun let286 () Int b_def_1_bit12)
(define-fun let287 () Int (* let286 let285 let1))
(define-fun let288 () Int (- let287))
(define-fun let289 () Int (+ let286 let285 let288))
(define-fun let290 () Int (* let289 let106))
(define-fun let291 () Int a_def_1_bit11)
(define-fun let292 () Int b_def_1_bit11)
(define-fun let293 () Int (* let292 let291 let1))
(define-fun let294 () Int (- let293))
(define-fun let295 () Int (+ let292 let291 let294))
(define-fun let296 () Int (* let295 let113))
(define-fun let297 () Int a_def_1_bit10)
(define-fun let298 () Int b_def_1_bit10)
(define-fun let299 () Int (* let298 let297 let1))
(define-fun let300 () Int (- let299))
(define-fun let301 () Int (+ let298 let297 let300))
(define-fun let302 () Int (* let301 let120))
(define-fun let303 () Int a_def_1_bit9)
(define-fun let304 () Int b_def_1_bit9)
(define-fun let305 () Int (* let304 let303 let1))
(define-fun let306 () Int (- let305))
(define-fun let307 () Int (+ let304 let303 let306))
(define-fun let308 () Int (* let307 let127))
(define-fun let309 () Int a_def_1_bit8)
(define-fun let310 () Int b_def_1_bit8)
(define-fun let311 () Int (* let310 let309 let1))
(define-fun let312 () Int (- let311))
(define-fun let313 () Int (+ let310 let309 let312))
(define-fun let314 () Int (* let313 let134))
(define-fun let315 () Int a_def_1_bit7)
(define-fun let316 () Int b_def_1_bit7)
(define-fun let317 () Int (* let316 let315 let1))
(define-fun let318 () Int (- let317))
(define-fun let319 () Int (+ let316 let315 let318))
(define-fun let320 () Int (* let319 let141))
(define-fun let321 () Int a_def_1_bit6)
(define-fun let322 () Int b_def_1_bit6)
(define-fun let323 () Int (* let322 let321 let1))
(define-fun let324 () Int (- let323))
(define-fun let325 () Int (+ let322 let321 let324))
(define-fun let326 () Int (* let325 let148))
(define-fun let327 () Int a_def_1_bit5)
(define-fun let328 () Int b_def_1_bit5)
(define-fun let329 () Int (* let328 let327 let1))
(define-fun let330 () Int (- let329))
(define-fun let331 () Int (+ let328 let327 let330))
(define-fun let332 () Int (* let331 let155))
(define-fun let333 () Int a_def_1_bit4)
(define-fun let334 () Int b_def_1_bit4)
(define-fun let335 () Int (* let334 let333 let1))
(define-fun let336 () Int (- let335))
(define-fun let337 () Int (+ let334 let333 let336))
(define-fun let338 () Int (* let337 let162))
(define-fun let339 () Int a_def_1_bit3)
(define-fun let340 () Int b_def_1_bit3)
(define-fun let341 () Int (* let340 let339 let1))
(define-fun let342 () Int (- let341))
(define-fun let343 () Int (+ let340 let339 let342))
(define-fun let344 () Int (* let343 let169))
(define-fun let345 () Int a_def_1_bit2)
(define-fun let346 () Int b_def_1_bit2)
(define-fun let347 () Int (* let346 let345 let1))
(define-fun let348 () Int (- let347))
(define-fun let349 () Int (+ let346 let345 let348))
(define-fun let350 () Int (* let349 let176))
(define-fun let351 () Int a_def_1_bit1)
(define-fun let352 () Int b_def_1_bit1)
(define-fun let353 () Int (* let352 let351 let1))
(define-fun let354 () Int (- let353))
(define-fun let355 () Int (+ let352 let351 let354))
(define-fun let356 () Int (* let355 let1))
(define-fun let357 () Int a_def_1_bit0)
(define-fun let358 () Int b_def_1_bit0)
(define-fun let359 () Int (* let358 let357 let1))
(define-fun let360 () Int (- let359))
(define-fun let361 () Int (+ let358 let357 let360))
(define-fun let362 () Int (+ let361 let356 let350 let344 let338 let332 let326 let320 let314 let308 let302 let296 let290 let284 let278 let272 let266 let260 let254 let248 let242 let236 let230 let224 let218 let212 let206 let200))
(define-fun let363 () Bool (= (mod (- let362 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let364 () Bool (= (mod (- let196 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Bool (= (mod (- let202 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let366 () Bool (= (mod (- let208 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let367 () Bool (= (mod (- let214 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let368 () Bool (= (mod (- let220 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let369 () Bool (= (mod (- let226 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let370 () Bool (= (mod (- let232 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let371 () Bool (= (mod (- let238 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let372 () Bool (= (mod (- let244 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let373 () Bool (= (mod (- let250 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let374 () Bool (= (mod (- let256 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let375 () Bool (= (mod (- let262 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let376 () Bool (= (mod (- let268 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let377 () Bool (= (mod (- let274 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let378 () Bool (= (mod (- let280 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let379 () Bool (= (mod (- let286 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let380 () Bool (= (mod (- let292 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let381 () Bool (= (mod (- let298 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let382 () Bool (= (mod (- let304 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let383 () Bool (= (mod (- let310 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let384 () Bool (= (mod (- let316 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let385 () Bool (= (mod (- let322 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let386 () Bool (= (mod (- let328 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let387 () Bool (= (mod (- let334 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let388 () Bool (= (mod (- let340 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let389 () Bool (= (mod (- let346 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let390 () Bool (= (mod (- let352 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let391 () Bool (= (mod (- let358 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let392 () Bool (and let391 let390 let389 let388 let387 let386 let385 let384 let383 let382 let381 let380 let379 let378 let377 let376 let375 let374 let373 let372 let371 let370 let369 let368 let367 let366 let365 let364))
(define-fun let393 () Bool (= (mod (- let195 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let394 () Bool (= (mod (- let201 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let395 () Bool (= (mod (- let207 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let396 () Bool (= (mod (- let213 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let397 () Bool (= (mod (- let219 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let398 () Bool (= (mod (- let225 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let399 () Bool (= (mod (- let231 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let400 () Bool (= (mod (- let237 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let401 () Bool (= (mod (- let243 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let402 () Bool (= (mod (- let249 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let403 () Bool (= (mod (- let255 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let404 () Bool (= (mod (- let261 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let405 () Bool (= (mod (- let267 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let406 () Bool (= (mod (- let273 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let407 () Bool (= (mod (- let279 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let408 () Bool (= (mod (- let285 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let409 () Bool (= (mod (- let291 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let410 () Bool (= (mod (- let297 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let411 () Bool (= (mod (- let303 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let412 () Bool (= (mod (- let309 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let413 () Bool (= (mod (- let315 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let414 () Bool (= (mod (- let321 let149) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let415 () Bool (= (mod (- let327 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let416 () Bool (= (mod (- let333 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let417 () Bool (= (mod (- let339 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let418 () Bool (= (mod (- let345 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let419 () Bool (= (mod (- let351 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let420 () Bool (= (mod (- let357 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let421 () Bool (and let420 let419 let418 let417 let416 let415 let414 let413 let412 let411 let410 let409 let408 let407 let406 let405 let404 let403 let402 let401 let400 let399 let398 let397 let396 let395 let394 let393))
(define-fun let422 () Bool (and let421 let392))
(define-fun let423 () Bool (=> let422 let363))
(define-fun let424 () Bool (not let423))
(define-fun let357!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let189!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let351!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let183!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let345!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let177!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let339!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let170!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let333!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let163!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let327!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let156!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let321!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let149!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let315!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let142!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let309!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let135!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let303!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let128!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let297!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let121!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let291!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let114!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let285!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let107!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let279!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let100!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let273!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let267!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let86!p () (Poly Int) (PConst a_def_2_bit15))
(define-fun let261!p () (Poly Int) (PConst a_def_1_bit16))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit16))
(define-fun let255!p () (Poly Int) (PConst a_def_1_bit17))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit17))
(define-fun let249!p () (Poly Int) (PConst a_def_1_bit18))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit18))
(define-fun let243!p () (Poly Int) (PConst a_def_1_bit19))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit19))
(define-fun let237!p () (Poly Int) (PConst a_def_1_bit20))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit20))
(define-fun let231!p () (Poly Int) (PConst a_def_1_bit21))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit21))
(define-fun let225!p () (Poly Int) (PConst a_def_1_bit22))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit22))
(define-fun let219!p () (Poly Int) (PConst a_def_1_bit23))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit23))
(define-fun let213!p () (Poly Int) (PConst a_def_1_bit24))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit24))
(define-fun let207!p () (Poly Int) (PConst a_def_1_bit25))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit25))
(define-fun let201!p () (Poly Int) (PConst a_def_1_bit26))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit26))
(define-fun let195!p () (Poly Int) (PConst a_def_1_bit27))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit27))
(define-fun let358!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let190!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let352!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let184!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let346!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let178!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let340!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let171!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let334!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let164!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let328!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let157!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let322!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let150!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let316!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let143!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let310!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let136!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let304!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let129!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let298!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let122!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let292!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let115!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let286!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let108!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let280!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let101!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let274!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let94!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let268!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let87!p () (Poly Int) (PConst b_def_2_bit15))
(define-fun let262!p () (Poly Int) (PConst b_def_1_bit16))
(define-fun let80!p () (Poly Int) (PConst b_def_2_bit16))
(define-fun let256!p () (Poly Int) (PConst b_def_1_bit17))
(define-fun let73!p () (Poly Int) (PConst b_def_2_bit17))
(define-fun let250!p () (Poly Int) (PConst b_def_1_bit18))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit18))
(define-fun let244!p () (Poly Int) (PConst b_def_1_bit19))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit19))
(define-fun let238!p () (Poly Int) (PConst b_def_1_bit20))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit20))
(define-fun let232!p () (Poly Int) (PConst b_def_1_bit21))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit21))
(define-fun let226!p () (Poly Int) (PConst b_def_1_bit22))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit22))
(define-fun let220!p () (Poly Int) (PConst b_def_1_bit23))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit23))
(define-fun let214!p () (Poly Int) (PConst b_def_1_bit24))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit24))
(define-fun let208!p () (Poly Int) (PConst b_def_1_bit25))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit25))
(define-fun let202!p () (Poly Int) (PConst b_def_1_bit26))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit26))
(define-fun let196!p () (Poly Int) (PConst b_def_1_bit27))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit27))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let359!p () (Poly Int) (PMul (PMul let358!p let357!p) let1!p))
(define-fun let360!p () (Poly Int) (PNeg let359!p))
(define-fun let361!p () (Poly Int) (PAdd (PAdd let358!p let357!p) let360!p))
(define-fun let353!p () (Poly Int) (PMul (PMul let352!p let351!p) let1!p))
(define-fun let354!p () (Poly Int) (PNeg let353!p))
(define-fun let355!p () (Poly Int) (PAdd (PAdd let352!p let351!p) let354!p))
(define-fun let356!p () (Poly Int) (PMul let355!p let1!p))
(define-fun let347!p () (Poly Int) (PMul (PMul let346!p let345!p) let1!p))
(define-fun let348!p () (Poly Int) (PNeg let347!p))
(define-fun let349!p () (Poly Int) (PAdd (PAdd let346!p let345!p) let348!p))
(define-fun let176!p () (Poly Int) (PConst 4))
(define-fun let350!p () (Poly Int) (PMul let349!p let176!p))
(define-fun let341!p () (Poly Int) (PMul (PMul let340!p let339!p) let1!p))
(define-fun let342!p () (Poly Int) (PNeg let341!p))
(define-fun let343!p () (Poly Int) (PAdd (PAdd let340!p let339!p) let342!p))
(define-fun let169!p () (Poly Int) (PConst 8))
(define-fun let344!p () (Poly Int) (PMul let343!p let169!p))
(define-fun let335!p () (Poly Int) (PMul (PMul let334!p let333!p) let1!p))
(define-fun let336!p () (Poly Int) (PNeg let335!p))
(define-fun let337!p () (Poly Int) (PAdd (PAdd let334!p let333!p) let336!p))
(define-fun let162!p () (Poly Int) (PConst 16))
(define-fun let338!p () (Poly Int) (PMul let337!p let162!p))
(define-fun let329!p () (Poly Int) (PMul (PMul let328!p let327!p) let1!p))
(define-fun let330!p () (Poly Int) (PNeg let329!p))
(define-fun let331!p () (Poly Int) (PAdd (PAdd let328!p let327!p) let330!p))
(define-fun let155!p () (Poly Int) (PConst 32))
(define-fun let332!p () (Poly Int) (PMul let331!p let155!p))
(define-fun let323!p () (Poly Int) (PMul (PMul let322!p let321!p) let1!p))
(define-fun let324!p () (Poly Int) (PNeg let323!p))
(define-fun let325!p () (Poly Int) (PAdd (PAdd let322!p let321!p) let324!p))
(define-fun let148!p () (Poly Int) (PConst 64))
(define-fun let326!p () (Poly Int) (PMul let325!p let148!p))
(define-fun let317!p () (Poly Int) (PMul (PMul let316!p let315!p) let1!p))
(define-fun let318!p () (Poly Int) (PNeg let317!p))
(define-fun let319!p () (Poly Int) (PAdd (PAdd let316!p let315!p) let318!p))
(define-fun let141!p () (Poly Int) (PConst 128))
(define-fun let320!p () (Poly Int) (PMul let319!p let141!p))
(define-fun let311!p () (Poly Int) (PMul (PMul let310!p let309!p) let1!p))
(define-fun let312!p () (Poly Int) (PNeg let311!p))
(define-fun let313!p () (Poly Int) (PAdd (PAdd let310!p let309!p) let312!p))
(define-fun let134!p () (Poly Int) (PConst 256))
(define-fun let314!p () (Poly Int) (PMul let313!p let134!p))
(define-fun let305!p () (Poly Int) (PMul (PMul let304!p let303!p) let1!p))
(define-fun let306!p () (Poly Int) (PNeg let305!p))
(define-fun let307!p () (Poly Int) (PAdd (PAdd let304!p let303!p) let306!p))
(define-fun let127!p () (Poly Int) (PConst 512))
(define-fun let308!p () (Poly Int) (PMul let307!p let127!p))
(define-fun let299!p () (Poly Int) (PMul (PMul let298!p let297!p) let1!p))
(define-fun let300!p () (Poly Int) (PNeg let299!p))
(define-fun let301!p () (Poly Int) (PAdd (PAdd let298!p let297!p) let300!p))
(define-fun let120!p () (Poly Int) (PConst 1024))
(define-fun let302!p () (Poly Int) (PMul let301!p let120!p))
(define-fun let293!p () (Poly Int) (PMul (PMul let292!p let291!p) let1!p))
(define-fun let294!p () (Poly Int) (PNeg let293!p))
(define-fun let295!p () (Poly Int) (PAdd (PAdd let292!p let291!p) let294!p))
(define-fun let113!p () (Poly Int) (PConst 2048))
(define-fun let296!p () (Poly Int) (PMul let295!p let113!p))
(define-fun let287!p () (Poly Int) (PMul (PMul let286!p let285!p) let1!p))
(define-fun let288!p () (Poly Int) (PNeg let287!p))
(define-fun let289!p () (Poly Int) (PAdd (PAdd let286!p let285!p) let288!p))
(define-fun let106!p () (Poly Int) (PConst 4096))
(define-fun let290!p () (Poly Int) (PMul let289!p let106!p))
(define-fun let281!p () (Poly Int) (PMul (PMul let280!p let279!p) let1!p))
(define-fun let282!p () (Poly Int) (PNeg let281!p))
(define-fun let283!p () (Poly Int) (PAdd (PAdd let280!p let279!p) let282!p))
(define-fun let99!p () (Poly Int) (PConst 8192))
(define-fun let284!p () (Poly Int) (PMul let283!p let99!p))
(define-fun let275!p () (Poly Int) (PMul (PMul let274!p let273!p) let1!p))
(define-fun let276!p () (Poly Int) (PNeg let275!p))
(define-fun let277!p () (Poly Int) (PAdd (PAdd let274!p let273!p) let276!p))
(define-fun let92!p () (Poly Int) (PConst 16384))
(define-fun let278!p () (Poly Int) (PMul let277!p let92!p))
(define-fun let269!p () (Poly Int) (PMul (PMul let268!p let267!p) let1!p))
(define-fun let270!p () (Poly Int) (PNeg let269!p))
(define-fun let271!p () (Poly Int) (PAdd (PAdd let268!p let267!p) let270!p))
(define-fun let85!p () (Poly Int) (PConst 32768))
(define-fun let272!p () (Poly Int) (PMul let271!p let85!p))
(define-fun let263!p () (Poly Int) (PMul (PMul let262!p let261!p) let1!p))
(define-fun let264!p () (Poly Int) (PNeg let263!p))
(define-fun let265!p () (Poly Int) (PAdd (PAdd let262!p let261!p) let264!p))
(define-fun let78!p () (Poly Int) (PConst 65536))
(define-fun let266!p () (Poly Int) (PMul let265!p let78!p))
(define-fun let257!p () (Poly Int) (PMul (PMul let256!p let255!p) let1!p))
(define-fun let258!p () (Poly Int) (PNeg let257!p))
(define-fun let259!p () (Poly Int) (PAdd (PAdd let256!p let255!p) let258!p))
(define-fun let71!p () (Poly Int) (PConst 131072))
(define-fun let260!p () (Poly Int) (PMul let259!p let71!p))
(define-fun let251!p () (Poly Int) (PMul (PMul let250!p let249!p) let1!p))
(define-fun let252!p () (Poly Int) (PNeg let251!p))
(define-fun let253!p () (Poly Int) (PAdd (PAdd let250!p let249!p) let252!p))
(define-fun let64!p () (Poly Int) (PConst 262144))
(define-fun let254!p () (Poly Int) (PMul let253!p let64!p))
(define-fun let245!p () (Poly Int) (PMul (PMul let244!p let243!p) let1!p))
(define-fun let246!p () (Poly Int) (PNeg let245!p))
(define-fun let247!p () (Poly Int) (PAdd (PAdd let244!p let243!p) let246!p))
(define-fun let57!p () (Poly Int) (PConst 524288))
(define-fun let248!p () (Poly Int) (PMul let247!p let57!p))
(define-fun let239!p () (Poly Int) (PMul (PMul let238!p let237!p) let1!p))
(define-fun let240!p () (Poly Int) (PNeg let239!p))
(define-fun let241!p () (Poly Int) (PAdd (PAdd let238!p let237!p) let240!p))
(define-fun let50!p () (Poly Int) (PConst 1048576))
(define-fun let242!p () (Poly Int) (PMul let241!p let50!p))
(define-fun let233!p () (Poly Int) (PMul (PMul let232!p let231!p) let1!p))
(define-fun let234!p () (Poly Int) (PNeg let233!p))
(define-fun let235!p () (Poly Int) (PAdd (PAdd let232!p let231!p) let234!p))
(define-fun let43!p () (Poly Int) (PConst 2097152))
(define-fun let236!p () (Poly Int) (PMul let235!p let43!p))
(define-fun let227!p () (Poly Int) (PMul (PMul let226!p let225!p) let1!p))
(define-fun let228!p () (Poly Int) (PNeg let227!p))
(define-fun let229!p () (Poly Int) (PAdd (PAdd let226!p let225!p) let228!p))
(define-fun let36!p () (Poly Int) (PConst 4194304))
(define-fun let230!p () (Poly Int) (PMul let229!p let36!p))
(define-fun let221!p () (Poly Int) (PMul (PMul let220!p let219!p) let1!p))
(define-fun let222!p () (Poly Int) (PNeg let221!p))
(define-fun let223!p () (Poly Int) (PAdd (PAdd let220!p let219!p) let222!p))
(define-fun let29!p () (Poly Int) (PConst 8388608))
(define-fun let224!p () (Poly Int) (PMul let223!p let29!p))
(define-fun let215!p () (Poly Int) (PMul (PMul let214!p let213!p) let1!p))
(define-fun let216!p () (Poly Int) (PNeg let215!p))
(define-fun let217!p () (Poly Int) (PAdd (PAdd let214!p let213!p) let216!p))
(define-fun let22!p () (Poly Int) (PConst 16777216))
(define-fun let218!p () (Poly Int) (PMul let217!p let22!p))
(define-fun let209!p () (Poly Int) (PMul (PMul let208!p let207!p) let1!p))
(define-fun let210!p () (Poly Int) (PNeg let209!p))
(define-fun let211!p () (Poly Int) (PAdd (PAdd let208!p let207!p) let210!p))
(define-fun let15!p () (Poly Int) (PConst 33554432))
(define-fun let212!p () (Poly Int) (PMul let211!p let15!p))
(define-fun let203!p () (Poly Int) (PMul (PMul let202!p let201!p) let1!p))
(define-fun let204!p () (Poly Int) (PNeg let203!p))
(define-fun let205!p () (Poly Int) (PAdd (PAdd let202!p let201!p) let204!p))
(define-fun let8!p () (Poly Int) (PConst 67108864))
(define-fun let206!p () (Poly Int) (PMul let205!p let8!p))
(define-fun let197!p () (Poly Int) (PMul (PMul let196!p let195!p) let1!p))
(define-fun let198!p () (Poly Int) (PNeg let197!p))
(define-fun let199!p () (Poly Int) (PAdd (PAdd let196!p let195!p) let198!p))
(define-fun let0!p () (Poly Int) (PConst 134217728))
(define-fun let200!p () (Poly Int) (PMul let199!p let0!p))
(define-fun let362!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let361!p let356!p) let350!p) let344!p) let338!p) let332!p) let326!p) let320!p) let314!p) let308!p) let302!p) let296!p) let290!p) let284!p) let278!p) let272!p) let266!p) let260!p) let254!p) let248!p) let242!p) let236!p) let230!p) let224!p) let218!p) let212!p) let206!p) let200!p))
(define-fun let191!p () (Poly Int) (PMul (PMul let190!p let189!p) let1!p))
(define-fun let192!p () (Poly Int) (PNeg let191!p))
(define-fun let193!p () (Poly Int) (PAdd (PAdd let190!p let189!p) let192!p))
(define-fun let185!p () (Poly Int) (PMul (PMul let184!p let183!p) let1!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let187!p () (Poly Int) (PAdd (PAdd let184!p let183!p) let186!p))
(define-fun let188!p () (Poly Int) (PMul let187!p let1!p))
(define-fun let179!p () (Poly Int) (PMul (PMul let178!p let177!p) let1!p))
(define-fun let180!p () (Poly Int) (PNeg let179!p))
(define-fun let181!p () (Poly Int) (PAdd (PAdd let178!p let177!p) let180!p))
(define-fun let182!p () (Poly Int) (PMul let181!p let176!p))
(define-fun let172!p () (Poly Int) (PMul (PMul let171!p let170!p) let1!p))
(define-fun let173!p () (Poly Int) (PNeg let172!p))
(define-fun let174!p () (Poly Int) (PAdd (PAdd let171!p let170!p) let173!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let169!p))
(define-fun let165!p () (Poly Int) (PMul (PMul let164!p let163!p) let1!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd let164!p let163!p) let166!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let162!p))
(define-fun let158!p () (Poly Int) (PMul (PMul let157!p let156!p) let1!p))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let160!p () (Poly Int) (PAdd (PAdd let157!p let156!p) let159!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let155!p))
(define-fun let151!p () (Poly Int) (PMul (PMul let150!p let149!p) let1!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd let150!p let149!p) let152!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let148!p))
(define-fun let144!p () (Poly Int) (PMul (PMul let143!p let142!p) let1!p))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let146!p () (Poly Int) (PAdd (PAdd let143!p let142!p) let145!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let141!p))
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
(define-fun let194!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let193!p let188!p) let182!p) let175!p) let168!p) let161!p) let154!p) let147!p) let140!p) let133!p) let126!p) let119!p) let112!p) let105!p) let98!p) let91!p) let84!p) let77!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit27 0)) ; native 0
(assert (< a_def_2_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit27 0)) ; native 2
(assert (< b_def_2_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit26 0)) ; native 4
(assert (< a_def_2_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit26 0)) ; native 6
(assert (< b_def_2_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit25 0)) ; native 8
(assert (< a_def_2_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit25 0)) ; native 10
(assert (< b_def_2_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit24 0)) ; native 12
(assert (< a_def_2_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit24 0)) ; native 14
(assert (< b_def_2_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit23 0)) ; native 16
(assert (< a_def_2_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit23 0)) ; native 18
(assert (< b_def_2_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit22 0)) ; native 20
(assert (< a_def_2_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit22 0)) ; native 22
(assert (< b_def_2_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit21 0)) ; native 24
(assert (< a_def_2_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit21 0)) ; native 26
(assert (< b_def_2_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit20 0)) ; native 28
(assert (< a_def_2_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit20 0)) ; native 30
(assert (< b_def_2_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit19 0)) ; native 32
(assert (< a_def_2_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit19 0)) ; native 34
(assert (< b_def_2_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit18 0)) ; native 36
(assert (< a_def_2_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit18 0)) ; native 38
(assert (< b_def_2_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit17 0)) ; native 40
(assert (< a_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit17 0)) ; native 42
(assert (< b_def_2_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit16 0)) ; native 44
(assert (< a_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit16 0)) ; native 46
(assert (< b_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit15 0)) ; native 48
(assert (< a_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_2_bit15 0)) ; native 50
(assert (< b_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit14 0)) ; native 52
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_2_bit14 0)) ; native 54
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit13 0)) ; native 56
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_2_bit13 0)) ; native 58
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit12 0)) ; native 60
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_2_bit12 0)) ; native 62
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit11 0)) ; native 64
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_2_bit11 0)) ; native 66
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit10 0)) ; native 68
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_2_bit10 0)) ; native 70
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit9 0)) ; native 72
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_2_bit9 0)) ; native 74
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit8 0)) ; native 76
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_2_bit8 0)) ; native 78
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit7 0)) ; native 80
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_2_bit7 0)) ; native 82
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit6 0)) ; native 84
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_2_bit6 0)) ; native 86
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit5 0)) ; native 88
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_2_bit5 0)) ; native 90
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_2_bit4 0)) ; native 92
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_2_bit4 0)) ; native 94
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_2_bit3 0)) ; native 96
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= b_def_2_bit3 0)) ; native 98
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_2_bit2 0)) ; native 100
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= b_def_2_bit2 0)) ; native 102
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_2_bit1 0)) ; native 104
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= b_def_2_bit1 0)) ; native 106
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_2_bit0 0)) ; native 108
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= b_def_2_bit0 0)) ; native 110
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_1_bit27 0)) ; native 112
(assert (< a_def_1_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= b_def_1_bit27 0)) ; native 114
(assert (< b_def_1_bit27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= a_def_1_bit26 0)) ; native 116
(assert (< a_def_1_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= b_def_1_bit26 0)) ; native 118
(assert (< b_def_1_bit26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_1_bit25 0)) ; native 120
(assert (< a_def_1_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= b_def_1_bit25 0)) ; native 122
(assert (< b_def_1_bit25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= a_def_1_bit24 0)) ; native 124
(assert (< a_def_1_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= b_def_1_bit24 0)) ; native 126
(assert (< b_def_1_bit24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= a_def_1_bit23 0)) ; native 128
(assert (< a_def_1_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= b_def_1_bit23 0)) ; native 130
(assert (< b_def_1_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= a_def_1_bit22 0)) ; native 132
(assert (< a_def_1_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= b_def_1_bit22 0)) ; native 134
(assert (< b_def_1_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= a_def_1_bit21 0)) ; native 136
(assert (< a_def_1_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= b_def_1_bit21 0)) ; native 138
(assert (< b_def_1_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= a_def_1_bit20 0)) ; native 140
(assert (< a_def_1_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= b_def_1_bit20 0)) ; native 142
(assert (< b_def_1_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= a_def_1_bit19 0)) ; native 144
(assert (< a_def_1_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= b_def_1_bit19 0)) ; native 146
(assert (< b_def_1_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= a_def_1_bit18 0)) ; native 148
(assert (< a_def_1_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= b_def_1_bit18 0)) ; native 150
(assert (< b_def_1_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= a_def_1_bit17 0)) ; native 152
(assert (< a_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= b_def_1_bit17 0)) ; native 154
(assert (< b_def_1_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= a_def_1_bit16 0)) ; native 156
(assert (< a_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= b_def_1_bit16 0)) ; native 158
(assert (< b_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= a_def_1_bit15 0)) ; native 160
(assert (< a_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= b_def_1_bit15 0)) ; native 162
(assert (< b_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= a_def_1_bit14 0)) ; native 164
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= b_def_1_bit14 0)) ; native 166
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= a_def_1_bit13 0)) ; native 168
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= b_def_1_bit13 0)) ; native 170
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert (>= a_def_1_bit12 0)) ; native 172
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 173
(assert (>= b_def_1_bit12 0)) ; native 174
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 175
(assert (>= a_def_1_bit11 0)) ; native 176
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 177
(assert (>= b_def_1_bit11 0)) ; native 178
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 179
(assert (>= a_def_1_bit10 0)) ; native 180
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 181
(assert (>= b_def_1_bit10 0)) ; native 182
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 183
(assert (>= a_def_1_bit9 0)) ; native 184
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 185
(assert (>= b_def_1_bit9 0)) ; native 186
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 187
(assert (>= a_def_1_bit8 0)) ; native 188
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 189
(assert (>= b_def_1_bit8 0)) ; native 190
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 191
(assert (>= a_def_1_bit7 0)) ; native 192
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 193
(assert (>= b_def_1_bit7 0)) ; native 194
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 195
(assert (>= a_def_1_bit6 0)) ; native 196
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 197
(assert (>= b_def_1_bit6 0)) ; native 198
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 199
(assert (>= a_def_1_bit5 0)) ; native 200
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 201
(assert (>= b_def_1_bit5 0)) ; native 202
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 203
(assert (>= a_def_1_bit4 0)) ; native 204
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 205
(assert (>= b_def_1_bit4 0)) ; native 206
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 207
(assert (>= a_def_1_bit3 0)) ; native 208
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 209
(assert (>= b_def_1_bit3 0)) ; native 210
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 211
(assert (>= a_def_1_bit2 0)) ; native 212
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 213
(assert (>= b_def_1_bit2 0)) ; native 214
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 215
(assert (>= a_def_1_bit1 0)) ; native 216
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 217
(assert (>= b_def_1_bit1 0)) ; native 218
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 219
(assert (>= a_def_1_bit0 0)) ; native 220
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 221
(assert (>= b_def_1_bit0 0)) ; native 222
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 223
(assert let420) ; native 224
(assert let419) ; native 225
(assert let418) ; native 226
(assert let417) ; native 227
(assert let416) ; native 228
(assert let415) ; native 229
(assert let414) ; native 230
(assert let413) ; native 231
(assert let412) ; native 232
(assert let411) ; native 233
(assert let410) ; native 234
(assert let409) ; native 235
(assert let408) ; native 236
(assert let407) ; native 237
(assert let406) ; native 238
(assert let405) ; native 239
(assert let404) ; native 240
(assert let403) ; native 241
(assert let402) ; native 242
(assert let401) ; native 243
(assert let400) ; native 244
(assert let399) ; native 245
(assert let398) ; native 246
(assert let397) ; native 247
(assert let396) ; native 248
(assert let395) ; native 249
(assert let394) ; native 250
(assert let393) ; native 251
(assert let391) ; native 252
(assert let390) ; native 253
(assert let389) ; native 254
(assert let388) ; native 255
(assert let387) ; native 256
(assert let386) ; native 257
(assert let385) ; native 258
(assert let384) ; native 259
(assert let383) ; native 260
(assert let382) ; native 261
(assert let381) ; native 262
(assert let380) ; native 263
(assert let379) ; native 264
(assert let378) ; native 265
(assert let377) ; native 266
(assert let376) ; native 267
(assert let375) ; native 268
(assert let374) ; native 269
(assert let373) ; native 270
(assert let372) ; native 271
(assert let371) ; native 272
(assert let370) ; native 273
(assert let369) ; native 274
(assert let368) ; native 275
(assert let367) ; native 276
(assert let366) ; native 277
(assert let365) ; native 278
(assert let364) ; native 279
(assert (not let363)) ; native 280
; algebraic part
(assert (eqmodP1 let357!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let351!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let345!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let339!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let333!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let327!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let321!p let149!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let315!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (eqmodP1 let309!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 232
(assert (eqmodP1 let303!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 233
(assert (eqmodP1 let297!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 234
(assert (eqmodP1 let291!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 235
(assert (eqmodP1 let285!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 236
(assert (eqmodP1 let279!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 237
(assert (eqmodP1 let273!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 238
(assert (eqmodP1 let267!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 239
(assert (eqmodP1 let261!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 240
(assert (eqmodP1 let255!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 241
(assert (eqmodP1 let249!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 242
(assert (eqmodP1 let243!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 243
(assert (eqmodP1 let237!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 244
(assert (eqmodP1 let231!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 245
(assert (eqmodP1 let225!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 246
(assert (eqmodP1 let219!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 247
(assert (eqmodP1 let213!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 248
(assert (eqmodP1 let207!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 249
(assert (eqmodP1 let201!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 250
(assert (eqmodP1 let195!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 251
(assert (eqmodP1 let358!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 252
(assert (eqmodP1 let352!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 253
(assert (eqmodP1 let346!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 254
(assert (eqmodP1 let340!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 255
(assert (eqmodP1 let334!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 256
(assert (eqmodP1 let328!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 257
(assert (eqmodP1 let322!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 258
(assert (eqmodP1 let316!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 259
(assert (eqmodP1 let310!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 260
(assert (eqmodP1 let304!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 261
(assert (eqmodP1 let298!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 262
(assert (eqmodP1 let292!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 263
(assert (eqmodP1 let286!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 264
(assert (eqmodP1 let280!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 265
(assert (eqmodP1 let274!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 266
(assert (eqmodP1 let268!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 267
(assert (eqmodP1 let262!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 268
(assert (eqmodP1 let256!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 269
(assert (eqmodP1 let250!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 270
(assert (eqmodP1 let244!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 271
(assert (eqmodP1 let238!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 272
(assert (eqmodP1 let232!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 273
(assert (eqmodP1 let226!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 274
(assert (eqmodP1 let220!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 275
(assert (eqmodP1 let214!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 276
(assert (eqmodP1 let208!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 277
(assert (eqmodP1 let202!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 278
(assert (eqmodP1 let196!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 279
(assert (not (eqmodP1 let362!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 280
(check-sat)
(exit)
