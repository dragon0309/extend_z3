; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-08v-032t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 73/73/73/73 disj 0/0/0/0 neg 1/0/1/0 other 130/0/130/0; selectors 8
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
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun out () Int)
(declare-fun _88 () Int)
(declare-fun _87 () Int)
(declare-fun _61 () Int)
(declare-fun _86 () Int)
(declare-fun _63 () Int)
(declare-fun _85 () Int)
(declare-fun _69 () Int)
(declare-fun _84 () Int)
(declare-fun _73 () Int)
(declare-fun _83 () Int)
(declare-fun _79 () Int)
(declare-fun _78 () Int)
(declare-fun _82 () Int)
(declare-fun _6 () Int)
(declare-fun _29 () Int)
(declare-fun _46 () Int)
(declare-fun _59 () Int)
(declare-fun _58 () Int)
(declare-fun _67 () Int)
(declare-fun _72 () Int)
(declare-fun _48 () Int)
(declare-fun _71 () Int)
(declare-fun _16 () Int)
(declare-fun _37 () Int)
(declare-fun _66 () Int)
(declare-fun _65 () Int)
(declare-fun _33 () Int)
(declare-fun _64 () Int)
(declare-fun _45 () Int)
(declare-fun _43 () Int)
(declare-fun _42 () Int)
(declare-fun _8 () Int)
(declare-fun _54 () Int)
(declare-fun _53 () Int)
(declare-fun _52 () Int)
(declare-fun _13 () Int)
(declare-fun _12 () Int)
(declare-fun _51 () Int)
(declare-fun _3 () Int)
(declare-fun _50 () Int)
(declare-fun _49 () Int)
(declare-fun _4 () Int)
(declare-fun _25 () Int)
(declare-fun _5 () Int)
(declare-fun _36 () Int)
(declare-fun _35 () Int)
(declare-fun _28 () Int)
(declare-fun _32 () Int)
(declare-fun _31 () Int)
(declare-fun _7 () Int)
(declare-fun _27 () Int)
(declare-fun _26 () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _24 () Int)
(declare-fun _0 () Int)
(declare-fun _23 () Int)
(declare-fun _22 () Int)
(declare-fun _21 () Int)
(declare-fun _20 () Int)
(declare-fun _19 () Int)
(declare-fun _18 () Int)
(declare-fun _17 () Int)
(declare-fun _15 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool (=> let1 let0))
(define-fun let3 () Bool c)
(define-fun let4 () Bool d)
(define-fun let5 () Bool (ite let1 let4 let2))
(define-fun let6 () Bool (=> let5 let3))
(define-fun let7 () Bool (and let5 let6))
(define-fun let8 () Bool h)
(define-fun let9 () Bool g)
(define-fun let10 () Bool f)
(define-fun let11 () Bool (or let3 let10 let8 let3 let2 let0 let9 let8 let4 let1))
(define-fun let12 () Bool (or let10 let0 let3 let11))
(define-fun let13 () Bool (= let8 let12))
(define-fun let14 () Bool e)
(define-fun let15 () Bool (and let11 let14 let14 let14))
(define-fun let16 () Bool (not let15))
(define-fun let17 () Bool (or let16 let2 let12 let16))
(define-fun let18 () Bool (not let9))
(define-fun let19 () Bool (ite let18 let18 let10))
(define-fun let20 () Bool (=> let19 let17))
(define-fun let21 () Bool (=> let20 let17))
(define-fun let22 () Bool (not let21))
(define-fun let23 () Bool (=> let15 let11))
(define-fun let24 () Bool (or let9 let23 let14 let22 let4 let5 let13))
(define-fun let25 () Bool (ite let7 let24 let7))
(define-fun let26 () Bool (=> let25 let2))
(define-fun let27 () Bool (not let26))
(define-fun let28 () Bool (=> let19 let26))
(define-fun let29 () Bool (and let20 let22 let16 let22 let17))
(define-fun let30 () Bool (not let29))
(define-fun let31 () Bool (= let30 let9))
(define-fun let32 () Bool (or let7 let22 let29))
(define-fun let33 () Bool (=> let32 let23))
(define-fun let34 () Bool (not let25))
(define-fun let35 () Bool (ite let26 let30 let34))
(define-fun let36 () Bool (not let18))
(define-fun let37 () Bool (and let22 let13))
(define-fun let38 () Bool (or let37 let36 let35 let33 let31 let28 let27))
(define-fun let39 () Int out)
(define-fun let40 () Int 1)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (= let41 let38))
(define-fun let43 () Int 0)
(define-fun let44 () Bool (= (mod (- let43 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (or let41 let44))
(define-fun let46 () Bool (and let45 let42))
(define-fun let47 () Int _88)
(define-fun let48 () Bool (= (mod (- let47 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let50 () Int (* let47 let49))
(define-fun let51 () Int _87)
(define-fun let52 () Int _61)
(define-fun let53 () Int (* let52 let49))
(define-fun let54 () Int (+ let53 let51 let50 let40))
(define-fun let55 () Int (+ let53 let40))
(define-fun let56 () Int (* let51 let55))
(define-fun let57 () Bool (= (mod (- let56 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let51 let49))
(define-fun let59 () Int _86)
(define-fun let60 () Int _63)
(define-fun let61 () Int (+ let60 let59 let58))
(define-fun let62 () Int (* let59 let60))
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let59 let49))
(define-fun let65 () Int _85)
(define-fun let66 () Int _69)
(define-fun let67 () Int (* let66 let49))
(define-fun let68 () Int (+ let67 let65 let64 let40))
(define-fun let69 () Int (+ let67 let40))
(define-fun let70 () Int (* let65 let69))
(define-fun let71 () Bool (= (mod (- let70 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let65 let49))
(define-fun let73 () Int _84)
(define-fun let74 () Int _73)
(define-fun let75 () Int (+ let74 let73 let72))
(define-fun let76 () Int (* let73 let74))
(define-fun let77 () Bool (= (mod (- let76 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let73 let49))
(define-fun let79 () Int _83)
(define-fun let80 () Int _79)
(define-fun let81 () Int _78)
(define-fun let82 () Int (+ let81 let80 let79 let78))
(define-fun let83 () Int (+ let81 let80))
(define-fun let84 () Int (* let79 let83))
(define-fun let85 () Bool (= (mod (- let84 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let79 let49))
(define-fun let87 () Int _82)
(define-fun let88 () Int _6)
(define-fun let89 () Int (+ let88 let87 let86))
(define-fun let90 () Int (* let87 let88))
(define-fun let91 () Bool (= (mod (- let90 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int _29)
(define-fun let93 () Int (* let92 let49))
(define-fun let94 () Int (+ let93 let40))
(define-fun let95 () Int _46)
(define-fun let96 () Int (* let95 let49))
(define-fun let97 () Int (+ let96 let40))
(define-fun let98 () Int (* let97 let94))
(define-fun let99 () Bool (= (mod (- let98 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int _59)
(define-fun let101 () Int (* let100 let49))
(define-fun let102 () Int _58)
(define-fun let103 () Int (* let102 let49))
(define-fun let104 () Int (+ let103 let101 let40))
(define-fun let105 () Int (* let55 let104))
(define-fun let106 () Bool (= (mod (- let105 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int _67)
(define-fun let108 () Int (* let107 let49))
(define-fun let109 () Int (+ let108 let40))
(define-fun let110 () Int (* let52 let109))
(define-fun let111 () Bool (= (mod (- let110 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let74 let49))
(define-fun let113 () Int _72)
(define-fun let114 () Int (* let113 let49))
(define-fun let115 () Int _48)
(define-fun let116 () Int (+ let115 let114 let112 let40))
(define-fun let117 () Int (+ let114 let40))
(define-fun let118 () Int (* let117 let115))
(define-fun let119 () Bool (= (mod (- let118 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int _71)
(define-fun let121 () Int (+ let107 let120 let114))
(define-fun let122 () Int (* let120 let107))
(define-fun let123 () Bool (= (mod (- let122 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let120 let49))
(define-fun let125 () Int _16)
(define-fun let126 () Int (+ let125 let96 let124 let40))
(define-fun let127 () Int (* let125 let97))
(define-fun let128 () Bool (= (mod (- let127 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let88 let49))
(define-fun let130 () Int (+ let129 let108 let40))
(define-fun let131 () Int (* let130 let130))
(define-fun let132 () Bool (= (mod (- let131 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int _37)
(define-fun let134 () Int _66)
(define-fun let135 () Int (* let134 let133))
(define-fun let136 () Bool (= (mod (- let135 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int _65)
(define-fun let138 () Int (* let137 let97))
(define-fun let139 () Bool (= (mod (- let138 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int _33)
(define-fun let141 () Int (* let140 let49))
(define-fun let142 () Int (+ let141 let40))
(define-fun let143 () Int _64)
(define-fun let144 () Int (* let143 let142))
(define-fun let145 () Bool (= (mod (- let144 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int _45)
(define-fun let147 () Int (* let146 let97))
(define-fun let148 () Bool (= (mod (- let147 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let60 let49))
(define-fun let150 () Int _43)
(define-fun let151 () Int (* let150 let49))
(define-fun let152 () Int _42)
(define-fun let153 () Int (* let152 let49))
(define-fun let154 () Int (+ let153 let151 let52 let149 let40))
(define-fun let155 () Int (+ let153 let151 let40))
(define-fun let156 () Int (* let155 let52))
(define-fun let157 () Bool (= (mod (- let156 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int _8)
(define-fun let159 () Int (+ let158 let103 let101 let53 let40))
(define-fun let160 () Int (* let104 let158))
(define-fun let161 () Bool (= (mod (- let160 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let125 let49))
(define-fun let163 () Int (+ let162 let40))
(define-fun let164 () Int (* let163 let125))
(define-fun let165 () Bool (= (mod (- let164 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int _54)
(define-fun let167 () Int (* let125 let166))
(define-fun let168 () Bool (= (mod (- let167 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let166 let49))
(define-fun let170 () Int _53)
(define-fun let171 () Int (+ let93 let170 let169 let40))
(define-fun let172 () Int (* let170 let94))
(define-fun let173 () Bool (= (mod (- let172 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let170 let49))
(define-fun let175 () Int _52)
(define-fun let176 () Int _13)
(define-fun let177 () Int _12)
(define-fun let178 () Int (+ let177 let176 let175 let174))
(define-fun let179 () Int (+ let177 let176))
(define-fun let180 () Int (* let175 let179))
(define-fun let181 () Bool (= (mod (- let180 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let175 let49))
(define-fun let183 () Int _51)
(define-fun let184 () Int _3)
(define-fun let185 () Int (+ let184 let183 let182))
(define-fun let186 () Int (* let183 let184))
(define-fun let187 () Bool (= (mod (- let186 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let183 let49))
(define-fun let189 () Int _50)
(define-fun let190 () Int (+ let96 let189 let188 let40))
(define-fun let191 () Int (* let189 let97))
(define-fun let192 () Bool (= (mod (- let191 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let189 let49))
(define-fun let194 () Int _49)
(define-fun let195 () Int _4)
(define-fun let196 () Int (+ let195 let194 let193))
(define-fun let197 () Int (* let194 let195))
(define-fun let198 () Bool (= (mod (- let197 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let194 let49))
(define-fun let200 () Int (+ let88 let115 let199))
(define-fun let201 () Int (* let88 let115))
(define-fun let202 () Bool (= (mod (- let201 let200) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let115 let49))
(define-fun let204 () Int _25)
(define-fun let205 () Int (+ let204 let141 let203 let40))
(define-fun let206 () Int (* let142 let204))
(define-fun let207 () Bool (= (mod (- let206 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let146 let49))
(define-fun let209 () Int (+ let133 let208 let96 let40))
(define-fun let210 () Int (+ let208 let40))
(define-fun let211 () Int (* let210 let133))
(define-fun let212 () Bool (= (mod (- let211 let209) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (+ let133 let153 let151 let208 let40))
(define-fun let214 () Int (* let155 let133))
(define-fun let215 () Bool (= (mod (- let214 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int _5)
(define-fun let217 () Int (* let88 let216))
(define-fun let218 () Bool (= (mod (- let217 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (+ let129 let40))
(define-fun let220 () Int (* let219 let219))
(define-fun let221 () Bool (= (mod (- let220 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let133 let49))
(define-fun let223 () Int _36)
(define-fun let224 () Int (+ let141 let223 let222 let40))
(define-fun let225 () Int (* let223 let142))
(define-fun let226 () Bool (= (mod (- let225 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let223 let49))
(define-fun let228 () Int _35)
(define-fun let229 () Int _28)
(define-fun let230 () Int (+ let229 let228 let227))
(define-fun let231 () Int (* let228 let229))
(define-fun let232 () Bool (= (mod (- let231 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let228 let49))
(define-fun let234 () Int (+ let158 let141 let233 let40))
(define-fun let235 () Int (* let142 let158))
(define-fun let236 () Bool (= (mod (- let235 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int _32)
(define-fun let238 () Int (* let237 let195))
(define-fun let239 () Bool (= (mod (- let238 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int _31)
(define-fun let241 () Int (* let240 let195))
(define-fun let242 () Bool (= (mod (- let241 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let204 let195))
(define-fun let244 () Bool (= (mod (- let243 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let229 let49))
(define-fun let246 () Int _7)
(define-fun let247 () Int (+ let246 let245))
(define-fun let248 () Int (* let247 let247))
(define-fun let249 () Bool (= (mod (- let248 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let250 () Int _27)
(define-fun let251 () Int (+ let204 let250 let245))
(define-fun let252 () Int (* let250 let204))
(define-fun let253 () Bool (= (mod (- let252 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let254 () Int (* let250 let49))
(define-fun let255 () Int _26)
(define-fun let256 () Int _2)
(define-fun let257 () Int (+ let256 let255 let254))
(define-fun let258 () Int (* let255 let256))
(define-fun let259 () Bool (= (mod (- let258 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let255 let49))
(define-fun let261 () Int _1)
(define-fun let262 () Int (+ let261 let216 let260))
(define-fun let263 () Int (* let216 let261))
(define-fun let264 () Bool (= (mod (- let263 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (* let204 let49))
(define-fun let266 () Int _24)
(define-fun let267 () Int _0)
(define-fun let268 () Int (+ let267 let266 let265))
(define-fun let269 () Int (* let266 let267))
(define-fun let270 () Bool (= (mod (- let269 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let266 let49))
(define-fun let272 () Int _23)
(define-fun let273 () Int (+ let184 let272 let271))
(define-fun let274 () Int (* let272 let184))
(define-fun let275 () Bool (= (mod (- let274 let273) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let272 let49))
(define-fun let277 () Int _22)
(define-fun let278 () Int (+ let246 let277 let276))
(define-fun let279 () Int (* let277 let246))
(define-fun let280 () Bool (= (mod (- let279 let278) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let277 let49))
(define-fun let282 () Int _21)
(define-fun let283 () Int (+ let88 let282 let281))
(define-fun let284 () Int (* let282 let88))
(define-fun let285 () Bool (= (mod (- let284 let283) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Int (* let282 let49))
(define-fun let287 () Int _20)
(define-fun let288 () Int (+ let261 let287 let286))
(define-fun let289 () Int (* let287 let261))
(define-fun let290 () Bool (= (mod (- let289 let288) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let287 let49))
(define-fun let292 () Int _19)
(define-fun let293 () Int (+ let158 let292 let291))
(define-fun let294 () Int (* let292 let158))
(define-fun let295 () Bool (= (mod (- let294 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let296 () Int (* let292 let49))
(define-fun let297 () Int _18)
(define-fun let298 () Int (+ let256 let297 let296))
(define-fun let299 () Int (* let297 let256))
(define-fun let300 () Bool (= (mod (- let299 let298) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let297 let49))
(define-fun let302 () Int _17)
(define-fun let303 () Int (+ let246 let302 let301))
(define-fun let304 () Int (* let302 let246))
(define-fun let305 () Bool (= (mod (- let304 let303) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let306 () Int (* let302 let49))
(define-fun let307 () Int (+ let256 let216 let306))
(define-fun let308 () Int (* let256 let216))
(define-fun let309 () Bool (= (mod (- let308 let307) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int _15)
(define-fun let311 () Int (* let179 let310))
(define-fun let312 () Bool (= (mod (- let311 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let310 let49))
(define-fun let314 () Int (* let176 let49))
(define-fun let315 () Int (* let177 let49))
(define-fun let316 () Int (+ let256 let315 let314 let313 let40))
(define-fun let317 () Int (+ let315 let314 let40))
(define-fun let318 () Int (* let317 let256))
(define-fun let319 () Bool (= (mod (- let318 let316) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int (* let267 let49))
(define-fun let321 () Int (+ let320 let40))
(define-fun let322 () Int (* let321 let158))
(define-fun let323 () Bool (= (mod (- let322 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int (* let267 let184))
(define-fun let325 () Bool (= (mod (- let324 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Int (* let158 let49))
(define-fun let327 () Int (+ let320 let261 let326 let40))
(define-fun let328 () Int (* let321 let261))
(define-fun let329 () Bool (= (mod (- let328 let327) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let246 let246))
(define-fun let331 () Bool (= (mod (- let330 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let88 let88))
(define-fun let333 () Bool (= (mod (- let332 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let216 let216))
(define-fun let335 () Bool (= (mod (- let334 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let195 let195))
(define-fun let337 () Bool (= (mod (- let336 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let184 let184))
(define-fun let339 () Bool (= (mod (- let338 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let256 let256))
(define-fun let341 () Bool (= (mod (- let340 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let261 let261))
(define-fun let343 () Bool (= (mod (- let342 let261) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Int (* let267 let267))
(define-fun let345 () Bool (= (mod (- let344 let267) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Bool (and let345 let343 let341 let339 let337 let335 let333 let331 let329 let325 let323 let319 let312 let309 let305 let300 let295 let290 let285 let280 let275 let270 let264 let259 let253 let249 let244 let242 let239 let236 let232 let226 let221 let218 let215 let212 let207 let202 let198 let192 let187 let181 let173 let168 let165 let161 let157 let148 let145 let139 let136 let132 let128 let123 let119 let111 let106 let99 let91 let85 let77 let71 let63 let57 let48))
(define-fun let347 () Int (ite let0 let40 let43))
(define-fun let348 () Bool (= (mod (- let261 let347) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let349 () Int (ite let1 let40 let43))
(define-fun let350 () Bool (= (mod (- let267 let349) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let351 () Int (ite let8 let40 let43))
(define-fun let352 () Bool (= (mod (- let246 let351) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let353 () Int (ite let14 let40 let43))
(define-fun let354 () Bool (= (mod (- let195 let353) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Int (ite let9 let40 let43))
(define-fun let356 () Bool (= (mod (- let88 let355) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let357 () Int (ite let4 let40 let43))
(define-fun let358 () Bool (= (mod (- let184 let357) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let359 () Int (ite let10 let40 let43))
(define-fun let360 () Bool (= (mod (- let216 let359) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let361 () Int (ite let3 let40 let43))
(define-fun let362 () Bool (= (mod (- let256 let361) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let363 () Bool (and let362 let360 let358 let356 let354 let352 let350 let348))
(define-fun let364 () Bool (and let363 let346))
(define-fun let365 () Bool (=> let364 let46))
(define-fun let366 () Bool (not let365))
(define-fun let256!p () (Poly Int) (PConst _2))
(define-fun let40!p () (Poly Int) (PConst 1))
(define-fun let43!p () (Poly Int) (PConst 0))
(define-fun let361!p () (Poly Int) (PAdd (PMul (PConst sel_1) let40!p) (PMul (PSub (PConst 1) (PConst sel_1)) let43!p)))
(define-fun let216!p () (Poly Int) (PConst _5))
(define-fun let359!p () (Poly Int) (PAdd (PMul (PConst sel_2) let40!p) (PMul (PSub (PConst 1) (PConst sel_2)) let43!p)))
(define-fun let184!p () (Poly Int) (PConst _3))
(define-fun let357!p () (Poly Int) (PAdd (PMul (PConst sel_3) let40!p) (PMul (PSub (PConst 1) (PConst sel_3)) let43!p)))
(define-fun let88!p () (Poly Int) (PConst _6))
(define-fun let355!p () (Poly Int) (PAdd (PMul (PConst sel_4) let40!p) (PMul (PSub (PConst 1) (PConst sel_4)) let43!p)))
(define-fun let195!p () (Poly Int) (PConst _4))
(define-fun let353!p () (Poly Int) (PAdd (PMul (PConst sel_5) let40!p) (PMul (PSub (PConst 1) (PConst sel_5)) let43!p)))
(define-fun let246!p () (Poly Int) (PConst _7))
(define-fun let351!p () (Poly Int) (PAdd (PMul (PConst sel_6) let40!p) (PMul (PSub (PConst 1) (PConst sel_6)) let43!p)))
(define-fun let267!p () (Poly Int) (PConst _0))
(define-fun let349!p () (Poly Int) (PAdd (PMul (PConst sel_7) let40!p) (PMul (PSub (PConst 1) (PConst sel_7)) let43!p)))
(define-fun let261!p () (Poly Int) (PConst _1))
(define-fun let347!p () (Poly Int) (PAdd (PMul (PConst sel_8) let40!p) (PMul (PSub (PConst 1) (PConst sel_8)) let43!p)))
(define-fun let344!p () (Poly Int) (PMul let267!p let267!p))
(define-fun let342!p () (Poly Int) (PMul let261!p let261!p))
(define-fun let340!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let338!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let336!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let334!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let332!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let330!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let49!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let320!p () (Poly Int) (PMul let267!p let49!p))
(define-fun let321!p () (Poly Int) (PAdd let320!p let40!p))
(define-fun let328!p () (Poly Int) (PMul let321!p let261!p))
(define-fun let158!p () (Poly Int) (PConst _8))
(define-fun let326!p () (Poly Int) (PMul let158!p let49!p))
(define-fun let327!p () (Poly Int) (PAdd (PAdd (PAdd let320!p let261!p) let326!p) let40!p))
(define-fun let324!p () (Poly Int) (PMul let267!p let184!p))
(define-fun let177!p () (Poly Int) (PConst _12))
(define-fun let322!p () (Poly Int) (PMul let321!p let158!p))
(define-fun let176!p () (Poly Int) (PConst _13))
(define-fun let315!p () (Poly Int) (PMul let177!p let49!p))
(define-fun let314!p () (Poly Int) (PMul let176!p let49!p))
(define-fun let317!p () (Poly Int) (PAdd (PAdd let315!p let314!p) let40!p))
(define-fun let318!p () (Poly Int) (PMul let317!p let256!p))
(define-fun let310!p () (Poly Int) (PConst _15))
(define-fun let313!p () (Poly Int) (PMul let310!p let49!p))
(define-fun let316!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let256!p let315!p) let314!p) let313!p) let40!p))
(define-fun let179!p () (Poly Int) (PAdd let177!p let176!p))
(define-fun let311!p () (Poly Int) (PMul let179!p let310!p))
(define-fun let125!p () (Poly Int) (PConst _16))
(define-fun let308!p () (Poly Int) (PMul let256!p let216!p))
(define-fun let302!p () (Poly Int) (PConst _17))
(define-fun let306!p () (Poly Int) (PMul let302!p let49!p))
(define-fun let307!p () (Poly Int) (PAdd (PAdd let256!p let216!p) let306!p))
(define-fun let304!p () (Poly Int) (PMul let302!p let246!p))
(define-fun let297!p () (Poly Int) (PConst _18))
(define-fun let301!p () (Poly Int) (PMul let297!p let49!p))
(define-fun let303!p () (Poly Int) (PAdd (PAdd let246!p let302!p) let301!p))
(define-fun let299!p () (Poly Int) (PMul let297!p let256!p))
(define-fun let292!p () (Poly Int) (PConst _19))
(define-fun let296!p () (Poly Int) (PMul let292!p let49!p))
(define-fun let298!p () (Poly Int) (PAdd (PAdd let256!p let297!p) let296!p))
(define-fun let294!p () (Poly Int) (PMul let292!p let158!p))
(define-fun let287!p () (Poly Int) (PConst _20))
(define-fun let291!p () (Poly Int) (PMul let287!p let49!p))
(define-fun let293!p () (Poly Int) (PAdd (PAdd let158!p let292!p) let291!p))
(define-fun let289!p () (Poly Int) (PMul let287!p let261!p))
(define-fun let282!p () (Poly Int) (PConst _21))
(define-fun let286!p () (Poly Int) (PMul let282!p let49!p))
(define-fun let288!p () (Poly Int) (PAdd (PAdd let261!p let287!p) let286!p))
(define-fun let284!p () (Poly Int) (PMul let282!p let88!p))
(define-fun let277!p () (Poly Int) (PConst _22))
(define-fun let281!p () (Poly Int) (PMul let277!p let49!p))
(define-fun let283!p () (Poly Int) (PAdd (PAdd let88!p let282!p) let281!p))
(define-fun let279!p () (Poly Int) (PMul let277!p let246!p))
(define-fun let272!p () (Poly Int) (PConst _23))
(define-fun let276!p () (Poly Int) (PMul let272!p let49!p))
(define-fun let278!p () (Poly Int) (PAdd (PAdd let246!p let277!p) let276!p))
(define-fun let274!p () (Poly Int) (PMul let272!p let184!p))
(define-fun let266!p () (Poly Int) (PConst _24))
(define-fun let271!p () (Poly Int) (PMul let266!p let49!p))
(define-fun let273!p () (Poly Int) (PAdd (PAdd let184!p let272!p) let271!p))
(define-fun let269!p () (Poly Int) (PMul let266!p let267!p))
(define-fun let204!p () (Poly Int) (PConst _25))
(define-fun let265!p () (Poly Int) (PMul let204!p let49!p))
(define-fun let268!p () (Poly Int) (PAdd (PAdd let267!p let266!p) let265!p))
(define-fun let263!p () (Poly Int) (PMul let216!p let261!p))
(define-fun let255!p () (Poly Int) (PConst _26))
(define-fun let260!p () (Poly Int) (PMul let255!p let49!p))
(define-fun let262!p () (Poly Int) (PAdd (PAdd let261!p let216!p) let260!p))
(define-fun let258!p () (Poly Int) (PMul let255!p let256!p))
(define-fun let250!p () (Poly Int) (PConst _27))
(define-fun let254!p () (Poly Int) (PMul let250!p let49!p))
(define-fun let257!p () (Poly Int) (PAdd (PAdd let256!p let255!p) let254!p))
(define-fun let252!p () (Poly Int) (PMul let250!p let204!p))
(define-fun let229!p () (Poly Int) (PConst _28))
(define-fun let245!p () (Poly Int) (PMul let229!p let49!p))
(define-fun let251!p () (Poly Int) (PAdd (PAdd let204!p let250!p) let245!p))
(define-fun let247!p () (Poly Int) (PAdd let246!p let245!p))
(define-fun let248!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let92!p () (Poly Int) (PConst _29))
(define-fun let243!p () (Poly Int) (PMul let204!p let195!p))
(define-fun let240!p () (Poly Int) (PConst _31))
(define-fun let241!p () (Poly Int) (PMul let240!p let195!p))
(define-fun let237!p () (Poly Int) (PConst _32))
(define-fun let238!p () (Poly Int) (PMul let237!p let195!p))
(define-fun let140!p () (Poly Int) (PConst _33))
(define-fun let141!p () (Poly Int) (PMul let140!p let49!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let40!p))
(define-fun let235!p () (Poly Int) (PMul let142!p let158!p))
(define-fun let228!p () (Poly Int) (PConst _35))
(define-fun let233!p () (Poly Int) (PMul let228!p let49!p))
(define-fun let234!p () (Poly Int) (PAdd (PAdd (PAdd let158!p let141!p) let233!p) let40!p))
(define-fun let231!p () (Poly Int) (PMul let228!p let229!p))
(define-fun let223!p () (Poly Int) (PConst _36))
(define-fun let227!p () (Poly Int) (PMul let223!p let49!p))
(define-fun let230!p () (Poly Int) (PAdd (PAdd let229!p let228!p) let227!p))
(define-fun let225!p () (Poly Int) (PMul let223!p let142!p))
(define-fun let133!p () (Poly Int) (PConst _37))
(define-fun let222!p () (Poly Int) (PMul let133!p let49!p))
(define-fun let224!p () (Poly Int) (PAdd (PAdd (PAdd let141!p let223!p) let222!p) let40!p))
(define-fun let129!p () (Poly Int) (PMul let88!p let49!p))
(define-fun let219!p () (Poly Int) (PAdd let129!p let40!p))
(define-fun let220!p () (Poly Int) (PMul let219!p let219!p))
(define-fun let152!p () (Poly Int) (PConst _42))
(define-fun let217!p () (Poly Int) (PMul let88!p let216!p))
(define-fun let150!p () (Poly Int) (PConst _43))
(define-fun let153!p () (Poly Int) (PMul let152!p let49!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let49!p))
(define-fun let155!p () (Poly Int) (PAdd (PAdd let153!p let151!p) let40!p))
(define-fun let214!p () (Poly Int) (PMul let155!p let133!p))
(define-fun let146!p () (Poly Int) (PConst _45))
(define-fun let208!p () (Poly Int) (PMul let146!p let49!p))
(define-fun let213!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let133!p let153!p) let151!p) let208!p) let40!p))
(define-fun let210!p () (Poly Int) (PAdd let208!p let40!p))
(define-fun let211!p () (Poly Int) (PMul let210!p let133!p))
(define-fun let95!p () (Poly Int) (PConst _46))
(define-fun let96!p () (Poly Int) (PMul let95!p let49!p))
(define-fun let209!p () (Poly Int) (PAdd (PAdd (PAdd let133!p let208!p) let96!p) let40!p))
(define-fun let206!p () (Poly Int) (PMul let142!p let204!p))
(define-fun let115!p () (Poly Int) (PConst _48))
(define-fun let203!p () (Poly Int) (PMul let115!p let49!p))
(define-fun let205!p () (Poly Int) (PAdd (PAdd (PAdd let204!p let141!p) let203!p) let40!p))
(define-fun let201!p () (Poly Int) (PMul let88!p let115!p))
(define-fun let194!p () (Poly Int) (PConst _49))
(define-fun let199!p () (Poly Int) (PMul let194!p let49!p))
(define-fun let200!p () (Poly Int) (PAdd (PAdd let88!p let115!p) let199!p))
(define-fun let197!p () (Poly Int) (PMul let194!p let195!p))
(define-fun let189!p () (Poly Int) (PConst _50))
(define-fun let193!p () (Poly Int) (PMul let189!p let49!p))
(define-fun let196!p () (Poly Int) (PAdd (PAdd let195!p let194!p) let193!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let40!p))
(define-fun let191!p () (Poly Int) (PMul let189!p let97!p))
(define-fun let183!p () (Poly Int) (PConst _51))
(define-fun let188!p () (Poly Int) (PMul let183!p let49!p))
(define-fun let190!p () (Poly Int) (PAdd (PAdd (PAdd let96!p let189!p) let188!p) let40!p))
(define-fun let186!p () (Poly Int) (PMul let183!p let184!p))
(define-fun let175!p () (Poly Int) (PConst _52))
(define-fun let182!p () (Poly Int) (PMul let175!p let49!p))
(define-fun let185!p () (Poly Int) (PAdd (PAdd let184!p let183!p) let182!p))
(define-fun let180!p () (Poly Int) (PMul let175!p let179!p))
(define-fun let170!p () (Poly Int) (PConst _53))
(define-fun let174!p () (Poly Int) (PMul let170!p let49!p))
(define-fun let178!p () (Poly Int) (PAdd (PAdd (PAdd let177!p let176!p) let175!p) let174!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let49!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let40!p))
(define-fun let172!p () (Poly Int) (PMul let170!p let94!p))
(define-fun let166!p () (Poly Int) (PConst _54))
(define-fun let169!p () (Poly Int) (PMul let166!p let49!p))
(define-fun let171!p () (Poly Int) (PAdd (PAdd (PAdd let93!p let170!p) let169!p) let40!p))
(define-fun let167!p () (Poly Int) (PMul let125!p let166!p))
(define-fun let102!p () (Poly Int) (PConst _58))
(define-fun let162!p () (Poly Int) (PMul let125!p let49!p))
(define-fun let163!p () (Poly Int) (PAdd let162!p let40!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let125!p))
(define-fun let100!p () (Poly Int) (PConst _59))
(define-fun let103!p () (Poly Int) (PMul let102!p let49!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let49!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd let103!p let101!p) let40!p))
(define-fun let160!p () (Poly Int) (PMul let104!p let158!p))
(define-fun let52!p () (Poly Int) (PConst _61))
(define-fun let53!p () (Poly Int) (PMul let52!p let49!p))
(define-fun let159!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let158!p let103!p) let101!p) let53!p) let40!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let52!p))
(define-fun let60!p () (Poly Int) (PConst _63))
(define-fun let149!p () (Poly Int) (PMul let60!p let49!p))
(define-fun let154!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let153!p let151!p) let52!p) let149!p) let40!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let97!p))
(define-fun let143!p () (Poly Int) (PConst _64))
(define-fun let144!p () (Poly Int) (PMul let143!p let142!p))
(define-fun let137!p () (Poly Int) (PConst _65))
(define-fun let138!p () (Poly Int) (PMul let137!p let97!p))
(define-fun let134!p () (Poly Int) (PConst _66))
(define-fun let135!p () (Poly Int) (PMul let134!p let133!p))
(define-fun let107!p () (Poly Int) (PConst _67))
(define-fun let108!p () (Poly Int) (PMul let107!p let49!p))
(define-fun let130!p () (Poly Int) (PAdd (PAdd let129!p let108!p) let40!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let66!p () (Poly Int) (PConst _69))
(define-fun let127!p () (Poly Int) (PMul let125!p let97!p))
(define-fun let120!p () (Poly Int) (PConst _71))
(define-fun let124!p () (Poly Int) (PMul let120!p let49!p))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd let125!p let96!p) let124!p) let40!p))
(define-fun let122!p () (Poly Int) (PMul let120!p let107!p))
(define-fun let113!p () (Poly Int) (PConst _72))
(define-fun let114!p () (Poly Int) (PMul let113!p let49!p))
(define-fun let121!p () (Poly Int) (PAdd (PAdd let107!p let120!p) let114!p))
(define-fun let117!p () (Poly Int) (PAdd let114!p let40!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let115!p))
(define-fun let74!p () (Poly Int) (PConst _73))
(define-fun let112!p () (Poly Int) (PMul let74!p let49!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd let115!p let114!p) let112!p) let40!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let40!p))
(define-fun let110!p () (Poly Int) (PMul let52!p let109!p))
(define-fun let81!p () (Poly Int) (PConst _78))
(define-fun let55!p () (Poly Int) (PAdd let53!p let40!p))
(define-fun let105!p () (Poly Int) (PMul let55!p let104!p))
(define-fun let80!p () (Poly Int) (PConst _79))
(define-fun let98!p () (Poly Int) (PMul let97!p let94!p))
(define-fun let87!p () (Poly Int) (PConst _82))
(define-fun let90!p () (Poly Int) (PMul let87!p let88!p))
(define-fun let79!p () (Poly Int) (PConst _83))
(define-fun let86!p () (Poly Int) (PMul let79!p let49!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd let88!p let87!p) let86!p))
(define-fun let83!p () (Poly Int) (PAdd let81!p let80!p))
(define-fun let84!p () (Poly Int) (PMul let79!p let83!p))
(define-fun let73!p () (Poly Int) (PConst _84))
(define-fun let78!p () (Poly Int) (PMul let73!p let49!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd let81!p let80!p) let79!p) let78!p))
(define-fun let76!p () (Poly Int) (PMul let73!p let74!p))
(define-fun let65!p () (Poly Int) (PConst _85))
(define-fun let72!p () (Poly Int) (PMul let65!p let49!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd let74!p let73!p) let72!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let49!p))
(define-fun let69!p () (Poly Int) (PAdd let67!p let40!p))
(define-fun let70!p () (Poly Int) (PMul let65!p let69!p))
(define-fun let59!p () (Poly Int) (PConst _86))
(define-fun let64!p () (Poly Int) (PMul let59!p let49!p))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd let67!p let65!p) let64!p) let40!p))
(define-fun let62!p () (Poly Int) (PMul let59!p let60!p))
(define-fun let51!p () (Poly Int) (PConst _87))
(define-fun let58!p () (Poly Int) (PMul let51!p let49!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let60!p let59!p) let58!p))
(define-fun let56!p () (Poly Int) (PMul let51!p let55!p))
(define-fun let47!p () (Poly Int) (PConst _88))
(define-fun let50!p () (Poly Int) (PMul let47!p let49!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd let53!p let51!p) let50!p) let40!p))
(define-fun let39!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _88 0)) ; native 2
(assert (< _88 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _87 0)) ; native 4
(assert (< _87 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _61 0)) ; native 6
(assert (< _61 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _86 0)) ; native 8
(assert (< _86 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _63 0)) ; native 10
(assert (< _63 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _85 0)) ; native 12
(assert (< _85 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _69 0)) ; native 14
(assert (< _69 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _84 0)) ; native 16
(assert (< _84 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _73 0)) ; native 18
(assert (< _73 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _83 0)) ; native 20
(assert (< _83 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _79 0)) ; native 22
(assert (< _79 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _78 0)) ; native 24
(assert (< _78 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _82 0)) ; native 26
(assert (< _82 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _6 0)) ; native 28
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _29 0)) ; native 30
(assert (< _29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _46 0)) ; native 32
(assert (< _46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _59 0)) ; native 34
(assert (< _59 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _58 0)) ; native 36
(assert (< _58 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _67 0)) ; native 38
(assert (< _67 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _72 0)) ; native 40
(assert (< _72 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _48 0)) ; native 42
(assert (< _48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _71 0)) ; native 44
(assert (< _71 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _16 0)) ; native 46
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _37 0)) ; native 48
(assert (< _37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _66 0)) ; native 50
(assert (< _66 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _65 0)) ; native 52
(assert (< _65 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _33 0)) ; native 54
(assert (< _33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _64 0)) ; native 56
(assert (< _64 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _45 0)) ; native 58
(assert (< _45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _43 0)) ; native 60
(assert (< _43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _42 0)) ; native 62
(assert (< _42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= _8 0)) ; native 64
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= _54 0)) ; native 66
(assert (< _54 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= _53 0)) ; native 68
(assert (< _53 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= _52 0)) ; native 70
(assert (< _52 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= _13 0)) ; native 72
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= _12 0)) ; native 74
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= _51 0)) ; native 76
(assert (< _51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= _3 0)) ; native 78
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= _50 0)) ; native 80
(assert (< _50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= _49 0)) ; native 82
(assert (< _49 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= _4 0)) ; native 84
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= _25 0)) ; native 86
(assert (< _25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= _5 0)) ; native 88
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= _36 0)) ; native 90
(assert (< _36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= _35 0)) ; native 92
(assert (< _35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= _28 0)) ; native 94
(assert (< _28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= _32 0)) ; native 96
(assert (< _32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= _31 0)) ; native 98
(assert (< _31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= _7 0)) ; native 100
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= _27 0)) ; native 102
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= _26 0)) ; native 104
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= _2 0)) ; native 106
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= _1 0)) ; native 108
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= _24 0)) ; native 110
(assert (< _24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= _0 0)) ; native 112
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= _23 0)) ; native 114
(assert (< _23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= _22 0)) ; native 116
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= _21 0)) ; native 118
(assert (< _21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= _20 0)) ; native 120
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= _19 0)) ; native 122
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= _18 0)) ; native 124
(assert (< _18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= _17 0)) ; native 126
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= _15 0)) ; native 128
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert let362) ; native 130
(assert let360) ; native 131
(assert let358) ; native 132
(assert let356) ; native 133
(assert let354) ; native 134
(assert let352) ; native 135
(assert let350) ; native 136
(assert let348) ; native 137
(assert let345) ; native 138
(assert let343) ; native 139
(assert let341) ; native 140
(assert let339) ; native 141
(assert let337) ; native 142
(assert let335) ; native 143
(assert let333) ; native 144
(assert let331) ; native 145
(assert let329) ; native 146
(assert let325) ; native 147
(assert let323) ; native 148
(assert let319) ; native 149
(assert let312) ; native 150
(assert let309) ; native 151
(assert let305) ; native 152
(assert let300) ; native 153
(assert let295) ; native 154
(assert let290) ; native 155
(assert let285) ; native 156
(assert let280) ; native 157
(assert let275) ; native 158
(assert let270) ; native 159
(assert let264) ; native 160
(assert let259) ; native 161
(assert let253) ; native 162
(assert let249) ; native 163
(assert let244) ; native 164
(assert let242) ; native 165
(assert let239) ; native 166
(assert let236) ; native 167
(assert let232) ; native 168
(assert let226) ; native 169
(assert let221) ; native 170
(assert let218) ; native 171
(assert let215) ; native 172
(assert let212) ; native 173
(assert let207) ; native 174
(assert let202) ; native 175
(assert let198) ; native 176
(assert let192) ; native 177
(assert let187) ; native 178
(assert let181) ; native 179
(assert let173) ; native 180
(assert let168) ; native 181
(assert let165) ; native 182
(assert let161) ; native 183
(assert let157) ; native 184
(assert let148) ; native 185
(assert let145) ; native 186
(assert let139) ; native 187
(assert let136) ; native 188
(assert let132) ; native 189
(assert let128) ; native 190
(assert let123) ; native 191
(assert let119) ; native 192
(assert let111) ; native 193
(assert let106) ; native 194
(assert let99) ; native 195
(assert let91) ; native 196
(assert let85) ; native 197
(assert let77) ; native 198
(assert let71) ; native 199
(assert let63) ; native 200
(assert let57) ; native 201
(assert let48) ; native 202
(assert (not let46)) ; native 203
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let10 1 0))) ; def sel_2
(assert (= sel_3 (ite let4 1 0))) ; def sel_3
(assert (= sel_4 (ite let9 1 0))) ; def sel_4
(assert (= sel_5 (ite let14 1 0))) ; def sel_5
(assert (= sel_6 (ite let8 1 0))) ; def sel_6
(assert (= sel_7 (ite let1 1 0))) ; def sel_7
(assert (= sel_8 (ite let0 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let256!p let361!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let216!p let359!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let184!p let357!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let88!p let355!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let195!p let353!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let246!p let351!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let267!p let349!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let261!p let347!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let344!p let267!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let342!p let261!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let340!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let338!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let336!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let334!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let332!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let330!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let328!p let327!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let324!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let322!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let318!p let316!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let311!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let308!p let307!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let304!p let303!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let299!p let298!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let294!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let289!p let288!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let284!p let283!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let279!p let278!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let274!p let273!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let269!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let263!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let258!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let252!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let248!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let243!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let241!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let238!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let235!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let231!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let225!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let220!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let217!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let214!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let211!p let209!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let206!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let201!p let200!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let197!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let191!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let186!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let180!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let172!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let167!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let164!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let160!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let156!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let147!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let144!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let138!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let135!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let131!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let127!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let122!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let118!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let110!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let105!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let98!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let90!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let84!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let76!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let70!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let56!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let47!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(check-sat)
(exit)
