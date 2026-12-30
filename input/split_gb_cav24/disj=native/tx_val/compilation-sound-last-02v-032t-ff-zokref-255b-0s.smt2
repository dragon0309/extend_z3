; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-02v-032t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 71/71/71/71 disj 0/0/0/0 neg 1/0/1/0 other 140/0/140/0; selectors 2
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
(declare-fun out () Int)
(declare-fun _89 () Int)
(declare-fun _88 () Int)
(declare-fun _75 () Int)
(declare-fun _74 () Int)
(declare-fun _87 () Int)
(declare-fun _77 () Int)
(declare-fun _86 () Int)
(declare-fun _84 () Int)
(declare-fun _20 () Int)
(declare-fun _85 () Int)
(declare-fun _0 () Int)
(declare-fun _44 () Int)
(declare-fun _40 () Int)
(declare-fun _39 () Int)
(declare-fun _83 () Int)
(declare-fun _82 () Int)
(declare-fun _78 () Int)
(declare-fun _81 () Int)
(declare-fun _57 () Int)
(declare-fun _56 () Int)
(declare-fun _80 () Int)
(declare-fun _59 () Int)
(declare-fun _79 () Int)
(declare-fun _19 () Int)
(declare-fun _68 () Int)
(declare-fun _51 () Int)
(declare-fun _50 () Int)
(declare-fun _42 () Int)
(declare-fun _70 () Int)
(declare-fun _67 () Int)
(declare-fun _34 () Int)
(declare-fun _30 () Int)
(declare-fun _66 () Int)
(declare-fun _65 () Int)
(declare-fun _22 () Int)
(declare-fun _64 () Int)
(declare-fun _63 () Int)
(declare-fun _62 () Int)
(declare-fun _35 () Int)
(declare-fun _60 () Int)
(declare-fun _46 () Int)
(declare-fun _13 () Int)
(declare-fun _10 () Int)
(declare-fun _45 () Int)
(declare-fun _29 () Int)
(declare-fun _16 () Int)
(declare-fun _33 () Int)
(declare-fun _32 () Int)
(declare-fun _31 () Int)
(declare-fun _4 () Int)
(declare-fun _28 () Int)
(declare-fun _27 () Int)
(declare-fun _26 () Int)
(declare-fun _25 () Int)
(declare-fun _24 () Int)
(declare-fun _23 () Int)
(declare-fun _1 () Int)
(declare-fun _18 () Int)
(declare-fun _15 () Int)
(declare-fun _17 () Int)
(declare-fun _12 () Int)
(declare-fun _11 () Int)
(declare-fun _9 () Int)
(declare-fun _8 () Int)
(declare-fun _7 () Int)
(declare-fun _6 () Int)
(declare-fun _5 () Int)
(declare-fun _3 () Int)
(declare-fun _2 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool (or let0 let1 let1 let0))
(define-fun let3 () Bool (or let2 let2 let0 let1 let1 let2 let0))
(define-fun let4 () Bool (or let2 let3 let1 let0))
(define-fun let5 () Bool (not let4))
(define-fun let6 () Bool (=> let3 let4))
(define-fun let7 () Bool (or let6 let6))
(define-fun let8 () Bool (or let7 let3 let6 let6))
(define-fun let9 () Bool (or let0 let4))
(define-fun let10 () Bool (not let1))
(define-fun let11 () Bool (=> let10 let9))
(define-fun let12 () Bool (and let3 let9 let10 let4 let11 let10 let11 let9))
(define-fun let13 () Bool (=> let12 let10))
(define-fun let14 () Bool (or let13 let2 let11 let8 let5))
(define-fun let15 () Bool (=> let12 let14))
(define-fun let16 () Bool (ite let7 let14 let8))
(define-fun let17 () Bool (= let16 let15))
(define-fun let18 () Bool (=> let12 let13))
(define-fun let19 () Bool (or let7 let5 let12))
(define-fun let20 () Bool (ite let5 let3 let11))
(define-fun let21 () Bool (ite let20 let14 let19))
(define-fun let22 () Bool (=> let16 let19))
(define-fun let23 () Bool (= let22 let19))
(define-fun let24 () Bool (and let23 let15 let21 let21 let11 let18 let13))
(define-fun let25 () Bool (=> let14 let24))
(define-fun let26 () Bool (not let8))
(define-fun let27 () Bool (=> let26 let26))
(define-fun let28 () Bool (ite let27 let25 let17))
(define-fun let29 () Bool (=> let20 let25))
(define-fun let30 () Bool (or let16 let8))
(define-fun let31 () Bool (and let18 let30 let22 let21 let30 let18 let16))
(define-fun let32 () Bool (and let18 let10 let9))
(define-fun let33 () Bool (or let32 let31 let29 let28))
(define-fun let34 () Int out)
(define-fun let35 () Int 1)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Bool (= let36 let33))
(define-fun let38 () Int 0)
(define-fun let39 () Bool (= (mod (- let38 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (or let36 let39))
(define-fun let41 () Bool (and let40 let37))
(define-fun let42 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let43 () Int _89)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int _88)
(define-fun let46 () Int _75)
(define-fun let47 () Int _74)
(define-fun let48 () Int (+ let47 let46 let45 let44))
(define-fun let49 () Int (+ let47 let46))
(define-fun let50 () Int (* let45 let49))
(define-fun let51 () Bool (= (mod (- let50 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let45 let42))
(define-fun let53 () Int _87)
(define-fun let54 () Int _77)
(define-fun let55 () Int (+ let54 let53 let52))
(define-fun let56 () Int (* let53 let54))
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let53 let42))
(define-fun let59 () Int _86)
(define-fun let60 () Int _84)
(define-fun let61 () Int (+ let60 let59 let58))
(define-fun let62 () Int (* let59 let60))
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int _20)
(define-fun let65 () Int _85)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Bool (= (mod (- let66 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int _0)
(define-fun let69 () Int (* let68 let42))
(define-fun let70 () Int (+ let69 let35))
(define-fun let71 () Int _44)
(define-fun let72 () Int (* let71 let70))
(define-fun let73 () Bool (= (mod (- let72 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int _40)
(define-fun let75 () Int _39)
(define-fun let76 () Int (+ let75 let74))
(define-fun let77 () Int _83)
(define-fun let78 () Int (* let77 let76))
(define-fun let79 () Bool (= (mod (- let78 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int _82)
(define-fun let81 () Int (* let80 let71))
(define-fun let82 () Bool (= (mod (- let81 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int _78)
(define-fun let84 () Int _81)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Bool (= (mod (- let85 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int _57)
(define-fun let88 () Int _56)
(define-fun let89 () Int (+ let88 let87))
(define-fun let90 () Int _80)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Bool (= (mod (- let91 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int _59)
(define-fun let94 () Int _79)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Bool (= (mod (- let95 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let71 let83))
(define-fun let98 () Bool (= (mod (- let97 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let83 let42))
(define-fun let100 () Int _19)
(define-fun let101 () Int (+ let100 let75 let74 let99))
(define-fun let102 () Int (* let76 let100))
(define-fun let103 () Bool (= (mod (- let102 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let54 let42))
(define-fun let105 () Int _68)
(define-fun let106 () Int _51)
(define-fun let107 () Int (* let106 let42))
(define-fun let108 () Int _50)
(define-fun let109 () Int (* let108 let42))
(define-fun let110 () Int (+ let109 let107 let105 let104 let35))
(define-fun let111 () Int (+ let109 let107 let35))
(define-fun let112 () Int (* let111 let105))
(define-fun let113 () Bool (= (mod (- let112 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int _42)
(define-fun let115 () Int (* let114 let42))
(define-fun let116 () Int (+ let115 let35))
(define-fun let117 () Int _70)
(define-fun let118 () Int (* let117 let42))
(define-fun let119 () Int (+ let118 let35))
(define-fun let120 () Int (* let119 let116))
(define-fun let121 () Bool (= (mod (- let120 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let117 let105))
(define-fun let123 () Bool (= (mod (- let122 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let100 let42))
(define-fun let125 () Int (+ let124 let35))
(define-fun let126 () Int (* let100 let125))
(define-fun let127 () Bool (= (mod (- let126 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let105 let42))
(define-fun let129 () Int _67)
(define-fun let130 () Int _34)
(define-fun let131 () Int (* let130 let42))
(define-fun let132 () Int (+ let131 let129 let128 let35))
(define-fun let133 () Int (+ let131 let35))
(define-fun let134 () Int (* let133 let129))
(define-fun let135 () Bool (= (mod (- let134 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int _30)
(define-fun let137 () Int _66)
(define-fun let138 () Int (* let137 let136))
(define-fun let139 () Bool (= (mod (- let138 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int _65)
(define-fun let141 () Int (* let140 let71))
(define-fun let142 () Bool (= (mod (- let141 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int _22)
(define-fun let144 () Int _64)
(define-fun let145 () Int (* let144 let143))
(define-fun let146 () Bool (= (mod (- let145 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int _63)
(define-fun let148 () Int (* let147 let89))
(define-fun let149 () Bool (= (mod (- let148 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int _62)
(define-fun let151 () Int (* let150 let89))
(define-fun let152 () Bool (= (mod (- let151 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int _35)
(define-fun let154 () Int _60)
(define-fun let155 () Int (* let154 let42))
(define-fun let156 () Int (+ let155 let35))
(define-fun let157 () Int (* let156 let153))
(define-fun let158 () Bool (= (mod (- let157 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int _46)
(define-fun let160 () Int (* let159 let42))
(define-fun let161 () Int (+ let160 let93))
(define-fun let162 () Int (* let161 let161))
(define-fun let163 () Bool (= (mod (- let162 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let93 let42))
(define-fun let165 () Int (* let74 let42))
(define-fun let166 () Int (* let75 let42))
(define-fun let167 () Int (+ let166 let165 let159 let164 let35))
(define-fun let168 () Int (+ let166 let165 let35))
(define-fun let169 () Int (* let168 let159))
(define-fun let170 () Bool (= (mod (- let169 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let111 let159))
(define-fun let172 () Bool (= (mod (- let171 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (+ let108 let106))
(define-fun let174 () Int (* let173 let130))
(define-fun let175 () Bool (= (mod (- let174 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int _13)
(define-fun let177 () Int (* let176 let143))
(define-fun let178 () Bool (= (mod (- let177 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int _10)
(define-fun let180 () Int (* let176 let42))
(define-fun let181 () Int (+ let180 let35))
(define-fun let182 () Int (* let181 let179))
(define-fun let183 () Bool (= (mod (- let182 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int _45)
(define-fun let185 () Int _29)
(define-fun let186 () Int (+ let185 let184 let160))
(define-fun let187 () Int (* let184 let185))
(define-fun let188 () Bool (= (mod (- let187 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let184 let42))
(define-fun let190 () Int _16)
(define-fun let191 () Int (+ let180 let190 let189 let35))
(define-fun let192 () Int (* let190 let181))
(define-fun let193 () Bool (= (mod (- let192 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let71 let42))
(define-fun let195 () Int (* let185 let42))
(define-fun let196 () Int (+ let195 let136 let194 let35))
(define-fun let197 () Int (+ let195 let35))
(define-fun let198 () Int (* let197 let136))
(define-fun let199 () Bool (= (mod (- let198 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let153 let42))
(define-fun let201 () Int (+ let200 let75 let74))
(define-fun let202 () Int (* let201 let201))
(define-fun let203 () Bool (= (mod (- let202 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let190 let42))
(define-fun let205 () Int (+ let204 let35))
(define-fun let206 () Int (* let205 let100))
(define-fun let207 () Bool (= (mod (- let206 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let190 let130))
(define-fun let209 () Bool (= (mod (- let208 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (+ let195 let130 let200 let35))
(define-fun let211 () Int (* let197 let130))
(define-fun let212 () Bool (= (mod (- let211 let210) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int _33)
(define-fun let214 () Int (+ let180 let213 let131 let35))
(define-fun let215 () Int (* let213 let181))
(define-fun let216 () Bool (= (mod (- let215 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let213 let42))
(define-fun let218 () Int _32)
(define-fun let219 () Int (+ let100 let218 let217))
(define-fun let220 () Int (* let218 let100))
(define-fun let221 () Bool (= (mod (- let220 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let218 let42))
(define-fun let223 () Int _31)
(define-fun let224 () Int (+ let143 let223 let222))
(define-fun let225 () Int (* let223 let143))
(define-fun let226 () Bool (= (mod (- let225 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let223 let42))
(define-fun let228 () Int _4)
(define-fun let229 () Int (+ let228 let136 let227))
(define-fun let230 () Int (* let136 let228))
(define-fun let231 () Bool (= (mod (- let230 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int 2)
(define-fun let233 () Int (* let136 let42))
(define-fun let234 () Int (+ let69 let195 let233 let232))
(define-fun let235 () Int (* let197 let70))
(define-fun let236 () Bool (= (mod (- let235 let234) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int _28)
(define-fun let238 () Int (* let237 let64))
(define-fun let239 () Bool (= (mod (- let238 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int _27)
(define-fun let241 () Int (* let240 let143))
(define-fun let242 () Bool (= (mod (- let241 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int _26)
(define-fun let244 () Int (* let243 let70))
(define-fun let245 () Bool (= (mod (- let244 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int _25)
(define-fun let247 () Int (* let246 let143))
(define-fun let248 () Bool (= (mod (- let247 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int _24)
(define-fun let250 () Int (* let249 let176))
(define-fun let251 () Bool (= (mod (- let250 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let252 () Int _23)
(define-fun let253 () Int (* let252 let70))
(define-fun let254 () Bool (= (mod (- let253 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (* let179 let64))
(define-fun let256 () Bool (= (mod (- let255 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (* let143 let42))
(define-fun let258 () Int (+ let68 let64 let257))
(define-fun let259 () Int (* let68 let64))
(define-fun let260 () Bool (= (mod (- let259 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (* let64 let42))
(define-fun let262 () Int _1)
(define-fun let263 () Int (+ let262 let176 let261))
(define-fun let264 () Int (* let262 let176))
(define-fun let265 () Bool (= (mod (- let264 let263) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int _18)
(define-fun let267 () Int _15)
(define-fun let268 () Int (+ let267 let266 let124))
(define-fun let269 () Int (* let266 let267))
(define-fun let270 () Bool (= (mod (- let269 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let271 () Int (* let266 let42))
(define-fun let272 () Int _17)
(define-fun let273 () Int (+ let267 let272 let271))
(define-fun let274 () Int (* let272 let267))
(define-fun let275 () Bool (= (mod (- let274 let273) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let272 let42))
(define-fun let277 () Int (+ let179 let190 let276))
(define-fun let278 () Int (* let190 let179))
(define-fun let279 () Bool (= (mod (- let278 let277) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let267 let232))
(define-fun let281 () Int (+ let280 let204))
(define-fun let282 () Int (* let267 let267))
(define-fun let283 () Bool (= (mod (- let282 let281) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let267 let42))
(define-fun let285 () Int (* let179 let42))
(define-fun let286 () Int (+ let285 let176 let284 let35))
(define-fun let287 () Int (+ let285 let35))
(define-fun let288 () Int (* let287 let176))
(define-fun let289 () Bool (= (mod (- let288 let286) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let290 () Int _12)
(define-fun let291 () Int (+ let262 let290 let180))
(define-fun let292 () Int (* let290 let262))
(define-fun let293 () Bool (= (mod (- let292 let291) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let294 () Int (* let290 let42))
(define-fun let295 () Int _11)
(define-fun let296 () Int (+ let68 let295 let294))
(define-fun let297 () Int (* let295 let68))
(define-fun let298 () Bool (= (mod (- let297 let296) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let295 let42))
(define-fun let300 () Int (+ let228 let179 let299))
(define-fun let301 () Int (* let228 let179))
(define-fun let302 () Bool (= (mod (- let301 let300) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int _9)
(define-fun let304 () Int (+ let262 let303 let285))
(define-fun let305 () Int (* let303 let262))
(define-fun let306 () Bool (= (mod (- let305 let304) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let303 let42))
(define-fun let308 () Int _8)
(define-fun let309 () Int (+ let228 let308 let307))
(define-fun let310 () Int (* let308 let228))
(define-fun let311 () Bool (= (mod (- let310 let309) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let308 let42))
(define-fun let313 () Int _7)
(define-fun let314 () Int (+ let68 let313 let312))
(define-fun let315 () Int (* let313 let68))
(define-fun let316 () Bool (= (mod (- let315 let314) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Int (* let313 let42))
(define-fun let318 () Int _6)
(define-fun let319 () Int (+ let68 let318 let317))
(define-fun let320 () Int (* let318 let68))
(define-fun let321 () Bool (= (mod (- let320 let319) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let318 let42))
(define-fun let323 () Int _5)
(define-fun let324 () Int (+ let262 let323 let322))
(define-fun let325 () Int (* let323 let262))
(define-fun let326 () Bool (= (mod (- let325 let324) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Int (* let323 let42))
(define-fun let328 () Int (* let228 let232))
(define-fun let329 () Int (+ let328 let327))
(define-fun let330 () Int (* let228 let228))
(define-fun let331 () Bool (= (mod (- let330 let329) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let228 let42))
(define-fun let333 () Int _3)
(define-fun let334 () Int (+ let262 let333 let332))
(define-fun let335 () Int (* let333 let262))
(define-fun let336 () Bool (= (mod (- let335 let334) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Int (* let333 let42))
(define-fun let338 () Int _2)
(define-fun let339 () Int (+ let68 let338 let337))
(define-fun let340 () Int (* let338 let68))
(define-fun let341 () Bool (= (mod (- let340 let339) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let338 let42))
(define-fun let343 () Int (+ let68 let262 let342))
(define-fun let344 () Int (* let262 let68))
(define-fun let345 () Bool (= (mod (- let344 let343) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int (* let262 let262))
(define-fun let347 () Bool (= (mod (- let346 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let348 () Int (* let68 let68))
(define-fun let349 () Bool (= (mod (- let348 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Bool (and let349 let347 let345 let341 let336 let331 let326 let321 let316 let311 let306 let302 let298 let293 let289 let283 let279 let275 let270 let265 let260 let256 let254 let251 let248 let245 let242 let239 let236 let231 let226 let221 let216 let212 let209 let207 let203 let199 let193 let188 let183 let178 let175 let172 let170 let163 let158 let152 let149 let146 let142 let139 let135 let127 let123 let121 let113 let103 let98 let96 let92 let86 let82 let79 let73 let67 let63 let57 let51))
(define-fun let351 () Int (ite let1 let35 let38))
(define-fun let352 () Bool (= (mod (- let68 let351) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let353 () Int (ite let0 let35 let38))
(define-fun let354 () Bool (= (mod (- let262 let353) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Bool (and let354 let352))
(define-fun let356 () Bool (and let355 let350))
(define-fun let357 () Bool (=> let356 let41))
(define-fun let358 () Bool (not let357))
(define-fun let262!p () (Poly Int) (PConst _1))
(define-fun let35!p () (Poly Int) (PConst 1))
(define-fun let38!p () (Poly Int) (PConst 0))
(define-fun let353!p () (Poly Int) (PAdd (PMul (PConst sel_1) let35!p) (PMul (PSub (PConst 1) (PConst sel_1)) let38!p)))
(define-fun let68!p () (Poly Int) (PConst _0))
(define-fun let351!p () (Poly Int) (PAdd (PMul (PConst sel_2) let35!p) (PMul (PSub (PConst 1) (PConst sel_2)) let38!p)))
(define-fun let348!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let346!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let344!p () (Poly Int) (PMul let262!p let68!p))
(define-fun let338!p () (Poly Int) (PConst _2))
(define-fun let42!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let342!p () (Poly Int) (PMul let338!p let42!p))
(define-fun let343!p () (Poly Int) (PAdd (PAdd let68!p let262!p) let342!p))
(define-fun let340!p () (Poly Int) (PMul let338!p let68!p))
(define-fun let333!p () (Poly Int) (PConst _3))
(define-fun let337!p () (Poly Int) (PMul let333!p let42!p))
(define-fun let339!p () (Poly Int) (PAdd (PAdd let68!p let338!p) let337!p))
(define-fun let335!p () (Poly Int) (PMul let333!p let262!p))
(define-fun let228!p () (Poly Int) (PConst _4))
(define-fun let332!p () (Poly Int) (PMul let228!p let42!p))
(define-fun let334!p () (Poly Int) (PAdd (PAdd let262!p let333!p) let332!p))
(define-fun let330!p () (Poly Int) (PMul let228!p let228!p))
(define-fun let232!p () (Poly Int) (PConst 2))
(define-fun let328!p () (Poly Int) (PMul let228!p let232!p))
(define-fun let323!p () (Poly Int) (PConst _5))
(define-fun let327!p () (Poly Int) (PMul let323!p let42!p))
(define-fun let329!p () (Poly Int) (PAdd let328!p let327!p))
(define-fun let325!p () (Poly Int) (PMul let323!p let262!p))
(define-fun let318!p () (Poly Int) (PConst _6))
(define-fun let322!p () (Poly Int) (PMul let318!p let42!p))
(define-fun let324!p () (Poly Int) (PAdd (PAdd let262!p let323!p) let322!p))
(define-fun let320!p () (Poly Int) (PMul let318!p let68!p))
(define-fun let313!p () (Poly Int) (PConst _7))
(define-fun let317!p () (Poly Int) (PMul let313!p let42!p))
(define-fun let319!p () (Poly Int) (PAdd (PAdd let68!p let318!p) let317!p))
(define-fun let315!p () (Poly Int) (PMul let313!p let68!p))
(define-fun let308!p () (Poly Int) (PConst _8))
(define-fun let312!p () (Poly Int) (PMul let308!p let42!p))
(define-fun let314!p () (Poly Int) (PAdd (PAdd let68!p let313!p) let312!p))
(define-fun let310!p () (Poly Int) (PMul let308!p let228!p))
(define-fun let303!p () (Poly Int) (PConst _9))
(define-fun let307!p () (Poly Int) (PMul let303!p let42!p))
(define-fun let309!p () (Poly Int) (PAdd (PAdd let228!p let308!p) let307!p))
(define-fun let305!p () (Poly Int) (PMul let303!p let262!p))
(define-fun let179!p () (Poly Int) (PConst _10))
(define-fun let285!p () (Poly Int) (PMul let179!p let42!p))
(define-fun let304!p () (Poly Int) (PAdd (PAdd let262!p let303!p) let285!p))
(define-fun let301!p () (Poly Int) (PMul let228!p let179!p))
(define-fun let295!p () (Poly Int) (PConst _11))
(define-fun let299!p () (Poly Int) (PMul let295!p let42!p))
(define-fun let300!p () (Poly Int) (PAdd (PAdd let228!p let179!p) let299!p))
(define-fun let297!p () (Poly Int) (PMul let295!p let68!p))
(define-fun let290!p () (Poly Int) (PConst _12))
(define-fun let294!p () (Poly Int) (PMul let290!p let42!p))
(define-fun let296!p () (Poly Int) (PAdd (PAdd let68!p let295!p) let294!p))
(define-fun let292!p () (Poly Int) (PMul let290!p let262!p))
(define-fun let176!p () (Poly Int) (PConst _13))
(define-fun let180!p () (Poly Int) (PMul let176!p let42!p))
(define-fun let291!p () (Poly Int) (PAdd (PAdd let262!p let290!p) let180!p))
(define-fun let287!p () (Poly Int) (PAdd let285!p let35!p))
(define-fun let288!p () (Poly Int) (PMul let287!p let176!p))
(define-fun let267!p () (Poly Int) (PConst _15))
(define-fun let284!p () (Poly Int) (PMul let267!p let42!p))
(define-fun let286!p () (Poly Int) (PAdd (PAdd (PAdd let285!p let176!p) let284!p) let35!p))
(define-fun let282!p () (Poly Int) (PMul let267!p let267!p))
(define-fun let280!p () (Poly Int) (PMul let267!p let232!p))
(define-fun let190!p () (Poly Int) (PConst _16))
(define-fun let204!p () (Poly Int) (PMul let190!p let42!p))
(define-fun let281!p () (Poly Int) (PAdd let280!p let204!p))
(define-fun let278!p () (Poly Int) (PMul let190!p let179!p))
(define-fun let272!p () (Poly Int) (PConst _17))
(define-fun let276!p () (Poly Int) (PMul let272!p let42!p))
(define-fun let277!p () (Poly Int) (PAdd (PAdd let179!p let190!p) let276!p))
(define-fun let274!p () (Poly Int) (PMul let272!p let267!p))
(define-fun let266!p () (Poly Int) (PConst _18))
(define-fun let271!p () (Poly Int) (PMul let266!p let42!p))
(define-fun let273!p () (Poly Int) (PAdd (PAdd let267!p let272!p) let271!p))
(define-fun let269!p () (Poly Int) (PMul let266!p let267!p))
(define-fun let100!p () (Poly Int) (PConst _19))
(define-fun let124!p () (Poly Int) (PMul let100!p let42!p))
(define-fun let268!p () (Poly Int) (PAdd (PAdd let267!p let266!p) let124!p))
(define-fun let264!p () (Poly Int) (PMul let262!p let176!p))
(define-fun let64!p () (Poly Int) (PConst _20))
(define-fun let261!p () (Poly Int) (PMul let64!p let42!p))
(define-fun let263!p () (Poly Int) (PAdd (PAdd let262!p let176!p) let261!p))
(define-fun let259!p () (Poly Int) (PMul let68!p let64!p))
(define-fun let143!p () (Poly Int) (PConst _22))
(define-fun let257!p () (Poly Int) (PMul let143!p let42!p))
(define-fun let258!p () (Poly Int) (PAdd (PAdd let68!p let64!p) let257!p))
(define-fun let255!p () (Poly Int) (PMul let179!p let64!p))
(define-fun let252!p () (Poly Int) (PConst _23))
(define-fun let69!p () (Poly Int) (PMul let68!p let42!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let35!p))
(define-fun let253!p () (Poly Int) (PMul let252!p let70!p))
(define-fun let249!p () (Poly Int) (PConst _24))
(define-fun let250!p () (Poly Int) (PMul let249!p let176!p))
(define-fun let246!p () (Poly Int) (PConst _25))
(define-fun let247!p () (Poly Int) (PMul let246!p let143!p))
(define-fun let243!p () (Poly Int) (PConst _26))
(define-fun let244!p () (Poly Int) (PMul let243!p let70!p))
(define-fun let240!p () (Poly Int) (PConst _27))
(define-fun let241!p () (Poly Int) (PMul let240!p let143!p))
(define-fun let237!p () (Poly Int) (PConst _28))
(define-fun let238!p () (Poly Int) (PMul let237!p let64!p))
(define-fun let185!p () (Poly Int) (PConst _29))
(define-fun let195!p () (Poly Int) (PMul let185!p let42!p))
(define-fun let197!p () (Poly Int) (PAdd let195!p let35!p))
(define-fun let235!p () (Poly Int) (PMul let197!p let70!p))
(define-fun let136!p () (Poly Int) (PConst _30))
(define-fun let233!p () (Poly Int) (PMul let136!p let42!p))
(define-fun let234!p () (Poly Int) (PAdd (PAdd (PAdd let69!p let195!p) let233!p) let232!p))
(define-fun let230!p () (Poly Int) (PMul let136!p let228!p))
(define-fun let223!p () (Poly Int) (PConst _31))
(define-fun let227!p () (Poly Int) (PMul let223!p let42!p))
(define-fun let229!p () (Poly Int) (PAdd (PAdd let228!p let136!p) let227!p))
(define-fun let225!p () (Poly Int) (PMul let223!p let143!p))
(define-fun let218!p () (Poly Int) (PConst _32))
(define-fun let222!p () (Poly Int) (PMul let218!p let42!p))
(define-fun let224!p () (Poly Int) (PAdd (PAdd let143!p let223!p) let222!p))
(define-fun let220!p () (Poly Int) (PMul let218!p let100!p))
(define-fun let213!p () (Poly Int) (PConst _33))
(define-fun let217!p () (Poly Int) (PMul let213!p let42!p))
(define-fun let219!p () (Poly Int) (PAdd (PAdd let100!p let218!p) let217!p))
(define-fun let181!p () (Poly Int) (PAdd let180!p let35!p))
(define-fun let215!p () (Poly Int) (PMul let213!p let181!p))
(define-fun let130!p () (Poly Int) (PConst _34))
(define-fun let131!p () (Poly Int) (PMul let130!p let42!p))
(define-fun let214!p () (Poly Int) (PAdd (PAdd (PAdd let180!p let213!p) let131!p) let35!p))
(define-fun let211!p () (Poly Int) (PMul let197!p let130!p))
(define-fun let153!p () (Poly Int) (PConst _35))
(define-fun let200!p () (Poly Int) (PMul let153!p let42!p))
(define-fun let210!p () (Poly Int) (PAdd (PAdd (PAdd let195!p let130!p) let200!p) let35!p))
(define-fun let208!p () (Poly Int) (PMul let190!p let130!p))
(define-fun let75!p () (Poly Int) (PConst _39))
(define-fun let205!p () (Poly Int) (PAdd let204!p let35!p))
(define-fun let206!p () (Poly Int) (PMul let205!p let100!p))
(define-fun let74!p () (Poly Int) (PConst _40))
(define-fun let201!p () (Poly Int) (PAdd (PAdd let200!p let75!p) let74!p))
(define-fun let202!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let114!p () (Poly Int) (PConst _42))
(define-fun let198!p () (Poly Int) (PMul let197!p let136!p))
(define-fun let71!p () (Poly Int) (PConst _44))
(define-fun let194!p () (Poly Int) (PMul let71!p let42!p))
(define-fun let196!p () (Poly Int) (PAdd (PAdd (PAdd let195!p let136!p) let194!p) let35!p))
(define-fun let192!p () (Poly Int) (PMul let190!p let181!p))
(define-fun let184!p () (Poly Int) (PConst _45))
(define-fun let189!p () (Poly Int) (PMul let184!p let42!p))
(define-fun let191!p () (Poly Int) (PAdd (PAdd (PAdd let180!p let190!p) let189!p) let35!p))
(define-fun let187!p () (Poly Int) (PMul let184!p let185!p))
(define-fun let159!p () (Poly Int) (PConst _46))
(define-fun let160!p () (Poly Int) (PMul let159!p let42!p))
(define-fun let186!p () (Poly Int) (PAdd (PAdd let185!p let184!p) let160!p))
(define-fun let182!p () (Poly Int) (PMul let181!p let179!p))
(define-fun let108!p () (Poly Int) (PConst _50))
(define-fun let177!p () (Poly Int) (PMul let176!p let143!p))
(define-fun let106!p () (Poly Int) (PConst _51))
(define-fun let173!p () (Poly Int) (PAdd let108!p let106!p))
(define-fun let174!p () (Poly Int) (PMul let173!p let130!p))
(define-fun let88!p () (Poly Int) (PConst _56))
(define-fun let109!p () (Poly Int) (PMul let108!p let42!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let42!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd let109!p let107!p) let35!p))
(define-fun let171!p () (Poly Int) (PMul let111!p let159!p))
(define-fun let87!p () (Poly Int) (PConst _57))
(define-fun let166!p () (Poly Int) (PMul let75!p let42!p))
(define-fun let165!p () (Poly Int) (PMul let74!p let42!p))
(define-fun let168!p () (Poly Int) (PAdd (PAdd let166!p let165!p) let35!p))
(define-fun let169!p () (Poly Int) (PMul let168!p let159!p))
(define-fun let93!p () (Poly Int) (PConst _59))
(define-fun let164!p () (Poly Int) (PMul let93!p let42!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let166!p let165!p) let159!p) let164!p) let35!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let93!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let154!p () (Poly Int) (PConst _60))
(define-fun let155!p () (Poly Int) (PMul let154!p let42!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let35!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let153!p))
(define-fun let150!p () (Poly Int) (PConst _62))
(define-fun let89!p () (Poly Int) (PAdd let88!p let87!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let89!p))
(define-fun let147!p () (Poly Int) (PConst _63))
(define-fun let148!p () (Poly Int) (PMul let147!p let89!p))
(define-fun let144!p () (Poly Int) (PConst _64))
(define-fun let145!p () (Poly Int) (PMul let144!p let143!p))
(define-fun let140!p () (Poly Int) (PConst _65))
(define-fun let141!p () (Poly Int) (PMul let140!p let71!p))
(define-fun let137!p () (Poly Int) (PConst _66))
(define-fun let138!p () (Poly Int) (PMul let137!p let136!p))
(define-fun let129!p () (Poly Int) (PConst _67))
(define-fun let133!p () (Poly Int) (PAdd let131!p let35!p))
(define-fun let134!p () (Poly Int) (PMul let133!p let129!p))
(define-fun let105!p () (Poly Int) (PConst _68))
(define-fun let128!p () (Poly Int) (PMul let105!p let42!p))
(define-fun let132!p () (Poly Int) (PAdd (PAdd (PAdd let131!p let129!p) let128!p) let35!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let35!p))
(define-fun let126!p () (Poly Int) (PMul let100!p let125!p))
(define-fun let117!p () (Poly Int) (PConst _70))
(define-fun let118!p () (Poly Int) (PMul let117!p let42!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let35!p))
(define-fun let122!p () (Poly Int) (PMul let117!p let105!p))
(define-fun let47!p () (Poly Int) (PConst _74))
(define-fun let115!p () (Poly Int) (PMul let114!p let42!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let35!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let116!p))
(define-fun let46!p () (Poly Int) (PConst _75))
(define-fun let112!p () (Poly Int) (PMul let111!p let105!p))
(define-fun let54!p () (Poly Int) (PConst _77))
(define-fun let104!p () (Poly Int) (PMul let54!p let42!p))
(define-fun let110!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let109!p let107!p) let105!p) let104!p) let35!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let74!p))
(define-fun let102!p () (Poly Int) (PMul let76!p let100!p))
(define-fun let83!p () (Poly Int) (PConst _78))
(define-fun let99!p () (Poly Int) (PMul let83!p let42!p))
(define-fun let101!p () (Poly Int) (PAdd (PAdd (PAdd let100!p let75!p) let74!p) let99!p))
(define-fun let97!p () (Poly Int) (PMul let71!p let83!p))
(define-fun let94!p () (Poly Int) (PConst _79))
(define-fun let95!p () (Poly Int) (PMul let94!p let93!p))
(define-fun let90!p () (Poly Int) (PConst _80))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let84!p () (Poly Int) (PConst _81))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let80!p () (Poly Int) (PConst _82))
(define-fun let81!p () (Poly Int) (PMul let80!p let71!p))
(define-fun let77!p () (Poly Int) (PConst _83))
(define-fun let78!p () (Poly Int) (PMul let77!p let76!p))
(define-fun let60!p () (Poly Int) (PConst _84))
(define-fun let72!p () (Poly Int) (PMul let71!p let70!p))
(define-fun let65!p () (Poly Int) (PConst _85))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let59!p () (Poly Int) (PConst _86))
(define-fun let62!p () (Poly Int) (PMul let59!p let60!p))
(define-fun let53!p () (Poly Int) (PConst _87))
(define-fun let58!p () (Poly Int) (PMul let53!p let42!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let60!p let59!p) let58!p))
(define-fun let56!p () (Poly Int) (PMul let53!p let54!p))
(define-fun let45!p () (Poly Int) (PConst _88))
(define-fun let52!p () (Poly Int) (PMul let45!p let42!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd let54!p let53!p) let52!p))
(define-fun let49!p () (Poly Int) (PAdd let47!p let46!p))
(define-fun let50!p () (Poly Int) (PMul let45!p let49!p))
(define-fun let43!p () (Poly Int) (PConst _89))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd let47!p let46!p) let45!p) let44!p))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _89 0)) ; native 2
(assert (< _89 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _88 0)) ; native 4
(assert (< _88 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _75 0)) ; native 6
(assert (< _75 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _74 0)) ; native 8
(assert (< _74 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _87 0)) ; native 10
(assert (< _87 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _77 0)) ; native 12
(assert (< _77 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _86 0)) ; native 14
(assert (< _86 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _84 0)) ; native 16
(assert (< _84 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _20 0)) ; native 18
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _85 0)) ; native 20
(assert (< _85 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _0 0)) ; native 22
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _44 0)) ; native 24
(assert (< _44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _40 0)) ; native 26
(assert (< _40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _39 0)) ; native 28
(assert (< _39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _83 0)) ; native 30
(assert (< _83 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _82 0)) ; native 32
(assert (< _82 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _78 0)) ; native 34
(assert (< _78 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _81 0)) ; native 36
(assert (< _81 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _57 0)) ; native 38
(assert (< _57 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _56 0)) ; native 40
(assert (< _56 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _80 0)) ; native 42
(assert (< _80 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _59 0)) ; native 44
(assert (< _59 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _79 0)) ; native 46
(assert (< _79 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _19 0)) ; native 48
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _68 0)) ; native 50
(assert (< _68 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _51 0)) ; native 52
(assert (< _51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _50 0)) ; native 54
(assert (< _50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _42 0)) ; native 56
(assert (< _42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _70 0)) ; native 58
(assert (< _70 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _67 0)) ; native 60
(assert (< _67 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _34 0)) ; native 62
(assert (< _34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= _30 0)) ; native 64
(assert (< _30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= _66 0)) ; native 66
(assert (< _66 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= _65 0)) ; native 68
(assert (< _65 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= _22 0)) ; native 70
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= _64 0)) ; native 72
(assert (< _64 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= _63 0)) ; native 74
(assert (< _63 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= _62 0)) ; native 76
(assert (< _62 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= _35 0)) ; native 78
(assert (< _35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= _60 0)) ; native 80
(assert (< _60 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= _46 0)) ; native 82
(assert (< _46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= _13 0)) ; native 84
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= _10 0)) ; native 86
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= _45 0)) ; native 88
(assert (< _45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= _29 0)) ; native 90
(assert (< _29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= _16 0)) ; native 92
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= _33 0)) ; native 94
(assert (< _33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= _32 0)) ; native 96
(assert (< _32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= _31 0)) ; native 98
(assert (< _31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= _4 0)) ; native 100
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= _28 0)) ; native 102
(assert (< _28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= _27 0)) ; native 104
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= _26 0)) ; native 106
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= _25 0)) ; native 108
(assert (< _25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= _24 0)) ; native 110
(assert (< _24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= _23 0)) ; native 112
(assert (< _23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= _1 0)) ; native 114
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= _18 0)) ; native 116
(assert (< _18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= _15 0)) ; native 118
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= _17 0)) ; native 120
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= _12 0)) ; native 122
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= _11 0)) ; native 124
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= _9 0)) ; native 126
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= _8 0)) ; native 128
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= _7 0)) ; native 130
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= _6 0)) ; native 132
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= _5 0)) ; native 134
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= _3 0)) ; native 136
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= _2 0)) ; native 138
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert let354) ; native 140
(assert let352) ; native 141
(assert let349) ; native 142
(assert let347) ; native 143
(assert let345) ; native 144
(assert let341) ; native 145
(assert let336) ; native 146
(assert let331) ; native 147
(assert let326) ; native 148
(assert let321) ; native 149
(assert let316) ; native 150
(assert let311) ; native 151
(assert let306) ; native 152
(assert let302) ; native 153
(assert let298) ; native 154
(assert let293) ; native 155
(assert let289) ; native 156
(assert let283) ; native 157
(assert let279) ; native 158
(assert let275) ; native 159
(assert let270) ; native 160
(assert let265) ; native 161
(assert let260) ; native 162
(assert let256) ; native 163
(assert let254) ; native 164
(assert let251) ; native 165
(assert let248) ; native 166
(assert let245) ; native 167
(assert let242) ; native 168
(assert let239) ; native 169
(assert let236) ; native 170
(assert let231) ; native 171
(assert let226) ; native 172
(assert let221) ; native 173
(assert let216) ; native 174
(assert let212) ; native 175
(assert let209) ; native 176
(assert let207) ; native 177
(assert let203) ; native 178
(assert let199) ; native 179
(assert let193) ; native 180
(assert let188) ; native 181
(assert let183) ; native 182
(assert let178) ; native 183
(assert let175) ; native 184
(assert let172) ; native 185
(assert let170) ; native 186
(assert let163) ; native 187
(assert let158) ; native 188
(assert let152) ; native 189
(assert let149) ; native 190
(assert let146) ; native 191
(assert let142) ; native 192
(assert let139) ; native 193
(assert let135) ; native 194
(assert let127) ; native 195
(assert let123) ; native 196
(assert let121) ; native 197
(assert let113) ; native 198
(assert let103) ; native 199
(assert let98) ; native 200
(assert let96) ; native 201
(assert let92) ; native 202
(assert let86) ; native 203
(assert let82) ; native 204
(assert let79) ; native 205
(assert let73) ; native 206
(assert let67) ; native 207
(assert let63) ; native 208
(assert let57) ; native 209
(assert let51) ; native 210
(assert (not let41)) ; native 211
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let1 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let262!p let353!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let68!p let351!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let348!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let346!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let344!p let343!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let340!p let339!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let335!p let334!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let330!p let329!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let325!p let324!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let320!p let319!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let315!p let314!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let310!p let309!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let305!p let304!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let301!p let300!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let297!p let296!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let292!p let291!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let288!p let286!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let282!p let281!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let278!p let277!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let274!p let273!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let269!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let264!p let263!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let259!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let255!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let253!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let250!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let247!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let244!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let241!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let238!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let235!p let234!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let230!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let225!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let220!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let215!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let211!p let210!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let208!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let206!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let202!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let198!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let192!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let187!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let182!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let177!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let174!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let171!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let169!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let162!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let157!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let151!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let148!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let145!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let141!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let138!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let134!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let126!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let122!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let120!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let112!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let102!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let97!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let95!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let91!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let85!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let81!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let78!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let72!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let66!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let50!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
