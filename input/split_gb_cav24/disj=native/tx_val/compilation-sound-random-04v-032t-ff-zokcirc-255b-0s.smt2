; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-04v-032t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 51/51/51/51 disj 0/0/0/0 neg 1/0/1/0 other 104/0/104/0; selectors 4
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
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun return_n2 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n51 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n50 () Int)
(declare-fun mul_n36 () Int)
(declare-fun mul_n49 () Int)
(declare-fun mul_n37 () Int)
(declare-fun mul_n48 () Int)
(declare-fun mul_n43 () Int)
(declare-fun mul_n47 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n46 () Int)
(declare-fun mul_n45 () Int)
(declare-fun mul_n42 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n44 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n38 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n8 () Int)
(declare-fun a_n4 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n41 () Int)
(declare-fun mul_n39 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n40 () Int)
(declare-fun mul_n29 () Int)
(declare-fun mul_n30 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n35 () Int)
(declare-fun mul_n33 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n34 () Int)
(declare-fun mul_n32 () Int)
(declare-fun mul_n31 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n28 () Int)
(declare-fun mul_n27 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n26 () Int)
(declare-fun mul_n25 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n19 () Int)
(declare-fun mul_n18 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n6 () Int)
(declare-fun mul_n5 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool b)
(define-fun let2 () Bool d)
(define-fun let3 () Bool c)
(define-fun let4 () Bool (and let0 let3 let1 let2))
(define-fun let5 () Bool (= let0 let4))
(define-fun let6 () Bool (= let5 let1))
(define-fun let7 () Bool (= let6 let6))
(define-fun let8 () Bool (=> let7 let0))
(define-fun let9 () Bool (not let8))
(define-fun let10 () Bool (ite let1 let2 let3))
(define-fun let11 () Bool (or let5 let10 let3 let10))
(define-fun let12 () Bool (= let11 let9))
(define-fun let13 () Bool (not let12))
(define-fun let14 () Bool (ite let10 let0 let4))
(define-fun let15 () Bool (and let14 let7 let8 let5 let4))
(define-fun let16 () Bool (ite let14 let11 let15))
(define-fun let17 () Bool (not let11))
(define-fun let18 () Bool (ite let17 let16 let12))
(define-fun let19 () Bool (ite let16 let17 let15))
(define-fun let20 () Bool (and let19 let19 let6 let18 let14 let2))
(define-fun let21 () Bool (= let9 let9))
(define-fun let22 () Bool (or let21 let4 let20))
(define-fun let23 () Bool (=> let22 let6))
(define-fun let24 () Bool (= let10 let21))
(define-fun let25 () Bool (or let24 let23 let15))
(define-fun let26 () Bool (=> let14 let17))
(define-fun let27 () Bool (=> let17 let3))
(define-fun let28 () Bool (ite let12 let21 let19))
(define-fun let29 () Bool (and let28 let20 let28 let7))
(define-fun let30 () Bool (and let29 let27))
(define-fun let31 () Bool (= let16 let12))
(define-fun let32 () Bool (=> let31 let29))
(define-fun let33 () Bool (or let32 let8 let1))
(define-fun let34 () Bool (and let33 let30 let26 let25 let13 let9))
(define-fun let35 () Int return_n2)
(define-fun let36 () Int 1)
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Bool (= let37 let34))
(define-fun let39 () Int 0)
(define-fun let40 () Bool (= (mod (- let39 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (or let37 let40))
(define-fun let42 () Bool (and let41 let38))
(define-fun let43 () Int mul_n11)
(define-fun let44 () Int mul_n51)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let48 () Int mul_n15)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int mul_n16)
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () Int (+ let51 let49 let43 let36))
(define-fun let53 () Int mul_n50)
(define-fun let54 () Int (* let53 let52))
(define-fun let55 () Bool (= (mod (- let54 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int mul_n36)
(define-fun let57 () Int (* let56 let47))
(define-fun let58 () Int (+ let57 let36))
(define-fun let59 () Int mul_n49)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Bool (= (mod (- let60 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int mul_n37)
(define-fun let63 () Int (* let62 let47))
(define-fun let64 () Int (+ let63 let36))
(define-fun let65 () Int mul_n48)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Bool (= (mod (- let66 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int mul_n43)
(define-fun let69 () Int mul_n47)
(define-fun let70 () Int (* let69 let47))
(define-fun let71 () Int (+ let70 let36))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Bool (= (mod (- let72 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int b_n3)
(define-fun let75 () Int (* let74 let47))
(define-fun let76 () Int (+ let75 let36))
(define-fun let77 () Int mul_n46)
(define-fun let78 () Int (* let77 let76))
(define-fun let79 () Bool (= (mod (- let78 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int mul_n45)
(define-fun let81 () Int (* let80 let43))
(define-fun let82 () Bool (= (mod (- let81 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int mul_n42)
(define-fun let84 () Int (* let83 let47))
(define-fun let85 () Int (+ let84 let36))
(define-fun let86 () Int mul_n22)
(define-fun let87 () Int (* let86 let47))
(define-fun let88 () Int mul_n44)
(define-fun let89 () Int mul_n21)
(define-fun let90 () Int (* let89 let47))
(define-fun let91 () Int (+ let51 let90 let49 let88 let87 let43 let36))
(define-fun let92 () Int (* let91 let85))
(define-fun let93 () Bool (= (mod (- let92 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let43 let47))
(define-fun let95 () Int (+ let50 let94 let48))
(define-fun let96 () Int 2)
(define-fun let97 () Int (* let86 let96))
(define-fun let98 () Int (* let89 let96))
(define-fun let99 () Int (+ let98 let97))
(define-fun let100 () Int (* let99 let95))
(define-fun let101 () Bool (= (mod (- let100 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int mul_n38)
(define-fun let103 () Int (* let102 let47))
(define-fun let104 () Int (+ let103 let36))
(define-fun let105 () Int (* let83 let104))
(define-fun let106 () Bool (= (mod (- let105 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let74 let96))
(define-fun let108 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let109 () Int mul_n9)
(define-fun let110 () Int (* let109 let108))
(define-fun let111 () Int mul_n8)
(define-fun let112 () Int (* let111 let96))
(define-fun let113 () Int a_n4)
(define-fun let114 () Int (* let113 let108))
(define-fun let115 () Int mul_n7)
(define-fun let116 () Int (* let115 let108))
(define-fun let117 () Int mul_n10)
(define-fun let118 () Int (+ let117 let116 let114 let112 let110 let107 let36))
(define-fun let119 () Int mul_n41)
(define-fun let120 () Int (* let119 let118))
(define-fun let121 () Bool (= (mod (- let120 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int mul_n39)
(define-fun let123 () Int mul_n24)
(define-fun let124 () Int (+ let123 let89 let122))
(define-fun let125 () Int mul_n40)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Bool (= (mod (- let126 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int mul_n29)
(define-fun let129 () Int (* let124 let128))
(define-fun let130 () Bool (= (mod (- let129 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let43 let108))
(define-fun let132 () Int mul_n30)
(define-fun let133 () Int (* let123 let47))
(define-fun let134 () Int (+ let133 let90 let132 let131 let36))
(define-fun let135 () Int (* let95 let134))
(define-fun let136 () Bool (= (mod (- let135 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int c_n1)
(define-fun let138 () Int (* let137 let47))
(define-fun let139 () Int (+ let138 let36))
(define-fun let140 () Int (* let48 let139))
(define-fun let141 () Bool (= (mod (- let140 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (+ let49 let36))
(define-fun let143 () Int mul_n17)
(define-fun let144 () Int (+ let143 let115))
(define-fun let145 () Int (* let144 let142))
(define-fun let146 () Bool (= (mod (- let145 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (+ let90 let36))
(define-fun let148 () Int mul_n35)
(define-fun let149 () Int (* let148 let147))
(define-fun let150 () Bool (= (mod (- let149 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int mul_n33)
(define-fun let152 () Int mul_n12)
(define-fun let153 () Int mul_n34)
(define-fun let154 () Int (* let153 let47))
(define-fun let155 () Int (+ let154 let152 let137 let132 let131 let36))
(define-fun let156 () Int (* let155 let151))
(define-fun let157 () Bool (= (mod (- let156 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (+ let132 let131 let36))
(define-fun let159 () Int (* let137 let96))
(define-fun let160 () Int (* let152 let96))
(define-fun let161 () Int (+ let160 let159))
(define-fun let162 () Int (* let161 let158))
(define-fun let163 () Bool (= (mod (- let162 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let109 let47))
(define-fun let165 () Int (* let113 let47))
(define-fun let166 () Int (* let115 let47))
(define-fun let167 () Int (+ let111 let166 let165 let164 let74 let36))
(define-fun let168 () Int mul_n32)
(define-fun let169 () Int (* let168 let47))
(define-fun let170 () Int (+ let169 let36))
(define-fun let171 () Int (* let170 let167))
(define-fun let172 () Bool (= (mod (- let171 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let128 let47))
(define-fun let174 () Int (+ let173 let36))
(define-fun let175 () Int mul_n31)
(define-fun let176 () Int (* let175 let174))
(define-fun let177 () Bool (= (mod (- let176 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (+ let166 let36))
(define-fun let179 () Int (* let43 let96))
(define-fun let180 () Int (* let132 let47))
(define-fun let181 () Int (+ let180 let179))
(define-fun let182 () Int (* let181 let178))
(define-fun let183 () Bool (= (mod (- let182 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let179 let43))
(define-fun let185 () Bool (= (mod (- let184 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int d_n0)
(define-fun let187 () Int mul_n28)
(define-fun let188 () Int (* let187 let186))
(define-fun let189 () Bool (= (mod (- let188 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int mul_n27)
(define-fun let191 () Int mul_n23)
(define-fun let192 () Int (+ let50 let191 let48 let94))
(define-fun let193 () Int mul_n26)
(define-fun let194 () Int (* let193 let192))
(define-fun let195 () Bool (= (mod (- let194 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let111 let47))
(define-fun let197 () Int (+ let196 let115 let113 let109 let75))
(define-fun let198 () Int mul_n25)
(define-fun let199 () Int (* let198 let197))
(define-fun let200 () Bool (= (mod (- let199 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (+ let123 let89))
(define-fun let202 () Int (* let201 let201))
(define-fun let203 () Bool (= (mod (- let202 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (+ let90 let48))
(define-fun let205 () Int (+ let89 let86))
(define-fun let206 () Int (* let205 let204))
(define-fun let207 () Bool (= (mod (- let206 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (+ let51 let89 let49 let86 let43))
(define-fun let209 () Int (* let48 let208))
(define-fun let210 () Bool (= (mod (- let209 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (+ let90 let49 let36))
(define-fun let212 () Int (* let144 let211))
(define-fun let213 () Bool (= (mod (- let212 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int mul_n20)
(define-fun let215 () Int (* let214 let115))
(define-fun let216 () Bool (= (mod (- let215 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (+ let111 let165 let166 let36))
(define-fun let218 () Int mul_n19)
(define-fun let219 () Int (* let218 let217))
(define-fun let220 () Bool (= (mod (- let219 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (+ let94 let36))
(define-fun let222 () Int mul_n18)
(define-fun let223 () Int (* let222 let221))
(define-fun let224 () Bool (= (mod (- let223 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let144 let118))
(define-fun let226 () Bool (= (mod (- let225 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (+ let113 let166))
(define-fun let228 () Int (+ let152 let137))
(define-fun let229 () Int (* let228 let227))
(define-fun let230 () Bool (= (mod (- let229 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let48 let108))
(define-fun let232 () Int (+ let231 let96))
(define-fun let233 () Int (* let232 let43))
(define-fun let234 () Bool (= (mod (- let233 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let152 let47))
(define-fun let236 () Int (+ let235 let138 let36))
(define-fun let237 () Int mul_n14)
(define-fun let238 () Int (* let237 let236))
(define-fun let239 () Bool (= (mod (- let238 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let240 () Int mul_n13)
(define-fun let241 () Int (* let240 let139))
(define-fun let242 () Bool (= (mod (- let241 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (+ let196 let113 let115))
(define-fun let244 () Int (* let243 let236))
(define-fun let245 () Bool (= (mod (- let244 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let246 () Int (+ let186 let138))
(define-fun let247 () Int (* let74 let246))
(define-fun let248 () Bool (= (mod (- let247 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (+ let165 let36))
(define-fun let250 () Int (+ let112 let117 let116 let114 let110 let107 let36))
(define-fun let251 () Int (* let250 let249))
(define-fun let252 () Bool (= (mod (- let251 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let74 let108))
(define-fun let254 () Int (* let109 let96))
(define-fun let255 () Int (* let113 let96))
(define-fun let256 () Int (* let115 let96))
(define-fun let257 () Int (* let111 let108))
(define-fun let258 () Int (+ let257 let256 let255 let254 let253))
(define-fun let259 () Int (* let258 let197))
(define-fun let260 () Bool (= (mod (- let259 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (+ let112 let114 let116 let96))
(define-fun let262 () Int (* let261 let74))
(define-fun let263 () Bool (= (mod (- let262 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let255 let115))
(define-fun let265 () Bool (= (mod (- let264 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int mul_n6)
(define-fun let267 () Int (* let266 let186))
(define-fun let268 () Bool (= (mod (- let267 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int mul_n5)
(define-fun let270 () Int (* let269 let74))
(define-fun let271 () Bool (= (mod (- let270 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let113 let137))
(define-fun let273 () Bool (= (mod (- let272 let269) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Bool (and let273 let271 let268 let265 let263 let260 let252 let248 let245 let242 let239 let234 let230 let226 let224 let220 let216 let213 let210 let207 let203 let200 let195 let189 let185 let183 let177 let172 let163 let157 let150 let146 let141 let136 let130 let127 let121 let106 let101 let93 let82 let79 let73 let67 let61 let55 let46))
(define-fun let275 () Int (ite let1 let36 let39))
(define-fun let276 () Bool (= (mod (- let74 let275) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (ite let3 let36 let39))
(define-fun let278 () Bool (= (mod (- let137 let277) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (ite let2 let36 let39))
(define-fun let280 () Bool (= (mod (- let186 let279) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (ite let0 let36 let39))
(define-fun let282 () Bool (= (mod (- let113 let281) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Bool (and let282 let280 let278 let276))
(define-fun let284 () Bool (and let283 let274))
(define-fun let285 () Bool (=> let284 let42))
(define-fun let286 () Bool (not let285))
(define-fun let113!p () (Poly Int) (PConst a_n4))
(define-fun let36!p () (Poly Int) (PConst 1))
(define-fun let39!p () (Poly Int) (PConst 0))
(define-fun let281!p () (Poly Int) (PAdd (PMul (PConst sel_1) let36!p) (PMul (PSub (PConst 1) (PConst sel_1)) let39!p)))
(define-fun let186!p () (Poly Int) (PConst d_n0))
(define-fun let279!p () (Poly Int) (PAdd (PMul (PConst sel_2) let36!p) (PMul (PSub (PConst 1) (PConst sel_2)) let39!p)))
(define-fun let137!p () (Poly Int) (PConst c_n1))
(define-fun let277!p () (Poly Int) (PAdd (PMul (PConst sel_3) let36!p) (PMul (PSub (PConst 1) (PConst sel_3)) let39!p)))
(define-fun let74!p () (Poly Int) (PConst b_n3))
(define-fun let275!p () (Poly Int) (PAdd (PMul (PConst sel_4) let36!p) (PMul (PSub (PConst 1) (PConst sel_4)) let39!p)))
(define-fun let272!p () (Poly Int) (PMul let113!p let137!p))
(define-fun let269!p () (Poly Int) (PConst mul_n5))
(define-fun let270!p () (Poly Int) (PMul let269!p let74!p))
(define-fun let266!p () (Poly Int) (PConst mul_n6))
(define-fun let267!p () (Poly Int) (PMul let266!p let186!p))
(define-fun let115!p () (Poly Int) (PConst mul_n7))
(define-fun let96!p () (Poly Int) (PConst 2))
(define-fun let255!p () (Poly Int) (PMul let113!p let96!p))
(define-fun let264!p () (Poly Int) (PMul let255!p let115!p))
(define-fun let111!p () (Poly Int) (PConst mul_n8))
(define-fun let112!p () (Poly Int) (PMul let111!p let96!p))
(define-fun let108!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let114!p () (Poly Int) (PMul let113!p let108!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let108!p))
(define-fun let261!p () (Poly Int) (PAdd (PAdd (PAdd let112!p let114!p) let116!p) let96!p))
(define-fun let262!p () (Poly Int) (PMul let261!p let74!p))
(define-fun let109!p () (Poly Int) (PConst mul_n9))
(define-fun let257!p () (Poly Int) (PMul let111!p let108!p))
(define-fun let256!p () (Poly Int) (PMul let115!p let96!p))
(define-fun let254!p () (Poly Int) (PMul let109!p let96!p))
(define-fun let253!p () (Poly Int) (PMul let74!p let108!p))
(define-fun let258!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let257!p let256!p) let255!p) let254!p) let253!p))
(define-fun let47!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let196!p () (Poly Int) (PMul let111!p let47!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let47!p))
(define-fun let197!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let196!p let115!p) let113!p) let109!p) let75!p))
(define-fun let259!p () (Poly Int) (PMul let258!p let197!p))
(define-fun let117!p () (Poly Int) (PConst mul_n10))
(define-fun let110!p () (Poly Int) (PMul let109!p let108!p))
(define-fun let107!p () (Poly Int) (PMul let74!p let96!p))
(define-fun let250!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let112!p let117!p) let116!p) let114!p) let110!p) let107!p) let36!p))
(define-fun let165!p () (Poly Int) (PMul let113!p let47!p))
(define-fun let249!p () (Poly Int) (PAdd let165!p let36!p))
(define-fun let251!p () (Poly Int) (PMul let250!p let249!p))
(define-fun let43!p () (Poly Int) (PConst mul_n11))
(define-fun let138!p () (Poly Int) (PMul let137!p let47!p))
(define-fun let246!p () (Poly Int) (PAdd let186!p let138!p))
(define-fun let247!p () (Poly Int) (PMul let74!p let246!p))
(define-fun let152!p () (Poly Int) (PConst mul_n12))
(define-fun let243!p () (Poly Int) (PAdd (PAdd let196!p let113!p) let115!p))
(define-fun let235!p () (Poly Int) (PMul let152!p let47!p))
(define-fun let236!p () (Poly Int) (PAdd (PAdd let235!p let138!p) let36!p))
(define-fun let244!p () (Poly Int) (PMul let243!p let236!p))
(define-fun let240!p () (Poly Int) (PConst mul_n13))
(define-fun let139!p () (Poly Int) (PAdd let138!p let36!p))
(define-fun let241!p () (Poly Int) (PMul let240!p let139!p))
(define-fun let237!p () (Poly Int) (PConst mul_n14))
(define-fun let238!p () (Poly Int) (PMul let237!p let236!p))
(define-fun let48!p () (Poly Int) (PConst mul_n15))
(define-fun let231!p () (Poly Int) (PMul let48!p let108!p))
(define-fun let232!p () (Poly Int) (PAdd let231!p let96!p))
(define-fun let233!p () (Poly Int) (PMul let232!p let43!p))
(define-fun let50!p () (Poly Int) (PConst mul_n16))
(define-fun let228!p () (Poly Int) (PAdd let152!p let137!p))
(define-fun let166!p () (Poly Int) (PMul let115!p let47!p))
(define-fun let227!p () (Poly Int) (PAdd let113!p let166!p))
(define-fun let229!p () (Poly Int) (PMul let228!p let227!p))
(define-fun let143!p () (Poly Int) (PConst mul_n17))
(define-fun let144!p () (Poly Int) (PAdd let143!p let115!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let117!p let116!p) let114!p) let112!p) let110!p) let107!p) let36!p))
(define-fun let225!p () (Poly Int) (PMul let144!p let118!p))
(define-fun let222!p () (Poly Int) (PConst mul_n18))
(define-fun let94!p () (Poly Int) (PMul let43!p let47!p))
(define-fun let221!p () (Poly Int) (PAdd let94!p let36!p))
(define-fun let223!p () (Poly Int) (PMul let222!p let221!p))
(define-fun let218!p () (Poly Int) (PConst mul_n19))
(define-fun let217!p () (Poly Int) (PAdd (PAdd (PAdd let111!p let165!p) let166!p) let36!p))
(define-fun let219!p () (Poly Int) (PMul let218!p let217!p))
(define-fun let214!p () (Poly Int) (PConst mul_n20))
(define-fun let215!p () (Poly Int) (PMul let214!p let115!p))
(define-fun let89!p () (Poly Int) (PConst mul_n21))
(define-fun let90!p () (Poly Int) (PMul let89!p let47!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let47!p))
(define-fun let211!p () (Poly Int) (PAdd (PAdd let90!p let49!p) let36!p))
(define-fun let212!p () (Poly Int) (PMul let144!p let211!p))
(define-fun let86!p () (Poly Int) (PConst mul_n22))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
(define-fun let208!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let51!p let89!p) let49!p) let86!p) let43!p))
(define-fun let209!p () (Poly Int) (PMul let48!p let208!p))
(define-fun let191!p () (Poly Int) (PConst mul_n23))
(define-fun let205!p () (Poly Int) (PAdd let89!p let86!p))
(define-fun let204!p () (Poly Int) (PAdd let90!p let48!p))
(define-fun let206!p () (Poly Int) (PMul let205!p let204!p))
(define-fun let123!p () (Poly Int) (PConst mul_n24))
(define-fun let201!p () (Poly Int) (PAdd let123!p let89!p))
(define-fun let202!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let198!p () (Poly Int) (PConst mul_n25))
(define-fun let199!p () (Poly Int) (PMul let198!p let197!p))
(define-fun let193!p () (Poly Int) (PConst mul_n26))
(define-fun let192!p () (Poly Int) (PAdd (PAdd (PAdd let50!p let191!p) let48!p) let94!p))
(define-fun let194!p () (Poly Int) (PMul let193!p let192!p))
(define-fun let190!p () (Poly Int) (PConst mul_n27))
(define-fun let187!p () (Poly Int) (PConst mul_n28))
(define-fun let188!p () (Poly Int) (PMul let187!p let186!p))
(define-fun let128!p () (Poly Int) (PConst mul_n29))
(define-fun let179!p () (Poly Int) (PMul let43!p let96!p))
(define-fun let184!p () (Poly Int) (PMul let179!p let43!p))
(define-fun let132!p () (Poly Int) (PConst mul_n30))
(define-fun let180!p () (Poly Int) (PMul let132!p let47!p))
(define-fun let181!p () (Poly Int) (PAdd let180!p let179!p))
(define-fun let178!p () (Poly Int) (PAdd let166!p let36!p))
(define-fun let182!p () (Poly Int) (PMul let181!p let178!p))
(define-fun let175!p () (Poly Int) (PConst mul_n31))
(define-fun let173!p () (Poly Int) (PMul let128!p let47!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let36!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let174!p))
(define-fun let168!p () (Poly Int) (PConst mul_n32))
(define-fun let169!p () (Poly Int) (PMul let168!p let47!p))
(define-fun let170!p () (Poly Int) (PAdd let169!p let36!p))
(define-fun let164!p () (Poly Int) (PMul let109!p let47!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let111!p let166!p) let165!p) let164!p) let74!p) let36!p))
(define-fun let171!p () (Poly Int) (PMul let170!p let167!p))
(define-fun let151!p () (Poly Int) (PConst mul_n33))
(define-fun let160!p () (Poly Int) (PMul let152!p let96!p))
(define-fun let159!p () (Poly Int) (PMul let137!p let96!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let159!p))
(define-fun let131!p () (Poly Int) (PMul let43!p let108!p))
(define-fun let158!p () (Poly Int) (PAdd (PAdd let132!p let131!p) let36!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let158!p))
(define-fun let153!p () (Poly Int) (PConst mul_n34))
(define-fun let154!p () (Poly Int) (PMul let153!p let47!p))
(define-fun let155!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let154!p let152!p) let137!p) let132!p) let131!p) let36!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let151!p))
(define-fun let148!p () (Poly Int) (PConst mul_n35))
(define-fun let147!p () (Poly Int) (PAdd let90!p let36!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let147!p))
(define-fun let56!p () (Poly Int) (PConst mul_n36))
(define-fun let142!p () (Poly Int) (PAdd let49!p let36!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let142!p))
(define-fun let62!p () (Poly Int) (PConst mul_n37))
(define-fun let140!p () (Poly Int) (PMul let48!p let139!p))
(define-fun let102!p () (Poly Int) (PConst mul_n38))
(define-fun let95!p () (Poly Int) (PAdd (PAdd let50!p let94!p) let48!p))
(define-fun let133!p () (Poly Int) (PMul let123!p let47!p))
(define-fun let134!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let133!p let90!p) let132!p) let131!p) let36!p))
(define-fun let135!p () (Poly Int) (PMul let95!p let134!p))
(define-fun let122!p () (Poly Int) (PConst mul_n39))
(define-fun let124!p () (Poly Int) (PAdd (PAdd let123!p let89!p) let122!p))
(define-fun let129!p () (Poly Int) (PMul let124!p let128!p))
(define-fun let125!p () (Poly Int) (PConst mul_n40))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let119!p () (Poly Int) (PConst mul_n41))
(define-fun let120!p () (Poly Int) (PMul let119!p let118!p))
(define-fun let83!p () (Poly Int) (PConst mul_n42))
(define-fun let103!p () (Poly Int) (PMul let102!p let47!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let36!p))
(define-fun let105!p () (Poly Int) (PMul let83!p let104!p))
(define-fun let68!p () (Poly Int) (PConst mul_n43))
(define-fun let98!p () (Poly Int) (PMul let89!p let96!p))
(define-fun let97!p () (Poly Int) (PMul let86!p let96!p))
(define-fun let99!p () (Poly Int) (PAdd let98!p let97!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let95!p))
(define-fun let88!p () (Poly Int) (PConst mul_n44))
(define-fun let87!p () (Poly Int) (PMul let86!p let47!p))
(define-fun let91!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let90!p) let49!p) let88!p) let87!p) let43!p) let36!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let47!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let36!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let85!p))
(define-fun let80!p () (Poly Int) (PConst mul_n45))
(define-fun let81!p () (Poly Int) (PMul let80!p let43!p))
(define-fun let77!p () (Poly Int) (PConst mul_n46))
(define-fun let76!p () (Poly Int) (PAdd let75!p let36!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let76!p))
(define-fun let69!p () (Poly Int) (PConst mul_n47))
(define-fun let70!p () (Poly Int) (PMul let69!p let47!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let36!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let65!p () (Poly Int) (PConst mul_n48))
(define-fun let63!p () (Poly Int) (PMul let62!p let47!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let36!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let59!p () (Poly Int) (PConst mul_n49))
(define-fun let57!p () (Poly Int) (PMul let56!p let47!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let36!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let53!p () (Poly Int) (PConst mul_n50))
(define-fun let52!p () (Poly Int) (PAdd (PAdd (PAdd let51!p let49!p) let43!p) let36!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let52!p))
(define-fun let44!p () (Poly Int) (PConst mul_n51))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let35!p () (Poly Int) (PConst return_n2))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n11 0)) ; native 2
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n51 0)) ; native 4
(assert (< mul_n51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n15 0)) ; native 6
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n16 0)) ; native 8
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n50 0)) ; native 10
(assert (< mul_n50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n36 0)) ; native 12
(assert (< mul_n36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n49 0)) ; native 14
(assert (< mul_n49 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n37 0)) ; native 16
(assert (< mul_n37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n48 0)) ; native 18
(assert (< mul_n48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n43 0)) ; native 20
(assert (< mul_n43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n47 0)) ; native 22
(assert (< mul_n47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_n3 0)) ; native 24
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n46 0)) ; native 26
(assert (< mul_n46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n45 0)) ; native 28
(assert (< mul_n45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n42 0)) ; native 30
(assert (< mul_n42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n22 0)) ; native 32
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n44 0)) ; native 34
(assert (< mul_n44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n21 0)) ; native 36
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n38 0)) ; native 38
(assert (< mul_n38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n9 0)) ; native 40
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n8 0)) ; native 42
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_n4 0)) ; native 44
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n7 0)) ; native 46
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n10 0)) ; native 48
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n41 0)) ; native 50
(assert (< mul_n41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n39 0)) ; native 52
(assert (< mul_n39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n24 0)) ; native 54
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n40 0)) ; native 56
(assert (< mul_n40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n29 0)) ; native 58
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n30 0)) ; native 60
(assert (< mul_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= c_n1 0)) ; native 62
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= mul_n17 0)) ; native 64
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n35 0)) ; native 66
(assert (< mul_n35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n33 0)) ; native 68
(assert (< mul_n33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= mul_n12 0)) ; native 70
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n34 0)) ; native 72
(assert (< mul_n34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= mul_n32 0)) ; native 74
(assert (< mul_n32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n31 0)) ; native 76
(assert (< mul_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= d_n0 0)) ; native 78
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n28 0)) ; native 80
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= mul_n27 0)) ; native 82
(assert (< mul_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= mul_n23 0)) ; native 84
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= mul_n26 0)) ; native 86
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n25 0)) ; native 88
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= mul_n20 0)) ; native 90
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= mul_n19 0)) ; native 92
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= mul_n18 0)) ; native 94
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= mul_n14 0)) ; native 96
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= mul_n13 0)) ; native 98
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= mul_n6 0)) ; native 100
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= mul_n5 0)) ; native 102
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert let282) ; native 104
(assert let280) ; native 105
(assert let278) ; native 106
(assert let276) ; native 107
(assert let273) ; native 108
(assert let271) ; native 109
(assert let268) ; native 110
(assert let265) ; native 111
(assert let263) ; native 112
(assert let260) ; native 113
(assert let252) ; native 114
(assert let248) ; native 115
(assert let245) ; native 116
(assert let242) ; native 117
(assert let239) ; native 118
(assert let234) ; native 119
(assert let230) ; native 120
(assert let226) ; native 121
(assert let224) ; native 122
(assert let220) ; native 123
(assert let216) ; native 124
(assert let213) ; native 125
(assert let210) ; native 126
(assert let207) ; native 127
(assert let203) ; native 128
(assert let200) ; native 129
(assert let195) ; native 130
(assert let189) ; native 131
(assert let185) ; native 132
(assert let183) ; native 133
(assert let177) ; native 134
(assert let172) ; native 135
(assert let163) ; native 136
(assert let157) ; native 137
(assert let150) ; native 138
(assert let146) ; native 139
(assert let141) ; native 140
(assert let136) ; native 141
(assert let130) ; native 142
(assert let127) ; native 143
(assert let121) ; native 144
(assert let106) ; native 145
(assert let101) ; native 146
(assert let93) ; native 147
(assert let82) ; native 148
(assert let79) ; native 149
(assert let73) ; native 150
(assert let67) ; native 151
(assert let61) ; native 152
(assert let55) ; native 153
(assert let46) ; native 154
(assert (not let42)) ; native 155
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let2 1 0))) ; def sel_2
(assert (= sel_3 (ite let3 1 0))) ; def sel_3
(assert (= sel_4 (ite let1 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let113!p let281!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let186!p let279!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let137!p let277!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let74!p let275!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let272!p let269!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let270!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let267!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let264!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let262!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let259!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let251!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let247!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let244!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let241!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let238!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let233!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let229!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let225!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let223!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let219!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let215!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let212!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let209!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let206!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let202!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let199!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let194!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let188!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let184!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let182!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let176!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let171!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let162!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let156!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let149!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let145!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let140!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let135!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let129!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let126!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let120!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let105!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let100!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let92!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let81!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let78!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let72!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let66!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let60!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let54!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let45!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
