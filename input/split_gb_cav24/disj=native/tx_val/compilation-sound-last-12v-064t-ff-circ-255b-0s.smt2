; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-12v-064t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 87/87/87/87 disj 0/0/0/0 neg 1/0/1/0 other 176/0/176/0; selectors 12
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
(declare-fun i () Bool)
(declare-fun e () Bool)
(declare-fun c () Bool)
(declare-fun a () Bool)
(declare-fun d () Bool)
(declare-fun g () Bool)
(declare-fun b () Bool)
(declare-fun l () Bool)
(declare-fun h () Bool)
(declare-fun k () Bool)
(declare-fun j () Bool)
(declare-fun f () Bool)
(declare-fun return_n10 () Int)
(declare-fun is_zero_n67 () Int)
(declare-fun d_n6 () Int)
(declare-fun mul_n41 () Int)
(declare-fun mul_n79 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n56 () Int)
(declare-fun mul_n74 () Int)
(declare-fun mul_n77 () Int)
(declare-fun i_n7 () Int)
(declare-fun mul_n42 () Int)
(declare-fun mul_n54 () Int)
(declare-fun mul_n80 () Int)
(declare-fun mul_n83 () Int)
(declare-fun is_zero_n86 () Int)
(declare-fun mul_n60 () Int)
(declare-fun mul_n72 () Int)
(declare-fun f_n2 () Int)
(declare-fun mul_n75 () Int)
(declare-fun is_zero_n40 () Int)
(declare-fun mul_n78 () Int)
(declare-fun mul_n81 () Int)
(declare-fun mul_n84 () Int)
(declare-fun mul_n55 () Int)
(declare-fun is_zero_inv_n87 () Int)
(declare-fun is_zero_n62 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n76 () Int)
(declare-fun mul_n53 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n85 () Int)
(declare-fun mul_n38 () Int)
(declare-fun mul_n57 () Int)
(declare-fun mul_n82 () Int)
(declare-fun mul_n51 () Int)
(declare-fun is_zero_n24 () Int)
(declare-fun mul_n52 () Int)
(declare-fun is_zero_n50 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n44 () Int)
(declare-fun mul_n21 () Int)
(declare-fun l_n12 () Int)
(declare-fun mul_n73 () Int)
(declare-fun mul_n70 () Int)
(declare-fun mul_n68 () Int)
(declare-fun mul_n71 () Int)
(declare-fun is_zero_n64 () Int)
(declare-fun mul_n69 () Int)
(declare-fun mul_n26 () Int)
(declare-fun mul_n19 () Int)
(declare-fun is_zero_n28 () Int)
(declare-fun mul_n36 () Int)
(declare-fun is_zero_n34 () Int)
(declare-fun mul_n65 () Int)
(declare-fun is_zero_inv_n66 () Int)
(declare-fun mul_n46 () Int)
(declare-fun is_zero_n30 () Int)
(declare-fun e_n4 () Int)
(declare-fun mul_n45 () Int)
(declare-fun k_n3 () Int)
(declare-fun is_zero_inv_n63 () Int)
(declare-fun is_zero_n48 () Int)
(declare-fun is_zero_inv_n61 () Int)
(declare-fun is_zero_n59 () Int)
(declare-fun is_zero_inv_n58 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n37 () Int)
(declare-fun mul_n35 () Int)
(declare-fun b_n11 () Int)
(declare-fun a_n1 () Int)
(declare-fun c_n8 () Int)
(declare-fun is_zero_inv_n49 () Int)
(declare-fun mul_n22 () Int)
(declare-fun j_n5 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n13 () Int)
(declare-fun is_zero_inv_n47 () Int)
(declare-fun is_zero_n32 () Int)
(declare-fun mul_n43 () Int)
(declare-fun is_zero_inv_n39 () Int)
(declare-fun h_n9 () Int)
(declare-fun is_zero_inv_n33 () Int)
(declare-fun is_zero_inv_n31 () Int)
(declare-fun is_zero_inv_n29 () Int)
(declare-fun is_zero_inv_n27 () Int)
(declare-fun mul_n25 () Int)
(declare-fun is_zero_inv_n23 () Int)
(declare-fun mul_n18 () Int)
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
(define-fun let0 () Bool i)
(define-fun let1 () Bool e)
(define-fun let2 () Bool c)
(define-fun let3 () Bool a)
(define-fun let4 () Bool (and let3 let2))
(define-fun let5 () Bool (=> let4 let1))
(define-fun let6 () Bool (= let5 let0))
(define-fun let7 () Bool (=> let6 let0))
(define-fun let8 () Bool d)
(define-fun let9 () Bool g)
(define-fun let10 () Bool (= let8 let9))
(define-fun let11 () Bool b)
(define-fun let12 () Bool l)
(define-fun let13 () Bool (and let12 let11 let10))
(define-fun let14 () Bool h)
(define-fun let15 () Bool k)
(define-fun let16 () Bool (and let15 let8))
(define-fun let17 () Bool j)
(define-fun let18 () Bool (=> let12 let17))
(define-fun let19 () Bool (=> let17 let14))
(define-fun let20 () Bool (or let19 let19 let18 let16))
(define-fun let21 () Bool (or let20 let14 let13))
(define-fun let22 () Bool f)
(define-fun let23 () Bool (or let1 let2 let11 let22 let3))
(define-fun let24 () Bool (or let15 let9 let23 let22))
(define-fun let25 () Bool (or let24 let21 let21 let1 let8))
(define-fun let26 () Bool (and let14 let25 let7 let0))
(define-fun let27 () Bool (ite let3 let24 let16))
(define-fun let28 () Bool (= let23 let13))
(define-fun let29 () Bool (= let28 let27))
(define-fun let30 () Bool (=> let6 let18))
(define-fun let31 () Bool (not let30))
(define-fun let32 () Bool (and let31 let29 let13 let25))
(define-fun let33 () Bool (= let32 let22))
(define-fun let34 () Bool (= let5 let33))
(define-fun let35 () Bool (not let9))
(define-fun let36 () Bool (and let35 let29 let34))
(define-fun let37 () Bool (ite let27 let25 let24))
(define-fun let38 () Bool (=> let37 let37))
(define-fun let39 () Bool (or let4 let30 let28 let19 let0 let5 let10 let17 let7 let23 let7 let4 let31))
(define-fun let40 () Bool (and let2 let16 let3 let39))
(define-fun let41 () Bool (=> let40 let21))
(define-fun let42 () Bool (= let20 let41))
(define-fun let43 () Bool (=> let11 let26))
(define-fun let44 () Bool (=> let18 let39))
(define-fun let45 () Bool (or let32 let32))
(define-fun let46 () Bool (ite let6 let40 let45))
(define-fun let47 () Bool (=> let29 let44))
(define-fun let48 () Bool (or let47 let46 let44 let26 let43 let42))
(define-fun let49 () Bool (or let48 let48))
(define-fun let50 () Bool (not let12))
(define-fun let51 () Bool (not let28))
(define-fun let52 () Bool (or let39 let45 let12 let43))
(define-fun let53 () Bool (and let22 let52 let23 let51 let50 let45 let49 let37 let1 let15 let31))
(define-fun let54 () Bool (ite let53 let38 let36))
(define-fun let55 () Bool (and let51 let54 let20 let26))
(define-fun let56 () Bool (=> let47 let33))
(define-fun let57 () Bool (not let41))
(define-fun let58 () Bool (or let21 let34 let53))
(define-fun let59 () Bool (=> let58 let57))
(define-fun let60 () Bool (=> let59 let56))
(define-fun let61 () Bool (=> let33 let42))
(define-fun let62 () Bool (ite let58 let61 let60))
(define-fun let63 () Bool (=> let57 let50))
(define-fun let64 () Bool (not let42))
(define-fun let65 () Bool (or let18 let64))
(define-fun let66 () Bool (ite let20 let65 let35))
(define-fun let67 () Bool (ite let46 let57 let6))
(define-fun let68 () Bool (ite let67 let36 let34))
(define-fun let69 () Bool (= let35 let67))
(define-fun let70 () Bool (not let46))
(define-fun let71 () Bool (= let8 let44))
(define-fun let72 () Bool (and let40 let64 let65))
(define-fun let73 () Bool (ite let47 let30 let49))
(define-fun let74 () Bool (or let43 let10 let52 let65))
(define-fun let75 () Bool (and let74 let73 let72 let71 let70 let69 let68 let66 let63 let62 let55))
(define-fun let76 () Int return_n10)
(define-fun let77 () Int 1)
(define-fun let78 () Bool (= (mod (- let77 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Bool (= let78 let75))
(define-fun let80 () Int 0)
(define-fun let81 () Bool (= (mod (- let80 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Bool (or let78 let81))
(define-fun let83 () Bool (and let82 let79))
(define-fun let84 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let85 () Int (* let76 let84))
(define-fun let86 () Int (+ let85 let77))
(define-fun let87 () Int 7)
(define-fun let88 () Int is_zero_n67)
(define-fun let89 () Int (* let88 let84))
(define-fun let90 () Int d_n6)
(define-fun let91 () Int mul_n41)
(define-fun let92 () Int mul_n79)
(define-fun let93 () Int (* let92 let84))
(define-fun let94 () Int mul_n15)
(define-fun let95 () Int mul_n56)
(define-fun let96 () Int mul_n74)
(define-fun let97 () Int (* let96 let84))
(define-fun let98 () Int mul_n77)
(define-fun let99 () Int (* let98 let84))
(define-fun let100 () Int i_n7)
(define-fun let101 () Int (* let100 let84))
(define-fun let102 () Int mul_n42)
(define-fun let103 () Int (* let102 let84))
(define-fun let104 () Int mul_n54)
(define-fun let105 () Int (* let104 let84))
(define-fun let106 () Int mul_n80)
(define-fun let107 () Int (* let106 let84))
(define-fun let108 () Int mul_n83)
(define-fun let109 () Int (* let108 let84))
(define-fun let110 () Int is_zero_n86)
(define-fun let111 () Int mul_n60)
(define-fun let112 () Int mul_n72)
(define-fun let113 () Int f_n2)
(define-fun let114 () Int (* let113 let84))
(define-fun let115 () Int mul_n75)
(define-fun let116 () Int is_zero_n40)
(define-fun let117 () Int (* let116 let84))
(define-fun let118 () Int mul_n78)
(define-fun let119 () Int mul_n81)
(define-fun let120 () Int (* let119 let84))
(define-fun let121 () Int mul_n84)
(define-fun let122 () Int (* let121 let84))
(define-fun let123 () Int mul_n55)
(define-fun let124 () Int (* let123 let84))
(define-fun let125 () Int (+ let124 let122 let120 let118 let117 let115 let114 let112 let111 let110 let109 let107 let105 let103 let101 let99 let97 let95 let94 let93 let91 let90 let89 let87))
(define-fun let126 () Int is_zero_inv_n87)
(define-fun let127 () Int (* let126 let125))
(define-fun let128 () Bool (= (mod (- let127 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int 4)
(define-fun let130 () Int is_zero_n62)
(define-fun let131 () Int (* let130 let84))
(define-fun let132 () Int (* let90 let84))
(define-fun let133 () Int mul_n17)
(define-fun let134 () Int mul_n76)
(define-fun let135 () Int (* let134 let84))
(define-fun let136 () Int mul_n53)
(define-fun let137 () Int (* let136 let84))
(define-fun let138 () Int g_n0)
(define-fun let139 () Int (* let138 let84))
(define-fun let140 () Int (+ let139 let137 let135 let133 let132 let131 let129))
(define-fun let141 () Int (* let110 let140))
(define-fun let142 () Bool (= (mod (- let141 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let110 let84))
(define-fun let144 () Int (+ let143 let77))
(define-fun let145 () Int is_zero_inv_n85)
(define-fun let146 () Int (* let145 let140))
(define-fun let147 () Bool (= (mod (- let146 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int mul_n38)
(define-fun let149 () Int (* let148 let84))
(define-fun let150 () Int (+ let111 let149))
(define-fun let151 () Int mul_n57)
(define-fun let152 () Int (* let151 let84))
(define-fun let153 () Int (+ let152 let77))
(define-fun let154 () Int (* let153 let150))
(define-fun let155 () Bool (= (mod (- let154 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (+ let135 let77))
(define-fun let157 () Int mul_n82)
(define-fun let158 () Int (* let157 let156))
(define-fun let159 () Bool (= (mod (- let158 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int 2)
(define-fun let161 () Int mul_n51)
(define-fun let162 () Int (* let161 let84))
(define-fun let163 () Int is_zero_n24)
(define-fun let164 () Int (* let163 let84))
(define-fun let165 () Int mul_n52)
(define-fun let166 () Int (* let165 let84))
(define-fun let167 () Int (+ let166 let164 let162 let160))
(define-fun let168 () Int is_zero_n50)
(define-fun let169 () Int (* let168 let167))
(define-fun let170 () Bool (= (mod (- let169 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (+ let105 let77))
(define-fun let172 () Int (* let90 let160))
(define-fun let173 () Int (* let172 let171))
(define-fun let174 () Bool (= (mod (- let173 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int mul_n14)
(define-fun let176 () Int (+ let101 let94 let175 let118))
(define-fun let177 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let178 () Int (* let138 let177))
(define-fun let179 () Int (+ let178 let160))
(define-fun let180 () Int (* let179 let176))
(define-fun let181 () Bool (= (mod (- let180 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let175 let84))
(define-fun let183 () Int mul_n44)
(define-fun let184 () Int (+ let117 let103 let114 let183 let91 let182 let77))
(define-fun let185 () Int (* let176 let184))
(define-fun let186 () Bool (= (mod (- let185 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let94 let84))
(define-fun let188 () Int (+ let100 let187 let182 let161))
(define-fun let189 () Int (+ let95 let124 let77))
(define-fun let190 () Int (* let189 let188))
(define-fun let191 () Bool (= (mod (- let190 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (+ let135 let138))
(define-fun let193 () Int (+ let164 let77))
(define-fun let194 () Int (* let193 let192))
(define-fun let195 () Bool (= (mod (- let194 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (+ let165 let163 let161 let84))
(define-fun let197 () Int mul_n21)
(define-fun let198 () Int (* let197 let196))
(define-fun let199 () Bool (= (mod (- let198 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int l_n12)
(define-fun let201 () Int (* let161 let200))
(define-fun let202 () Bool (= (mod (- let201 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int mul_n73)
(define-fun let204 () Int (* let203 let84))
(define-fun let205 () Int (+ let112 let204))
(define-fun let206 () Int mul_n70)
(define-fun let207 () Int (* let206 let84))
(define-fun let208 () Int (+ let207 let77))
(define-fun let209 () Int (* let208 let205))
(define-fun let210 () Bool (= (mod (- let209 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (+ let117 let91 let114 let77))
(define-fun let212 () Int (* let211 let167))
(define-fun let213 () Bool (= (mod (- let212 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int mul_n68)
(define-fun let215 () Int mul_n71)
(define-fun let216 () Int (* let215 let84))
(define-fun let217 () Int (+ let216 let77))
(define-fun let218 () Int (* let217 let214))
(define-fun let219 () Bool (= (mod (- let218 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (+ let162 let77))
(define-fun let221 () Int (* let208 let220))
(define-fun let222 () Bool (= (mod (- let221 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int is_zero_n64)
(define-fun let224 () Int (* let223 let84))
(define-fun let225 () Int (+ let224 let77))
(define-fun let226 () Int mul_n69)
(define-fun let227 () Int (* let226 let225))
(define-fun let228 () Bool (= (mod (- let227 let206) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (+ let117 let103 let114 let91 let182 let160))
(define-fun let230 () Int mul_n26)
(define-fun let231 () Int (* let230 let229))
(define-fun let232 () Bool (= (mod (- let231 let226) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let91 let84))
(define-fun let234 () Int (+ let116 let233 let113))
(define-fun let235 () Int (* let153 let234))
(define-fun let236 () Bool (= (mod (- let235 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int mul_n19)
(define-fun let238 () Int (* let237 let84))
(define-fun let239 () Int (* let183 let84))
(define-fun let240 () Int is_zero_n28)
(define-fun let241 () Int mul_n36)
(define-fun let242 () Int is_zero_n34)
(define-fun let243 () Int (* let242 let84))
(define-fun let244 () Int mul_n65)
(define-fun let245 () Int (* let244 let84))
(define-fun let246 () Int (+ let245 let163 let243 let241 let240 let239 let238 let160))
(define-fun let247 () Int (* let88 let246))
(define-fun let248 () Bool (= (mod (- let247 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (+ let89 let77))
(define-fun let250 () Int is_zero_inv_n66)
(define-fun let251 () Int (* let250 let246))
(define-fun let252 () Bool (= (mod (- let251 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int mul_n46)
(define-fun let254 () Int (* let253 let84))
(define-fun let255 () Int (+ let239 let254 let77))
(define-fun let256 () Int (* let223 let255))
(define-fun let257 () Bool (= (mod (- let256 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let240 let160))
(define-fun let259 () Int is_zero_n30)
(define-fun let260 () Int e_n4)
(define-fun let261 () Int (* let260 let84))
(define-fun let262 () Int mul_n45)
(define-fun let263 () Int (* let262 let84))
(define-fun let264 () Int k_n3)
(define-fun let265 () Int (* let264 let84))
(define-fun let266 () Int (+ let265 let263 let149 let123 let241 let261 let130 let259 let114 let200 let258 let111 let238 let129))
(define-fun let267 () Int (* let223 let266))
(define-fun let268 () Bool (= (mod (- let267 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let269 () Int is_zero_inv_n63)
(define-fun let270 () Int (* let269 let266))
(define-fun let271 () Bool (= (mod (- let270 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int 3)
(define-fun let273 () Int is_zero_n48)
(define-fun let274 () Int (* let273 let84))
(define-fun let275 () Int (+ let274 let137 let124 let200 let272))
(define-fun let276 () Int (* let130 let275))
(define-fun let277 () Bool (= (mod (- let276 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (+ let131 let77))
(define-fun let279 () Int is_zero_inv_n61)
(define-fun let280 () Int (* let279 let275))
(define-fun let281 () Bool (= (mod (- let280 let278) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int is_zero_n59)
(define-fun let283 () Int (* let282 let282))
(define-fun let284 () Bool (= (mod (- let283 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (+ let124 let165 let95 let137 let242 let163 let152 let105 let161 let272))
(define-fun let286 () Int (* let282 let285))
(define-fun let287 () Bool (= (mod (- let286 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let288 () Int (* let282 let84))
(define-fun let289 () Int (+ let288 let77))
(define-fun let290 () Int is_zero_inv_n58)
(define-fun let291 () Int (* let290 let285))
(define-fun let292 () Bool (= (mod (- let291 let289) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int mul_n20)
(define-fun let294 () Int (* let293 let84))
(define-fun let295 () Int (* let240 let84))
(define-fun let296 () Int (* let241 let84))
(define-fun let297 () Int mul_n37)
(define-fun let298 () Int mul_n35)
(define-fun let299 () Int (* let298 let84))
(define-fun let300 () Int (+ let299 let297 let296 let295 let294 let237 let77))
(define-fun let301 () Int (* let300 let104))
(define-fun let302 () Bool (= (mod (- let301 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (+ let168 let123 let84))
(define-fun let304 () Int (+ let101 let175 let94))
(define-fun let305 () Int (* let304 let303))
(define-fun let306 () Bool (= (mod (- let305 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (+ let117 let77))
(define-fun let308 () Int (* let307 let307))
(define-fun let309 () Bool (= (mod (- let308 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let197 let84))
(define-fun let311 () Int (+ let310 let77))
(define-fun let312 () Int (* let311 let273))
(define-fun let313 () Bool (= (mod (- let312 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (+ let243 let77))
(define-fun let315 () Int b_n11)
(define-fun let316 () Int (* let315 let314))
(define-fun let317 () Bool (= (mod (- let316 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let163 let177))
(define-fun let319 () Int (+ let318 let160))
(define-fun let320 () Int (* let319 let220))
(define-fun let321 () Bool (= (mod (- let320 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let168 let230))
(define-fun let323 () Bool (= (mod (- let322 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int a_n1)
(define-fun let325 () Int (* let324 let84))
(define-fun let326 () Int c_n8)
(define-fun let327 () Int (* let326 let84))
(define-fun let328 () Int (+ let327 let273 let294 let325 let272))
(define-fun let329 () Int (* let168 let328))
(define-fun let330 () Bool (= (mod (- let329 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Int (* let168 let84))
(define-fun let332 () Int (+ let331 let77))
(define-fun let333 () Int is_zero_inv_n49)
(define-fun let334 () Int (* let333 let328))
(define-fun let335 () Bool (= (mod (- let334 let332) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int mul_n22)
(define-fun let337 () Int (* let336 let84))
(define-fun let338 () Int j_n5)
(define-fun let339 () Int mul_n16)
(define-fun let340 () Int (* let339 let177))
(define-fun let341 () Int mul_n13)
(define-fun let342 () Int (* let341 let160))
(define-fun let343 () Int (+ let238 let342 let139 let100 let241 let133 let182 let132 let340 let338 let337 let87))
(define-fun let344 () Int (* let273 let343))
(define-fun let345 () Bool (= (mod (- let344 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let346 () Int (+ let274 let77))
(define-fun let347 () Int is_zero_inv_n47)
(define-fun let348 () Int (* let347 let343))
(define-fun let349 () Bool (= (mod (- let348 let346) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let350 () Int (+ let263 let259))
(define-fun let351 () Int (* let259 let84))
(define-fun let352 () Int (+ let262 let351 let77))
(define-fun let353 () Int (* let352 let350))
(define-fun let354 () Bool (= (mod (- let353 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let355 () Int is_zero_n32)
(define-fun let356 () Int (* let355 let84))
(define-fun let357 () Int (+ let356 let259))
(define-fun let358 () Int (+ let293 let298))
(define-fun let359 () Int (* let358 let357))
(define-fun let360 () Bool (= (mod (- let359 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let361 () Int (+ let116 let102 let113 let233 let175 let84))
(define-fun let362 () Int mul_n43)
(define-fun let363 () Int (* let362 let361))
(define-fun let364 () Bool (= (mod (- let363 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let365 () Int (+ let139 let77))
(define-fun let366 () Int (* let365 let300))
(define-fun let367 () Bool (= (mod (- let366 let362) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let368 () Int (* let175 let177))
(define-fun let369 () Int (+ let368 let160))
(define-fun let370 () Int (* let369 let211))
(define-fun let371 () Bool (= (mod (- let370 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let372 () Int (* let116 let160))
(define-fun let373 () Int (* let372 let113))
(define-fun let374 () Bool (= (mod (- let373 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let375 () Int (* let297 let84))
(define-fun let376 () Int (* let237 let177))
(define-fun let377 () Int (+ let376 let355 let293 let241 let375 let240 let149 let298 let160))
(define-fun let378 () Int (* let116 let377))
(define-fun let379 () Bool (= (mod (- let378 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let380 () Int is_zero_inv_n39)
(define-fun let381 () Int (* let380 let377))
(define-fun let382 () Bool (= (mod (- let381 let307) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let383 () Int (* let304 let197))
(define-fun let384 () Bool (= (mod (- let383 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let385 () Int (* let241 let160))
(define-fun let386 () Int (+ let385 let258 let376))
(define-fun let387 () Int (* let386 let358))
(define-fun let388 () Bool (= (mod (- let387 let297) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let389 () Int (* let240 let177))
(define-fun let390 () Int (+ let389 let160))
(define-fun let391 () Int (* let390 let237))
(define-fun let392 () Bool (= (mod (- let391 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let393 () Int (+ let294 let351 let77))
(define-fun let394 () Int (* let324 let393))
(define-fun let395 () Bool (= (mod (- let394 let298) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let396 () Int h_n9)
(define-fun let397 () Int (* let396 let84))
(define-fun let398 () Int (+ let355 let339 let101 let397 let160))
(define-fun let399 () Int (* let242 let398))
(define-fun let400 () Bool (= (mod (- let399 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let401 () Int is_zero_inv_n33)
(define-fun let402 () Int (* let401 let398))
(define-fun let403 () Bool (= (mod (- let402 let314) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let404 () Int (* let230 let177))
(define-fun let405 () Int (+ let404 let260 let351 let90 let272))
(define-fun let406 () Int (* let355 let405))
(define-fun let407 () Bool (= (mod (- let406 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let408 () Int (+ let356 let77))
(define-fun let409 () Int is_zero_inv_n31)
(define-fun let410 () Int (* let409 let405))
(define-fun let411 () Bool (= (mod (- let410 let408) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let412 () Int (+ let138 let113 let295 let264 let77))
(define-fun let413 () Int (* let259 let412))
(define-fun let414 () Bool (= (mod (- let413 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let415 () Int (+ let351 let77))
(define-fun let416 () Int is_zero_inv_n29)
(define-fun let417 () Int (* let416 let412))
(define-fun let418 () Bool (= (mod (- let417 let415) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let419 () Int (+ let326 let113 let260 let324 let315))
(define-fun let420 () Int (* let240 let419))
(define-fun let421 () Bool (= (mod (- let420 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let422 () Int (+ let295 let77))
(define-fun let423 () Int is_zero_inv_n27)
(define-fun let424 () Int (* let423 let419))
(define-fun let425 () Bool (= (mod (- let424 let422) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let426 () Int (+ let238 let77))
(define-fun let427 () Int mul_n25)
(define-fun let428 () Int (* let427 let426))
(define-fun let429 () Bool (= (mod (- let428 let230) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let430 () Int (+ let397 let77))
(define-fun let431 () Int (* let163 let430))
(define-fun let432 () Bool (= (mod (- let431 let427) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let433 () Int (* let336 let177))
(define-fun let434 () Int (+ let293 let310 let433 let272))
(define-fun let435 () Int (* let163 let434))
(define-fun let436 () Bool (= (mod (- let435 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let437 () Int is_zero_inv_n23)
(define-fun let438 () Int (* let437 let434))
(define-fun let439 () Bool (= (mod (- let438 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let440 () Int (* let338 let430))
(define-fun let441 () Bool (= (mod (- let440 let336) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let442 () Int (* let338 let84))
(define-fun let443 () Int (+ let442 let77))
(define-fun let444 () Int (* let200 let443))
(define-fun let445 () Bool (= (mod (- let444 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let446 () Int (* let264 let90))
(define-fun let447 () Bool (= (mod (- let446 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let448 () Int (+ let139 let133 let132 let77))
(define-fun let449 () Int mul_n18)
(define-fun let450 () Int (* let449 let448))
(define-fun let451 () Bool (= (mod (- let450 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let452 () Int (* let200 let315))
(define-fun let453 () Bool (= (mod (- let452 let449) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let454 () Int (* let172 let138))
(define-fun let455 () Bool (= (mod (- let454 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let456 () Int (+ let101 let77))
(define-fun let457 () Int (* let304 let456))
(define-fun let458 () Bool (= (mod (- let457 let339) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let459 () Int (* let369 let100))
(define-fun let460 () Bool (= (mod (- let459 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let461 () Int (+ let261 let77))
(define-fun let462 () Int (* let341 let461))
(define-fun let463 () Bool (= (mod (- let462 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let464 () Int (* let324 let326))
(define-fun let465 () Bool (= (mod (- let464 let341) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let466 () Bool (and let465 let463 let460 let458 let455 let453 let451 let447 let445 let441 let439 let436 let432 let429 let425 let421 let418 let414 let411 let407 let403 let400 let395 let392 let388 let384 let382 let379 let374 let371 let367 let364 let360 let354 let349 let345 let335 let330 let323 let321 let317 let313 let309 let306 let302 let292 let287 let284 let281 let277 let271 let268 let257 let252 let248 let236 let232 let228 let222 let219 let213 let210 let202 let199 let195 let191 let186 let181 let174 let170 let159 let155 let147 let142 let128))
(define-fun let467 () Int (ite let22 let77 let80))
(define-fun let468 () Bool (= (mod (- let113 let467) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let469 () Int (ite let1 let77 let80))
(define-fun let470 () Bool (= (mod (- let260 let469) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let471 () Int (ite let17 let77 let80))
(define-fun let472 () Bool (= (mod (- let338 let471) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let473 () Int (ite let11 let77 let80))
(define-fun let474 () Bool (= (mod (- let315 let473) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let475 () Int (ite let12 let77 let80))
(define-fun let476 () Bool (= (mod (- let200 let475) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let477 () Int (ite let2 let77 let80))
(define-fun let478 () Bool (= (mod (- let326 let477) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let479 () Int (ite let14 let77 let80))
(define-fun let480 () Bool (= (mod (- let396 let479) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let481 () Int (ite let0 let77 let80))
(define-fun let482 () Bool (= (mod (- let100 let481) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let483 () Int (ite let15 let77 let80))
(define-fun let484 () Bool (= (mod (- let264 let483) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let485 () Int (ite let8 let77 let80))
(define-fun let486 () Bool (= (mod (- let90 let485) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let487 () Int (ite let9 let77 let80))
(define-fun let488 () Bool (= (mod (- let138 let487) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let489 () Int (ite let3 let77 let80))
(define-fun let490 () Bool (= (mod (- let324 let489) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let491 () Bool (and let490 let488 let486 let484 let482 let480 let478 let476 let474 let472 let470 let468))
(define-fun let492 () Bool (and let491 let466))
(define-fun let493 () Bool (=> let492 let83))
(define-fun let494 () Bool (not let493))
(define-fun let324!p () (Poly Int) (PConst a_n1))
(define-fun let77!p () (Poly Int) (PConst 1))
(define-fun let80!p () (Poly Int) (PConst 0))
(define-fun let489!p () (Poly Int) (PAdd (PMul (PConst sel_1) let77!p) (PMul (PSub (PConst 1) (PConst sel_1)) let80!p)))
(define-fun let138!p () (Poly Int) (PConst g_n0))
(define-fun let487!p () (Poly Int) (PAdd (PMul (PConst sel_2) let77!p) (PMul (PSub (PConst 1) (PConst sel_2)) let80!p)))
(define-fun let90!p () (Poly Int) (PConst d_n6))
(define-fun let485!p () (Poly Int) (PAdd (PMul (PConst sel_3) let77!p) (PMul (PSub (PConst 1) (PConst sel_3)) let80!p)))
(define-fun let264!p () (Poly Int) (PConst k_n3))
(define-fun let483!p () (Poly Int) (PAdd (PMul (PConst sel_4) let77!p) (PMul (PSub (PConst 1) (PConst sel_4)) let80!p)))
(define-fun let100!p () (Poly Int) (PConst i_n7))
(define-fun let481!p () (Poly Int) (PAdd (PMul (PConst sel_5) let77!p) (PMul (PSub (PConst 1) (PConst sel_5)) let80!p)))
(define-fun let396!p () (Poly Int) (PConst h_n9))
(define-fun let479!p () (Poly Int) (PAdd (PMul (PConst sel_6) let77!p) (PMul (PSub (PConst 1) (PConst sel_6)) let80!p)))
(define-fun let326!p () (Poly Int) (PConst c_n8))
(define-fun let477!p () (Poly Int) (PAdd (PMul (PConst sel_7) let77!p) (PMul (PSub (PConst 1) (PConst sel_7)) let80!p)))
(define-fun let200!p () (Poly Int) (PConst l_n12))
(define-fun let475!p () (Poly Int) (PAdd (PMul (PConst sel_8) let77!p) (PMul (PSub (PConst 1) (PConst sel_8)) let80!p)))
(define-fun let315!p () (Poly Int) (PConst b_n11))
(define-fun let473!p () (Poly Int) (PAdd (PMul (PConst sel_9) let77!p) (PMul (PSub (PConst 1) (PConst sel_9)) let80!p)))
(define-fun let338!p () (Poly Int) (PConst j_n5))
(define-fun let471!p () (Poly Int) (PAdd (PMul (PConst sel_10) let77!p) (PMul (PSub (PConst 1) (PConst sel_10)) let80!p)))
(define-fun let260!p () (Poly Int) (PConst e_n4))
(define-fun let469!p () (Poly Int) (PAdd (PMul (PConst sel_11) let77!p) (PMul (PSub (PConst 1) (PConst sel_11)) let80!p)))
(define-fun let113!p () (Poly Int) (PConst f_n2))
(define-fun let467!p () (Poly Int) (PAdd (PMul (PConst sel_12) let77!p) (PMul (PSub (PConst 1) (PConst sel_12)) let80!p)))
(define-fun let464!p () (Poly Int) (PMul let324!p let326!p))
(define-fun let341!p () (Poly Int) (PConst mul_n13))
(define-fun let84!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let261!p () (Poly Int) (PMul let260!p let84!p))
(define-fun let461!p () (Poly Int) (PAdd let261!p let77!p))
(define-fun let462!p () (Poly Int) (PMul let341!p let461!p))
(define-fun let175!p () (Poly Int) (PConst mul_n14))
(define-fun let177!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let368!p () (Poly Int) (PMul let175!p let177!p))
(define-fun let160!p () (Poly Int) (PConst 2))
(define-fun let369!p () (Poly Int) (PAdd let368!p let160!p))
(define-fun let459!p () (Poly Int) (PMul let369!p let100!p))
(define-fun let94!p () (Poly Int) (PConst mul_n15))
(define-fun let101!p () (Poly Int) (PMul let100!p let84!p))
(define-fun let304!p () (Poly Int) (PAdd (PAdd let101!p let175!p) let94!p))
(define-fun let456!p () (Poly Int) (PAdd let101!p let77!p))
(define-fun let457!p () (Poly Int) (PMul let304!p let456!p))
(define-fun let339!p () (Poly Int) (PConst mul_n16))
(define-fun let172!p () (Poly Int) (PMul let90!p let160!p))
(define-fun let454!p () (Poly Int) (PMul let172!p let138!p))
(define-fun let133!p () (Poly Int) (PConst mul_n17))
(define-fun let452!p () (Poly Int) (PMul let200!p let315!p))
(define-fun let449!p () (Poly Int) (PConst mul_n18))
(define-fun let139!p () (Poly Int) (PMul let138!p let84!p))
(define-fun let132!p () (Poly Int) (PMul let90!p let84!p))
(define-fun let448!p () (Poly Int) (PAdd (PAdd (PAdd let139!p let133!p) let132!p) let77!p))
(define-fun let450!p () (Poly Int) (PMul let449!p let448!p))
(define-fun let237!p () (Poly Int) (PConst mul_n19))
(define-fun let446!p () (Poly Int) (PMul let264!p let90!p))
(define-fun let293!p () (Poly Int) (PConst mul_n20))
(define-fun let442!p () (Poly Int) (PMul let338!p let84!p))
(define-fun let443!p () (Poly Int) (PAdd let442!p let77!p))
(define-fun let444!p () (Poly Int) (PMul let200!p let443!p))
(define-fun let197!p () (Poly Int) (PConst mul_n21))
(define-fun let397!p () (Poly Int) (PMul let396!p let84!p))
(define-fun let430!p () (Poly Int) (PAdd let397!p let77!p))
(define-fun let440!p () (Poly Int) (PMul let338!p let430!p))
(define-fun let336!p () (Poly Int) (PConst mul_n22))
(define-fun let437!p () (Poly Int) (PConst is_zero_inv_n23))
(define-fun let310!p () (Poly Int) (PMul let197!p let84!p))
(define-fun let433!p () (Poly Int) (PMul let336!p let177!p))
(define-fun let272!p () (Poly Int) (PConst 3))
(define-fun let434!p () (Poly Int) (PAdd (PAdd (PAdd let293!p let310!p) let433!p) let272!p))
(define-fun let438!p () (Poly Int) (PMul let437!p let434!p))
(define-fun let163!p () (Poly Int) (PConst is_zero_n24))
(define-fun let164!p () (Poly Int) (PMul let163!p let84!p))
(define-fun let193!p () (Poly Int) (PAdd let164!p let77!p))
(define-fun let435!p () (Poly Int) (PMul let163!p let434!p))
(define-fun let431!p () (Poly Int) (PMul let163!p let430!p))
(define-fun let427!p () (Poly Int) (PConst mul_n25))
(define-fun let238!p () (Poly Int) (PMul let237!p let84!p))
(define-fun let426!p () (Poly Int) (PAdd let238!p let77!p))
(define-fun let428!p () (Poly Int) (PMul let427!p let426!p))
(define-fun let230!p () (Poly Int) (PConst mul_n26))
(define-fun let423!p () (Poly Int) (PConst is_zero_inv_n27))
(define-fun let419!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let326!p let113!p) let260!p) let324!p) let315!p))
(define-fun let424!p () (Poly Int) (PMul let423!p let419!p))
(define-fun let240!p () (Poly Int) (PConst is_zero_n28))
(define-fun let295!p () (Poly Int) (PMul let240!p let84!p))
(define-fun let422!p () (Poly Int) (PAdd let295!p let77!p))
(define-fun let420!p () (Poly Int) (PMul let240!p let419!p))
(define-fun let416!p () (Poly Int) (PConst is_zero_inv_n29))
(define-fun let412!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let138!p let113!p) let295!p) let264!p) let77!p))
(define-fun let417!p () (Poly Int) (PMul let416!p let412!p))
(define-fun let259!p () (Poly Int) (PConst is_zero_n30))
(define-fun let351!p () (Poly Int) (PMul let259!p let84!p))
(define-fun let415!p () (Poly Int) (PAdd let351!p let77!p))
(define-fun let413!p () (Poly Int) (PMul let259!p let412!p))
(define-fun let409!p () (Poly Int) (PConst is_zero_inv_n31))
(define-fun let404!p () (Poly Int) (PMul let230!p let177!p))
(define-fun let405!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let404!p let260!p) let351!p) let90!p) let272!p))
(define-fun let410!p () (Poly Int) (PMul let409!p let405!p))
(define-fun let355!p () (Poly Int) (PConst is_zero_n32))
(define-fun let356!p () (Poly Int) (PMul let355!p let84!p))
(define-fun let408!p () (Poly Int) (PAdd let356!p let77!p))
(define-fun let406!p () (Poly Int) (PMul let355!p let405!p))
(define-fun let401!p () (Poly Int) (PConst is_zero_inv_n33))
(define-fun let398!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let355!p let339!p) let101!p) let397!p) let160!p))
(define-fun let402!p () (Poly Int) (PMul let401!p let398!p))
(define-fun let242!p () (Poly Int) (PConst is_zero_n34))
(define-fun let243!p () (Poly Int) (PMul let242!p let84!p))
(define-fun let314!p () (Poly Int) (PAdd let243!p let77!p))
(define-fun let399!p () (Poly Int) (PMul let242!p let398!p))
(define-fun let294!p () (Poly Int) (PMul let293!p let84!p))
(define-fun let393!p () (Poly Int) (PAdd (PAdd let294!p let351!p) let77!p))
(define-fun let394!p () (Poly Int) (PMul let324!p let393!p))
(define-fun let298!p () (Poly Int) (PConst mul_n35))
(define-fun let389!p () (Poly Int) (PMul let240!p let177!p))
(define-fun let390!p () (Poly Int) (PAdd let389!p let160!p))
(define-fun let391!p () (Poly Int) (PMul let390!p let237!p))
(define-fun let241!p () (Poly Int) (PConst mul_n36))
(define-fun let385!p () (Poly Int) (PMul let241!p let160!p))
(define-fun let258!p () (Poly Int) (PMul let240!p let160!p))
(define-fun let376!p () (Poly Int) (PMul let237!p let177!p))
(define-fun let386!p () (Poly Int) (PAdd (PAdd let385!p let258!p) let376!p))
(define-fun let358!p () (Poly Int) (PAdd let293!p let298!p))
(define-fun let387!p () (Poly Int) (PMul let386!p let358!p))
(define-fun let297!p () (Poly Int) (PConst mul_n37))
(define-fun let383!p () (Poly Int) (PMul let304!p let197!p))
(define-fun let148!p () (Poly Int) (PConst mul_n38))
(define-fun let380!p () (Poly Int) (PConst is_zero_inv_n39))
(define-fun let375!p () (Poly Int) (PMul let297!p let84!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let84!p))
(define-fun let377!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let376!p let355!p) let293!p) let241!p) let375!p) let240!p) let149!p) let298!p) let160!p))
(define-fun let381!p () (Poly Int) (PMul let380!p let377!p))
(define-fun let116!p () (Poly Int) (PConst is_zero_n40))
(define-fun let117!p () (Poly Int) (PMul let116!p let84!p))
(define-fun let307!p () (Poly Int) (PAdd let117!p let77!p))
(define-fun let378!p () (Poly Int) (PMul let116!p let377!p))
(define-fun let372!p () (Poly Int) (PMul let116!p let160!p))
(define-fun let373!p () (Poly Int) (PMul let372!p let113!p))
(define-fun let91!p () (Poly Int) (PConst mul_n41))
(define-fun let114!p () (Poly Int) (PMul let113!p let84!p))
(define-fun let211!p () (Poly Int) (PAdd (PAdd (PAdd let117!p let91!p) let114!p) let77!p))
(define-fun let370!p () (Poly Int) (PMul let369!p let211!p))
(define-fun let102!p () (Poly Int) (PConst mul_n42))
(define-fun let365!p () (Poly Int) (PAdd let139!p let77!p))
(define-fun let299!p () (Poly Int) (PMul let298!p let84!p))
(define-fun let296!p () (Poly Int) (PMul let241!p let84!p))
(define-fun let300!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let299!p let297!p) let296!p) let295!p) let294!p) let237!p) let77!p))
(define-fun let366!p () (Poly Int) (PMul let365!p let300!p))
(define-fun let362!p () (Poly Int) (PConst mul_n43))
(define-fun let233!p () (Poly Int) (PMul let91!p let84!p))
(define-fun let361!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let116!p let102!p) let113!p) let233!p) let175!p) let84!p))
(define-fun let363!p () (Poly Int) (PMul let362!p let361!p))
(define-fun let183!p () (Poly Int) (PConst mul_n44))
(define-fun let357!p () (Poly Int) (PAdd let356!p let259!p))
(define-fun let359!p () (Poly Int) (PMul let358!p let357!p))
(define-fun let262!p () (Poly Int) (PConst mul_n45))
(define-fun let352!p () (Poly Int) (PAdd (PAdd let262!p let351!p) let77!p))
(define-fun let263!p () (Poly Int) (PMul let262!p let84!p))
(define-fun let350!p () (Poly Int) (PAdd let263!p let259!p))
(define-fun let353!p () (Poly Int) (PMul let352!p let350!p))
(define-fun let253!p () (Poly Int) (PConst mul_n46))
(define-fun let347!p () (Poly Int) (PConst is_zero_inv_n47))
(define-fun let342!p () (Poly Int) (PMul let341!p let160!p))
(define-fun let182!p () (Poly Int) (PMul let175!p let84!p))
(define-fun let340!p () (Poly Int) (PMul let339!p let177!p))
(define-fun let337!p () (Poly Int) (PMul let336!p let84!p))
(define-fun let87!p () (Poly Int) (PConst 7))
(define-fun let343!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let238!p let342!p) let139!p) let100!p) let241!p) let133!p) let182!p) let132!p) let340!p) let338!p) let337!p) let87!p))
(define-fun let348!p () (Poly Int) (PMul let347!p let343!p))
(define-fun let273!p () (Poly Int) (PConst is_zero_n48))
(define-fun let274!p () (Poly Int) (PMul let273!p let84!p))
(define-fun let346!p () (Poly Int) (PAdd let274!p let77!p))
(define-fun let344!p () (Poly Int) (PMul let273!p let343!p))
(define-fun let333!p () (Poly Int) (PConst is_zero_inv_n49))
(define-fun let327!p () (Poly Int) (PMul let326!p let84!p))
(define-fun let325!p () (Poly Int) (PMul let324!p let84!p))
(define-fun let328!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let327!p let273!p) let294!p) let325!p) let272!p))
(define-fun let334!p () (Poly Int) (PMul let333!p let328!p))
(define-fun let168!p () (Poly Int) (PConst is_zero_n50))
(define-fun let331!p () (Poly Int) (PMul let168!p let84!p))
(define-fun let332!p () (Poly Int) (PAdd let331!p let77!p))
(define-fun let329!p () (Poly Int) (PMul let168!p let328!p))
(define-fun let322!p () (Poly Int) (PMul let168!p let230!p))
(define-fun let161!p () (Poly Int) (PConst mul_n51))
(define-fun let318!p () (Poly Int) (PMul let163!p let177!p))
(define-fun let319!p () (Poly Int) (PAdd let318!p let160!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let84!p))
(define-fun let220!p () (Poly Int) (PAdd let162!p let77!p))
(define-fun let320!p () (Poly Int) (PMul let319!p let220!p))
(define-fun let165!p () (Poly Int) (PConst mul_n52))
(define-fun let316!p () (Poly Int) (PMul let315!p let314!p))
(define-fun let136!p () (Poly Int) (PConst mul_n53))
(define-fun let311!p () (Poly Int) (PAdd let310!p let77!p))
(define-fun let312!p () (Poly Int) (PMul let311!p let273!p))
(define-fun let104!p () (Poly Int) (PConst mul_n54))
(define-fun let308!p () (Poly Int) (PMul let307!p let307!p))
(define-fun let123!p () (Poly Int) (PConst mul_n55))
(define-fun let303!p () (Poly Int) (PAdd (PAdd let168!p let123!p) let84!p))
(define-fun let305!p () (Poly Int) (PMul let304!p let303!p))
(define-fun let95!p () (Poly Int) (PConst mul_n56))
(define-fun let301!p () (Poly Int) (PMul let300!p let104!p))
(define-fun let151!p () (Poly Int) (PConst mul_n57))
(define-fun let290!p () (Poly Int) (PConst is_zero_inv_n58))
(define-fun let124!p () (Poly Int) (PMul let123!p let84!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let84!p))
(define-fun let152!p () (Poly Int) (PMul let151!p let84!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let84!p))
(define-fun let285!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let124!p let165!p) let95!p) let137!p) let242!p) let163!p) let152!p) let105!p) let161!p) let272!p))
(define-fun let291!p () (Poly Int) (PMul let290!p let285!p))
(define-fun let282!p () (Poly Int) (PConst is_zero_n59))
(define-fun let288!p () (Poly Int) (PMul let282!p let84!p))
(define-fun let289!p () (Poly Int) (PAdd let288!p let77!p))
(define-fun let286!p () (Poly Int) (PMul let282!p let285!p))
(define-fun let283!p () (Poly Int) (PMul let282!p let282!p))
(define-fun let111!p () (Poly Int) (PConst mul_n60))
(define-fun let279!p () (Poly Int) (PConst is_zero_inv_n61))
(define-fun let275!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let274!p let137!p) let124!p) let200!p) let272!p))
(define-fun let280!p () (Poly Int) (PMul let279!p let275!p))
(define-fun let130!p () (Poly Int) (PConst is_zero_n62))
(define-fun let131!p () (Poly Int) (PMul let130!p let84!p))
(define-fun let278!p () (Poly Int) (PAdd let131!p let77!p))
(define-fun let276!p () (Poly Int) (PMul let130!p let275!p))
(define-fun let269!p () (Poly Int) (PConst is_zero_inv_n63))
(define-fun let265!p () (Poly Int) (PMul let264!p let84!p))
(define-fun let129!p () (Poly Int) (PConst 4))
(define-fun let266!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let265!p let263!p) let149!p) let123!p) let241!p) let261!p) let130!p) let259!p) let114!p) let200!p) let258!p) let111!p) let238!p) let129!p))
(define-fun let270!p () (Poly Int) (PMul let269!p let266!p))
(define-fun let223!p () (Poly Int) (PConst is_zero_n64))
(define-fun let224!p () (Poly Int) (PMul let223!p let84!p))
(define-fun let225!p () (Poly Int) (PAdd let224!p let77!p))
(define-fun let267!p () (Poly Int) (PMul let223!p let266!p))
(define-fun let239!p () (Poly Int) (PMul let183!p let84!p))
(define-fun let254!p () (Poly Int) (PMul let253!p let84!p))
(define-fun let255!p () (Poly Int) (PAdd (PAdd let239!p let254!p) let77!p))
(define-fun let256!p () (Poly Int) (PMul let223!p let255!p))
(define-fun let244!p () (Poly Int) (PConst mul_n65))
(define-fun let250!p () (Poly Int) (PConst is_zero_inv_n66))
(define-fun let245!p () (Poly Int) (PMul let244!p let84!p))
(define-fun let246!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let245!p let163!p) let243!p) let241!p) let240!p) let239!p) let238!p) let160!p))
(define-fun let251!p () (Poly Int) (PMul let250!p let246!p))
(define-fun let88!p () (Poly Int) (PConst is_zero_n67))
(define-fun let89!p () (Poly Int) (PMul let88!p let84!p))
(define-fun let249!p () (Poly Int) (PAdd let89!p let77!p))
(define-fun let247!p () (Poly Int) (PMul let88!p let246!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let77!p))
(define-fun let234!p () (Poly Int) (PAdd (PAdd let116!p let233!p) let113!p))
(define-fun let235!p () (Poly Int) (PMul let153!p let234!p))
(define-fun let214!p () (Poly Int) (PConst mul_n68))
(define-fun let103!p () (Poly Int) (PMul let102!p let84!p))
(define-fun let229!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let117!p let103!p) let114!p) let91!p) let182!p) let160!p))
(define-fun let231!p () (Poly Int) (PMul let230!p let229!p))
(define-fun let226!p () (Poly Int) (PConst mul_n69))
(define-fun let227!p () (Poly Int) (PMul let226!p let225!p))
(define-fun let206!p () (Poly Int) (PConst mul_n70))
(define-fun let207!p () (Poly Int) (PMul let206!p let84!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let77!p))
(define-fun let221!p () (Poly Int) (PMul let208!p let220!p))
(define-fun let215!p () (Poly Int) (PConst mul_n71))
(define-fun let216!p () (Poly Int) (PMul let215!p let84!p))
(define-fun let217!p () (Poly Int) (PAdd let216!p let77!p))
(define-fun let218!p () (Poly Int) (PMul let217!p let214!p))
(define-fun let112!p () (Poly Int) (PConst mul_n72))
(define-fun let166!p () (Poly Int) (PMul let165!p let84!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd let166!p let164!p) let162!p) let160!p))
(define-fun let212!p () (Poly Int) (PMul let211!p let167!p))
(define-fun let203!p () (Poly Int) (PConst mul_n73))
(define-fun let204!p () (Poly Int) (PMul let203!p let84!p))
(define-fun let205!p () (Poly Int) (PAdd let112!p let204!p))
(define-fun let209!p () (Poly Int) (PMul let208!p let205!p))
(define-fun let96!p () (Poly Int) (PConst mul_n74))
(define-fun let201!p () (Poly Int) (PMul let161!p let200!p))
(define-fun let115!p () (Poly Int) (PConst mul_n75))
(define-fun let196!p () (Poly Int) (PAdd (PAdd (PAdd let165!p let163!p) let161!p) let84!p))
(define-fun let198!p () (Poly Int) (PMul let197!p let196!p))
(define-fun let134!p () (Poly Int) (PConst mul_n76))
(define-fun let135!p () (Poly Int) (PMul let134!p let84!p))
(define-fun let192!p () (Poly Int) (PAdd let135!p let138!p))
(define-fun let194!p () (Poly Int) (PMul let193!p let192!p))
(define-fun let98!p () (Poly Int) (PConst mul_n77))
(define-fun let189!p () (Poly Int) (PAdd (PAdd let95!p let124!p) let77!p))
(define-fun let187!p () (Poly Int) (PMul let94!p let84!p))
(define-fun let188!p () (Poly Int) (PAdd (PAdd (PAdd let100!p let187!p) let182!p) let161!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let188!p))
(define-fun let118!p () (Poly Int) (PConst mul_n78))
(define-fun let176!p () (Poly Int) (PAdd (PAdd (PAdd let101!p let94!p) let175!p) let118!p))
(define-fun let184!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let117!p let103!p) let114!p) let183!p) let91!p) let182!p) let77!p))
(define-fun let185!p () (Poly Int) (PMul let176!p let184!p))
(define-fun let92!p () (Poly Int) (PConst mul_n79))
(define-fun let178!p () (Poly Int) (PMul let138!p let177!p))
(define-fun let179!p () (Poly Int) (PAdd let178!p let160!p))
(define-fun let180!p () (Poly Int) (PMul let179!p let176!p))
(define-fun let106!p () (Poly Int) (PConst mul_n80))
(define-fun let171!p () (Poly Int) (PAdd let105!p let77!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let171!p))
(define-fun let119!p () (Poly Int) (PConst mul_n81))
(define-fun let169!p () (Poly Int) (PMul let168!p let167!p))
(define-fun let157!p () (Poly Int) (PConst mul_n82))
(define-fun let156!p () (Poly Int) (PAdd let135!p let77!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let156!p))
(define-fun let108!p () (Poly Int) (PConst mul_n83))
(define-fun let150!p () (Poly Int) (PAdd let111!p let149!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let150!p))
(define-fun let121!p () (Poly Int) (PConst mul_n84))
(define-fun let145!p () (Poly Int) (PConst is_zero_inv_n85))
(define-fun let140!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let139!p let137!p) let135!p) let133!p) let132!p) let131!p) let129!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let140!p))
(define-fun let110!p () (Poly Int) (PConst is_zero_n86))
(define-fun let143!p () (Poly Int) (PMul let110!p let84!p))
(define-fun let144!p () (Poly Int) (PAdd let143!p let77!p))
(define-fun let141!p () (Poly Int) (PMul let110!p let140!p))
(define-fun let126!p () (Poly Int) (PConst is_zero_inv_n87))
(define-fun let122!p () (Poly Int) (PMul let121!p let84!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let84!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let84!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let84!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let84!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let84!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let84!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let124!p let122!p) let120!p) let118!p) let117!p) let115!p) let114!p) let112!p) let111!p) let110!p) let109!p) let107!p) let105!p) let103!p) let101!p) let99!p) let97!p) let95!p) let94!p) let93!p) let91!p) let90!p) let89!p) let87!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let125!p))
(define-fun let76!p () (Poly Int) (PConst return_n10))
(define-fun let85!p () (Poly Int) (PMul let76!p let84!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let77!p))
; native part
(assert (>= return_n10 0)) ; native 0
(assert (< return_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= is_zero_n67 0)) ; native 2
(assert (< is_zero_n67 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n6 0)) ; native 4
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n41 0)) ; native 6
(assert (< mul_n41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n79 0)) ; native 8
(assert (< mul_n79 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n15 0)) ; native 10
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n56 0)) ; native 12
(assert (< mul_n56 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n74 0)) ; native 14
(assert (< mul_n74 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n77 0)) ; native 16
(assert (< mul_n77 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= i_n7 0)) ; native 18
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n42 0)) ; native 20
(assert (< mul_n42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n54 0)) ; native 22
(assert (< mul_n54 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n80 0)) ; native 24
(assert (< mul_n80 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n83 0)) ; native 26
(assert (< mul_n83 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= is_zero_n86 0)) ; native 28
(assert (< is_zero_n86 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n60 0)) ; native 30
(assert (< mul_n60 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n72 0)) ; native 32
(assert (< mul_n72 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= f_n2 0)) ; native 34
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n75 0)) ; native 36
(assert (< mul_n75 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= is_zero_n40 0)) ; native 38
(assert (< is_zero_n40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n78 0)) ; native 40
(assert (< mul_n78 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n81 0)) ; native 42
(assert (< mul_n81 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n84 0)) ; native 44
(assert (< mul_n84 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n55 0)) ; native 46
(assert (< mul_n55 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_inv_n87 0)) ; native 48
(assert (< is_zero_inv_n87 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= is_zero_n62 0)) ; native 50
(assert (< is_zero_n62 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n17 0)) ; native 52
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n76 0)) ; native 54
(assert (< mul_n76 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n53 0)) ; native 56
(assert (< mul_n53 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= g_n0 0)) ; native 58
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= is_zero_inv_n85 0)) ; native 60
(assert (< is_zero_inv_n85 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n38 0)) ; native 62
(assert (< mul_n38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= mul_n57 0)) ; native 64
(assert (< mul_n57 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n82 0)) ; native 66
(assert (< mul_n82 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n51 0)) ; native 68
(assert (< mul_n51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= is_zero_n24 0)) ; native 70
(assert (< is_zero_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n52 0)) ; native 72
(assert (< mul_n52 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= is_zero_n50 0)) ; native 74
(assert (< is_zero_n50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n14 0)) ; native 76
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= mul_n44 0)) ; native 78
(assert (< mul_n44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n21 0)) ; native 80
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= l_n12 0)) ; native 82
(assert (< l_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= mul_n73 0)) ; native 84
(assert (< mul_n73 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= mul_n70 0)) ; native 86
(assert (< mul_n70 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n68 0)) ; native 88
(assert (< mul_n68 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= mul_n71 0)) ; native 90
(assert (< mul_n71 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= is_zero_n64 0)) ; native 92
(assert (< is_zero_n64 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= mul_n69 0)) ; native 94
(assert (< mul_n69 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= mul_n26 0)) ; native 96
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= mul_n19 0)) ; native 98
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= is_zero_n28 0)) ; native 100
(assert (< is_zero_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= mul_n36 0)) ; native 102
(assert (< mul_n36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= is_zero_n34 0)) ; native 104
(assert (< is_zero_n34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= mul_n65 0)) ; native 106
(assert (< mul_n65 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= is_zero_inv_n66 0)) ; native 108
(assert (< is_zero_inv_n66 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= mul_n46 0)) ; native 110
(assert (< mul_n46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= is_zero_n30 0)) ; native 112
(assert (< is_zero_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= e_n4 0)) ; native 114
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= mul_n45 0)) ; native 116
(assert (< mul_n45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= k_n3 0)) ; native 118
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= is_zero_inv_n63 0)) ; native 120
(assert (< is_zero_inv_n63 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= is_zero_n48 0)) ; native 122
(assert (< is_zero_n48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= is_zero_inv_n61 0)) ; native 124
(assert (< is_zero_inv_n61 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= is_zero_n59 0)) ; native 126
(assert (< is_zero_n59 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= is_zero_inv_n58 0)) ; native 128
(assert (< is_zero_inv_n58 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= mul_n20 0)) ; native 130
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= mul_n37 0)) ; native 132
(assert (< mul_n37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= mul_n35 0)) ; native 134
(assert (< mul_n35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= b_n11 0)) ; native 136
(assert (< b_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= a_n1 0)) ; native 138
(assert (< a_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= c_n8 0)) ; native 140
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= is_zero_inv_n49 0)) ; native 142
(assert (< is_zero_inv_n49 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= mul_n22 0)) ; native 144
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= j_n5 0)) ; native 146
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= mul_n16 0)) ; native 148
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= mul_n13 0)) ; native 150
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= is_zero_inv_n47 0)) ; native 152
(assert (< is_zero_inv_n47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= is_zero_n32 0)) ; native 154
(assert (< is_zero_n32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= mul_n43 0)) ; native 156
(assert (< mul_n43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= is_zero_inv_n39 0)) ; native 158
(assert (< is_zero_inv_n39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= h_n9 0)) ; native 160
(assert (< h_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= is_zero_inv_n33 0)) ; native 162
(assert (< is_zero_inv_n33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= is_zero_inv_n31 0)) ; native 164
(assert (< is_zero_inv_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= is_zero_inv_n29 0)) ; native 166
(assert (< is_zero_inv_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= is_zero_inv_n27 0)) ; native 168
(assert (< is_zero_inv_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= mul_n25 0)) ; native 170
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert (>= is_zero_inv_n23 0)) ; native 172
(assert (< is_zero_inv_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 173
(assert (>= mul_n18 0)) ; native 174
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 175
(assert let490) ; native 176
(assert let488) ; native 177
(assert let486) ; native 178
(assert let484) ; native 179
(assert let482) ; native 180
(assert let480) ; native 181
(assert let478) ; native 182
(assert let476) ; native 183
(assert let474) ; native 184
(assert let472) ; native 185
(assert let470) ; native 186
(assert let468) ; native 187
(assert let465) ; native 188
(assert let463) ; native 189
(assert let460) ; native 190
(assert let458) ; native 191
(assert let455) ; native 192
(assert let453) ; native 193
(assert let451) ; native 194
(assert let447) ; native 195
(assert let445) ; native 196
(assert let441) ; native 197
(assert let439) ; native 198
(assert let436) ; native 199
(assert let432) ; native 200
(assert let429) ; native 201
(assert let425) ; native 202
(assert let421) ; native 203
(assert let418) ; native 204
(assert let414) ; native 205
(assert let411) ; native 206
(assert let407) ; native 207
(assert let403) ; native 208
(assert let400) ; native 209
(assert let395) ; native 210
(assert let392) ; native 211
(assert let388) ; native 212
(assert let384) ; native 213
(assert let382) ; native 214
(assert let379) ; native 215
(assert let374) ; native 216
(assert let371) ; native 217
(assert let367) ; native 218
(assert let364) ; native 219
(assert let360) ; native 220
(assert let354) ; native 221
(assert let349) ; native 222
(assert let345) ; native 223
(assert let335) ; native 224
(assert let330) ; native 225
(assert let323) ; native 226
(assert let321) ; native 227
(assert let317) ; native 228
(assert let313) ; native 229
(assert let309) ; native 230
(assert let306) ; native 231
(assert let302) ; native 232
(assert let292) ; native 233
(assert let287) ; native 234
(assert let284) ; native 235
(assert let281) ; native 236
(assert let277) ; native 237
(assert let271) ; native 238
(assert let268) ; native 239
(assert let257) ; native 240
(assert let252) ; native 241
(assert let248) ; native 242
(assert let236) ; native 243
(assert let232) ; native 244
(assert let228) ; native 245
(assert let222) ; native 246
(assert let219) ; native 247
(assert let213) ; native 248
(assert let210) ; native 249
(assert let202) ; native 250
(assert let199) ; native 251
(assert let195) ; native 252
(assert let191) ; native 253
(assert let186) ; native 254
(assert let181) ; native 255
(assert let174) ; native 256
(assert let170) ; native 257
(assert let159) ; native 258
(assert let155) ; native 259
(assert let147) ; native 260
(assert let142) ; native 261
(assert let128) ; native 262
(assert (not let83)) ; native 263
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let9 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
(assert (= sel_4 (ite let15 1 0))) ; def sel_4
(assert (= sel_5 (ite let0 1 0))) ; def sel_5
(assert (= sel_6 (ite let14 1 0))) ; def sel_6
(assert (= sel_7 (ite let2 1 0))) ; def sel_7
(assert (= sel_8 (ite let12 1 0))) ; def sel_8
(assert (= sel_9 (ite let11 1 0))) ; def sel_9
(assert (= sel_10 (ite let17 1 0))) ; def sel_10
(assert (= sel_11 (ite let1 1 0))) ; def sel_11
(assert (= sel_12 (ite let22 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let324!p let489!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let138!p let487!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let90!p let485!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let264!p let483!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let100!p let481!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let396!p let479!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let326!p let477!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let200!p let475!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let315!p let473!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let338!p let471!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let260!p let469!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let113!p let467!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let464!p let341!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let462!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let459!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let457!p let339!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let454!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let452!p let449!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let450!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let446!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let444!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let440!p let336!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let438!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let435!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let431!p let427!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let428!p let230!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let424!p let422!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let420!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let417!p let415!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let413!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let410!p let408!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let406!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let402!p let314!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let399!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let394!p let298!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let391!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let387!p let297!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let383!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let381!p let307!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let378!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let373!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let370!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let366!p let362!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let363!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (eqmodP1 let359!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 220
(assert (eqmodP1 let353!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 221
(assert (eqmodP1 let348!p let346!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 222
(assert (eqmodP1 let344!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 223
(assert (eqmodP1 let334!p let332!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let329!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let322!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let320!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let316!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let312!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let308!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let305!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (eqmodP1 let301!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 232
(assert (eqmodP1 let291!p let289!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 233
(assert (eqmodP1 let286!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 234
(assert (eqmodP1 let283!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 235
(assert (eqmodP1 let280!p let278!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 236
(assert (eqmodP1 let276!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 237
(assert (eqmodP1 let270!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 238
(assert (eqmodP1 let267!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 239
(assert (eqmodP1 let256!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 240
(assert (eqmodP1 let251!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 241
(assert (eqmodP1 let247!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 242
(assert (eqmodP1 let235!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 243
(assert (eqmodP1 let231!p let226!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 244
(assert (eqmodP1 let227!p let206!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 245
(assert (eqmodP1 let221!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 246
(assert (eqmodP1 let218!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 247
(assert (eqmodP1 let212!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 248
(assert (eqmodP1 let209!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 249
(assert (eqmodP1 let201!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 250
(assert (eqmodP1 let198!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 251
(assert (eqmodP1 let194!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 252
(assert (eqmodP1 let190!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 253
(assert (eqmodP1 let185!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 254
(assert (eqmodP1 let180!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 255
(assert (eqmodP1 let173!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 256
(assert (eqmodP1 let169!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 257
(assert (eqmodP1 let158!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 258
(assert (eqmodP1 let154!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 259
(assert (eqmodP1 let146!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 260
(assert (eqmodP1 let141!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 261
(assert (eqmodP1 let127!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 262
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
(check-sat)
(exit)
