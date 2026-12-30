; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-12v-032t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 46/46/46/46 disj 0/0/0/0 neg 1/0/1/0 other 92/0/92/0; selectors 12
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
(declare-fun k () Bool)
(declare-fun b () Bool)
(declare-fun j () Bool)
(declare-fun l () Bool)
(declare-fun a () Bool)
(declare-fun c () Bool)
(declare-fun f () Bool)
(declare-fun g () Bool)
(declare-fun e () Bool)
(declare-fun i () Bool)
(declare-fun d () Bool)
(declare-fun h () Bool)
(declare-fun return_n10 () Int)
(declare-fun is_zero_n43 () Int)
(declare-fun is_zero_n17 () Int)
(declare-fun mul_n33 () Int)
(declare-fun mul_n44 () Int)
(declare-fun is_zero_n32 () Int)
(declare-fun mul_n45 () Int)
(declare-fun mul_n40 () Int)
(declare-fun is_zero_inv_n46 () Int)
(declare-fun j_n5 () Int)
(declare-fun mul_n13 () Int)
(declare-fun f_n2 () Int)
(declare-fun mul_n39 () Int)
(declare-fun is_zero_n27 () Int)
(declare-fun a_n1 () Int)
(declare-fun mul_n41 () Int)
(declare-fun k_n3 () Int)
(declare-fun mul_n34 () Int)
(declare-fun mul_n21 () Int)
(declare-fun c_n8 () Int)
(declare-fun is_zero_inv_n42 () Int)
(declare-fun mul_n30 () Int)
(declare-fun mul_n38 () Int)
(declare-fun mul_n37 () Int)
(declare-fun is_zero_n36 () Int)
(declare-fun e_n4 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n19 () Int)
(declare-fun is_zero_n25 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n14 () Int)
(declare-fun is_zero_n23 () Int)
(declare-fun is_zero_n29 () Int)
(declare-fun is_zero_inv_n35 () Int)
(declare-fun d_n6 () Int)
(declare-fun h_n9 () Int)
(declare-fun l_n12 () Int)
(declare-fun i_n7 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n31 () Int)
(declare-fun is_zero_inv_n28 () Int)
(declare-fun b_n11 () Int)
(declare-fun is_zero_inv_n26 () Int)
(declare-fun is_zero_inv_n22 () Int)
(declare-fun mul_n18 () Int)
(declare-fun is_zero_inv_n16 () Int)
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
(define-fun let0 () Bool k)
(define-fun let1 () Bool b)
(define-fun let2 () Bool j)
(define-fun let3 () Bool l)
(define-fun let4 () Bool a)
(define-fun let5 () Bool (ite let4 let3 let2))
(define-fun let6 () Bool (ite let5 let1 let0))
(define-fun let7 () Bool c)
(define-fun let8 () Bool (not let7))
(define-fun let9 () Bool (=> let8 let6))
(define-fun let10 () Bool (not let1))
(define-fun let11 () Bool f)
(define-fun let12 () Bool g)
(define-fun let13 () Bool e)
(define-fun let14 () Bool i)
(define-fun let15 () Bool d)
(define-fun let16 () Bool (or let15 let7 let14 let13 let12 let11))
(define-fun let17 () Bool (not let11))
(define-fun let18 () Bool (and let17 let16 let10))
(define-fun let19 () Bool (not let16))
(define-fun let20 () Bool h)
(define-fun let21 () Bool (=> let13 let20))
(define-fun let22 () Bool (or let21 let0))
(define-fun let23 () Bool (or let12 let22 let19 let8 let0 let15))
(define-fun let24 () Bool (and let23 let3 let4 let18 let2 let18))
(define-fun let25 () Bool (or let10 let7 let11 let13))
(define-fun let26 () Bool (or let2 let24 let14 let25 let19))
(define-fun let27 () Bool (not let22))
(define-fun let28 () Bool (=> let23 let27))
(define-fun let29 () Bool (and let20 let28 let17 let3 let5 let25 let15 let21 let26 let14 let12 let6 let24 let10 let1 let9))
(define-fun let30 () Bool (= let19 let29))
(define-fun let31 () Bool (not let27))
(define-fun let32 () Bool (= let31 let0))
(define-fun let33 () Bool (and let27 let9 let26 let18 let5 let23 let24 let11 let6))
(define-fun let34 () Bool (ite let7 let17 let33))
(define-fun let35 () Bool (= let34 let32))
(define-fun let36 () Bool (and let21 let13))
(define-fun let37 () Bool (ite let36 let35 let30))
(define-fun let38 () Bool (=> let36 let28))
(define-fun let39 () Bool (and let8 let25 let38 let32 let4))
(define-fun let40 () Bool (or let36 let16))
(define-fun let41 () Bool (not let5))
(define-fun let42 () Bool (=> let17 let41))
(define-fun let43 () Bool (or let42 let40 let39 let37))
(define-fun let44 () Int return_n10)
(define-fun let45 () Int 1)
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (= let46 let43))
(define-fun let48 () Int 0)
(define-fun let49 () Bool (= (mod (- let48 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Bool (or let46 let49))
(define-fun let51 () Bool (and let50 let47))
(define-fun let52 () Int 3)
(define-fun let53 () Int is_zero_n43)
(define-fun let54 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let55 () Int is_zero_n17)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Int mul_n33)
(define-fun let58 () Int mul_n44)
(define-fun let59 () Int (* let58 let54))
(define-fun let60 () Int is_zero_n32)
(define-fun let61 () Int (* let60 let54))
(define-fun let62 () Int mul_n45)
(define-fun let63 () Int (* let62 let54))
(define-fun let64 () Int mul_n40)
(define-fun let65 () Int (+ let64 let63 let61 let59 let57 let56 let53 let52))
(define-fun let66 () Int (* let44 let54))
(define-fun let67 () Int (+ let66 let45))
(define-fun let68 () Int (* let67 let65))
(define-fun let69 () Bool (= (mod (- let68 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int is_zero_inv_n46)
(define-fun let71 () Int (* let70 let65))
(define-fun let72 () Bool (= (mod (- let71 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int j_n5)
(define-fun let74 () Int mul_n13)
(define-fun let75 () Int (+ let74 let73))
(define-fun let76 () Int f_n2)
(define-fun let77 () Int (* let76 let54))
(define-fun let78 () Int (+ let77 let45))
(define-fun let79 () Int (* let78 let75))
(define-fun let80 () Bool (= (mod (- let79 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int mul_n39)
(define-fun let82 () Int (* let81 let54))
(define-fun let83 () Int (+ let82 let45))
(define-fun let84 () Int (* let83 let55))
(define-fun let85 () Bool (= (mod (- let84 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int 2)
(define-fun let87 () Int is_zero_n27)
(define-fun let88 () Int a_n1)
(define-fun let89 () Int (* let88 let54))
(define-fun let90 () Int mul_n41)
(define-fun let91 () Int k_n3)
(define-fun let92 () Int mul_n34)
(define-fun let93 () Int (* let92 let54))
(define-fun let94 () Int mul_n21)
(define-fun let95 () Int (* let94 let54))
(define-fun let96 () Int c_n8)
(define-fun let97 () Int (+ let96 let95 let93 let91 let90 let89 let87 let86))
(define-fun let98 () Int (* let53 let97))
(define-fun let99 () Bool (= (mod (- let98 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let53 let54))
(define-fun let101 () Int (+ let100 let45))
(define-fun let102 () Int is_zero_inv_n42)
(define-fun let103 () Int (* let102 let97))
(define-fun let104 () Bool (= (mod (- let103 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int mul_n30)
(define-fun let106 () Int (* let81 let105))
(define-fun let107 () Bool (= (mod (- let106 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int mul_n38)
(define-fun let109 () Int mul_n37)
(define-fun let110 () Int (* let109 let54))
(define-fun let111 () Int (* let57 let54))
(define-fun let112 () Int is_zero_n36)
(define-fun let113 () Int (* let112 let54))
(define-fun let114 () Int (+ let60 let113 let111 let55 let110 let95 let93 let108 let91))
(define-fun let115 () Int (* let81 let114))
(define-fun let116 () Bool (= (mod (- let115 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int e_n4)
(define-fun let118 () Int mul_n20)
(define-fun let119 () Int (* let118 let54))
(define-fun let120 () Int (+ let119 let45))
(define-fun let121 () Int (* let120 let117))
(define-fun let122 () Bool (= (mod (- let121 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let91 let54))
(define-fun let124 () Int (+ let94 let92 let123))
(define-fun let125 () Int (* let109 let86))
(define-fun let126 () Int (* let112 let86))
(define-fun let127 () Int (+ let126 let125))
(define-fun let128 () Int (* let127 let124))
(define-fun let129 () Bool (= (mod (- let128 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (+ let113 let77 let45))
(define-fun let131 () Int (* let96 let130))
(define-fun let132 () Bool (= (mod (- let131 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int 6)
(define-fun let134 () Int mul_n19)
(define-fun let135 () Int (* let134 let54))
(define-fun let136 () Int is_zero_n25)
(define-fun let137 () Int (* let136 let54))
(define-fun let138 () Int mul_n15)
(define-fun let139 () Int (* let73 let54))
(define-fun let140 () Int mul_n14)
(define-fun let141 () Int (* let140 let54))
(define-fun let142 () Int is_zero_n23)
(define-fun let143 () Int (* let74 let54))
(define-fun let144 () Int is_zero_n29)
(define-fun let145 () Int (+ let123 let144 let143 let142 let141 let95 let139 let138 let77 let137 let135 let133))
(define-fun let146 () Int (* let112 let145))
(define-fun let147 () Bool (= (mod (- let146 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (+ let113 let45))
(define-fun let149 () Int is_zero_inv_n35)
(define-fun let150 () Int (* let149 let145))
(define-fun let151 () Bool (= (mod (- let150 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let153 () Int (* let94 let152))
(define-fun let154 () Int (+ let153 let86))
(define-fun let155 () Int (* let154 let91))
(define-fun let156 () Bool (= (mod (- let155 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let55 let86))
(define-fun let158 () Int (* let157 let60))
(define-fun let159 () Bool (= (mod (- let158 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int 9)
(define-fun let161 () Int d_n6)
(define-fun let162 () Int (* let161 let54))
(define-fun let163 () Int h_n9)
(define-fun let164 () Int (* let163 let54))
(define-fun let165 () Int l_n12)
(define-fun let166 () Int (* let165 let54))
(define-fun let167 () Int i_n7)
(define-fun let168 () Int (* let167 let54))
(define-fun let169 () Int g_n0)
(define-fun let170 () Int (* let169 let54))
(define-fun let171 () Int (+ let170 let144 let118 let141 let139 let76 let137 let143 let168 let105 let87 let138 let166 let164 let162 let123 let160))
(define-fun let172 () Int (* let60 let171))
(define-fun let173 () Bool (= (mod (- let172 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (+ let61 let45))
(define-fun let175 () Int is_zero_inv_n31)
(define-fun let176 () Int (* let175 let171))
(define-fun let177 () Bool (= (mod (- let176 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (+ let95 let45))
(define-fun let179 () Int (* let142 let54))
(define-fun let180 () Int (+ let179 let45))
(define-fun let181 () Int (* let180 let178))
(define-fun let182 () Bool (= (mod (- let181 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let87 let54))
(define-fun let184 () Int (+ let73 let167 let136 let55 let183 let45))
(define-fun let185 () Int (* let144 let184))
(define-fun let186 () Bool (= (mod (- let185 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let144 let54))
(define-fun let188 () Int (+ let187 let45))
(define-fun let189 () Int is_zero_inv_n28)
(define-fun let190 () Int (* let189 let184))
(define-fun let191 () Bool (= (mod (- let190 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int b_n11)
(define-fun let193 () Int (* let192 let54))
(define-fun let194 () Int (+ let96 let76 let117 let193 let45))
(define-fun let195 () Int (* let87 let194))
(define-fun let196 () Bool (= (mod (- let195 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (+ let183 let45))
(define-fun let198 () Int is_zero_inv_n26)
(define-fun let199 () Int (* let198 let194))
(define-fun let200 () Bool (= (mod (- let199 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int 5)
(define-fun let202 () Int (* let134 let152))
(define-fun let203 () Int (+ let139 let142 let166 let89 let202 let201))
(define-fun let204 () Int (* let136 let203))
(define-fun let205 () Bool (= (mod (- let204 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let96 let54))
(define-fun let207 () Int (+ let169 let95 let206 let55 let161 let91 let86))
(define-fun let208 () Int (* let142 let207))
(define-fun let209 () Bool (= (mod (- let208 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int is_zero_inv_n22)
(define-fun let211 () Int (* let210 let207))
(define-fun let212 () Bool (= (mod (- let211 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (+ let123 let45))
(define-fun let214 () Int (* let118 let213))
(define-fun let215 () Bool (= (mod (- let214 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (+ let164 let45))
(define-fun let217 () Int (* let117 let216))
(define-fun let218 () Bool (= (mod (- let217 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (+ let193 let45))
(define-fun let220 () Int mul_n18)
(define-fun let221 () Int (* let220 let219))
(define-fun let222 () Bool (= (mod (- let221 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (+ let56 let45))
(define-fun let224 () Int (* let78 let223))
(define-fun let225 () Bool (= (mod (- let224 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (+ let96 let169 let76 let167 let117 let161))
(define-fun let227 () Int (* let55 let226))
(define-fun let228 () Bool (= (mod (- let227 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int is_zero_inv_n16)
(define-fun let230 () Int (* let229 let226))
(define-fun let231 () Bool (= (mod (- let230 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (+ let141 let123 let45))
(define-fun let233 () Int (+ let206 let45))
(define-fun let234 () Int (* let233 let232))
(define-fun let235 () Bool (= (mod (- let234 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int (+ let123 let192))
(define-fun let237 () Int (* let75 let236))
(define-fun let238 () Bool (= (mod (- let237 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (+ let165 let139))
(define-fun let240 () Int (* let88 let239))
(define-fun let241 () Bool (= (mod (- let240 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let242 () Bool (and let241 let238 let235 let231 let228 let225 let222 let218 let215 let212 let209 let205 let200 let196 let191 let186 let182 let177 let173 let159 let156 let151 let147 let132 let129 let122 let116 let107 let104 let99 let85 let80 let72 let69))
(define-fun let243 () Int (ite let20 let45 let48))
(define-fun let244 () Bool (= (mod (- let163 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (ite let12 let45 let48))
(define-fun let246 () Bool (= (mod (- let169 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (ite let14 let45 let48))
(define-fun let248 () Bool (= (mod (- let167 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (ite let11 let45 let48))
(define-fun let250 () Bool (= (mod (- let76 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (ite let2 let45 let48))
(define-fun let252 () Bool (= (mod (- let73 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (ite let1 let45 let48))
(define-fun let254 () Bool (= (mod (- let192 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Int (ite let4 let45 let48))
(define-fun let256 () Bool (= (mod (- let88 let255) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let257 () Int (ite let7 let45 let48))
(define-fun let258 () Bool (= (mod (- let96 let257) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let259 () Int (ite let3 let45 let48))
(define-fun let260 () Bool (= (mod (- let165 let259) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let261 () Int (ite let0 let45 let48))
(define-fun let262 () Bool (= (mod (- let91 let261) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let263 () Int (ite let15 let45 let48))
(define-fun let264 () Bool (= (mod (- let161 let263) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let265 () Int (ite let13 let45 let48))
(define-fun let266 () Bool (= (mod (- let117 let265) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let267 () Bool (and let266 let264 let262 let260 let258 let256 let254 let252 let250 let248 let246 let244))
(define-fun let268 () Bool (and let267 let242))
(define-fun let269 () Bool (=> let268 let51))
(define-fun let270 () Bool (not let269))
(define-fun let117!p () (Poly Int) (PConst e_n4))
(define-fun let45!p () (Poly Int) (PConst 1))
(define-fun let48!p () (Poly Int) (PConst 0))
(define-fun let265!p () (Poly Int) (PAdd (PMul (PConst sel_1) let45!p) (PMul (PSub (PConst 1) (PConst sel_1)) let48!p)))
(define-fun let161!p () (Poly Int) (PConst d_n6))
(define-fun let263!p () (Poly Int) (PAdd (PMul (PConst sel_2) let45!p) (PMul (PSub (PConst 1) (PConst sel_2)) let48!p)))
(define-fun let91!p () (Poly Int) (PConst k_n3))
(define-fun let261!p () (Poly Int) (PAdd (PMul (PConst sel_3) let45!p) (PMul (PSub (PConst 1) (PConst sel_3)) let48!p)))
(define-fun let165!p () (Poly Int) (PConst l_n12))
(define-fun let259!p () (Poly Int) (PAdd (PMul (PConst sel_4) let45!p) (PMul (PSub (PConst 1) (PConst sel_4)) let48!p)))
(define-fun let96!p () (Poly Int) (PConst c_n8))
(define-fun let257!p () (Poly Int) (PAdd (PMul (PConst sel_5) let45!p) (PMul (PSub (PConst 1) (PConst sel_5)) let48!p)))
(define-fun let88!p () (Poly Int) (PConst a_n1))
(define-fun let255!p () (Poly Int) (PAdd (PMul (PConst sel_6) let45!p) (PMul (PSub (PConst 1) (PConst sel_6)) let48!p)))
(define-fun let192!p () (Poly Int) (PConst b_n11))
(define-fun let253!p () (Poly Int) (PAdd (PMul (PConst sel_7) let45!p) (PMul (PSub (PConst 1) (PConst sel_7)) let48!p)))
(define-fun let73!p () (Poly Int) (PConst j_n5))
(define-fun let251!p () (Poly Int) (PAdd (PMul (PConst sel_8) let45!p) (PMul (PSub (PConst 1) (PConst sel_8)) let48!p)))
(define-fun let76!p () (Poly Int) (PConst f_n2))
(define-fun let249!p () (Poly Int) (PAdd (PMul (PConst sel_9) let45!p) (PMul (PSub (PConst 1) (PConst sel_9)) let48!p)))
(define-fun let167!p () (Poly Int) (PConst i_n7))
(define-fun let247!p () (Poly Int) (PAdd (PMul (PConst sel_10) let45!p) (PMul (PSub (PConst 1) (PConst sel_10)) let48!p)))
(define-fun let169!p () (Poly Int) (PConst g_n0))
(define-fun let245!p () (Poly Int) (PAdd (PMul (PConst sel_11) let45!p) (PMul (PSub (PConst 1) (PConst sel_11)) let48!p)))
(define-fun let163!p () (Poly Int) (PConst h_n9))
(define-fun let243!p () (Poly Int) (PAdd (PMul (PConst sel_12) let45!p) (PMul (PSub (PConst 1) (PConst sel_12)) let48!p)))
(define-fun let54!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let139!p () (Poly Int) (PMul let73!p let54!p))
(define-fun let239!p () (Poly Int) (PAdd let165!p let139!p))
(define-fun let240!p () (Poly Int) (PMul let88!p let239!p))
(define-fun let74!p () (Poly Int) (PConst mul_n13))
(define-fun let75!p () (Poly Int) (PAdd let74!p let73!p))
(define-fun let123!p () (Poly Int) (PMul let91!p let54!p))
(define-fun let236!p () (Poly Int) (PAdd let123!p let192!p))
(define-fun let237!p () (Poly Int) (PMul let75!p let236!p))
(define-fun let140!p () (Poly Int) (PConst mul_n14))
(define-fun let206!p () (Poly Int) (PMul let96!p let54!p))
(define-fun let233!p () (Poly Int) (PAdd let206!p let45!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let54!p))
(define-fun let232!p () (Poly Int) (PAdd (PAdd let141!p let123!p) let45!p))
(define-fun let234!p () (Poly Int) (PMul let233!p let232!p))
(define-fun let138!p () (Poly Int) (PConst mul_n15))
(define-fun let229!p () (Poly Int) (PConst is_zero_inv_n16))
(define-fun let226!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let96!p let169!p) let76!p) let167!p) let117!p) let161!p))
(define-fun let230!p () (Poly Int) (PMul let229!p let226!p))
(define-fun let55!p () (Poly Int) (PConst is_zero_n17))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let223!p () (Poly Int) (PAdd let56!p let45!p))
(define-fun let227!p () (Poly Int) (PMul let55!p let226!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let54!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let45!p))
(define-fun let224!p () (Poly Int) (PMul let78!p let223!p))
(define-fun let220!p () (Poly Int) (PConst mul_n18))
(define-fun let193!p () (Poly Int) (PMul let192!p let54!p))
(define-fun let219!p () (Poly Int) (PAdd let193!p let45!p))
(define-fun let221!p () (Poly Int) (PMul let220!p let219!p))
(define-fun let134!p () (Poly Int) (PConst mul_n19))
(define-fun let164!p () (Poly Int) (PMul let163!p let54!p))
(define-fun let216!p () (Poly Int) (PAdd let164!p let45!p))
(define-fun let217!p () (Poly Int) (PMul let117!p let216!p))
(define-fun let118!p () (Poly Int) (PConst mul_n20))
(define-fun let213!p () (Poly Int) (PAdd let123!p let45!p))
(define-fun let214!p () (Poly Int) (PMul let118!p let213!p))
(define-fun let94!p () (Poly Int) (PConst mul_n21))
(define-fun let210!p () (Poly Int) (PConst is_zero_inv_n22))
(define-fun let95!p () (Poly Int) (PMul let94!p let54!p))
(define-fun let86!p () (Poly Int) (PConst 2))
(define-fun let207!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let169!p let95!p) let206!p) let55!p) let161!p) let91!p) let86!p))
(define-fun let211!p () (Poly Int) (PMul let210!p let207!p))
(define-fun let142!p () (Poly Int) (PConst is_zero_n23))
(define-fun let179!p () (Poly Int) (PMul let142!p let54!p))
(define-fun let180!p () (Poly Int) (PAdd let179!p let45!p))
(define-fun let208!p () (Poly Int) (PMul let142!p let207!p))
(define-fun let136!p () (Poly Int) (PConst is_zero_n25))
(define-fun let166!p () (Poly Int) (PMul let165!p let54!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let54!p))
(define-fun let152!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let202!p () (Poly Int) (PMul let134!p let152!p))
(define-fun let201!p () (Poly Int) (PConst 5))
(define-fun let203!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let139!p let142!p) let166!p) let89!p) let202!p) let201!p))
(define-fun let204!p () (Poly Int) (PMul let136!p let203!p))
(define-fun let198!p () (Poly Int) (PConst is_zero_inv_n26))
(define-fun let194!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let96!p let76!p) let117!p) let193!p) let45!p))
(define-fun let199!p () (Poly Int) (PMul let198!p let194!p))
(define-fun let87!p () (Poly Int) (PConst is_zero_n27))
(define-fun let183!p () (Poly Int) (PMul let87!p let54!p))
(define-fun let197!p () (Poly Int) (PAdd let183!p let45!p))
(define-fun let195!p () (Poly Int) (PMul let87!p let194!p))
(define-fun let189!p () (Poly Int) (PConst is_zero_inv_n28))
(define-fun let184!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let73!p let167!p) let136!p) let55!p) let183!p) let45!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let184!p))
(define-fun let144!p () (Poly Int) (PConst is_zero_n29))
(define-fun let187!p () (Poly Int) (PMul let144!p let54!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let45!p))
(define-fun let185!p () (Poly Int) (PMul let144!p let184!p))
(define-fun let178!p () (Poly Int) (PAdd let95!p let45!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let178!p))
(define-fun let105!p () (Poly Int) (PConst mul_n30))
(define-fun let175!p () (Poly Int) (PConst is_zero_inv_n31))
(define-fun let170!p () (Poly Int) (PMul let169!p let54!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let54!p))
(define-fun let143!p () (Poly Int) (PMul let74!p let54!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let54!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let54!p))
(define-fun let160!p () (Poly Int) (PConst 9))
(define-fun let171!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let170!p let144!p) let118!p) let141!p) let139!p) let76!p) let137!p) let143!p) let168!p) let105!p) let87!p) let138!p) let166!p) let164!p) let162!p) let123!p) let160!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let171!p))
(define-fun let60!p () (Poly Int) (PConst is_zero_n32))
(define-fun let61!p () (Poly Int) (PMul let60!p let54!p))
(define-fun let174!p () (Poly Int) (PAdd let61!p let45!p))
(define-fun let172!p () (Poly Int) (PMul let60!p let171!p))
(define-fun let157!p () (Poly Int) (PMul let55!p let86!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let60!p))
(define-fun let57!p () (Poly Int) (PConst mul_n33))
(define-fun let153!p () (Poly Int) (PMul let94!p let152!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let86!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let91!p))
(define-fun let92!p () (Poly Int) (PConst mul_n34))
(define-fun let149!p () (Poly Int) (PConst is_zero_inv_n35))
(define-fun let135!p () (Poly Int) (PMul let134!p let54!p))
(define-fun let133!p () (Poly Int) (PConst 6))
(define-fun let145!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let123!p let144!p) let143!p) let142!p) let141!p) let95!p) let139!p) let138!p) let77!p) let137!p) let135!p) let133!p))
(define-fun let150!p () (Poly Int) (PMul let149!p let145!p))
(define-fun let112!p () (Poly Int) (PConst is_zero_n36))
(define-fun let113!p () (Poly Int) (PMul let112!p let54!p))
(define-fun let148!p () (Poly Int) (PAdd let113!p let45!p))
(define-fun let146!p () (Poly Int) (PMul let112!p let145!p))
(define-fun let130!p () (Poly Int) (PAdd (PAdd let113!p let77!p) let45!p))
(define-fun let131!p () (Poly Int) (PMul let96!p let130!p))
(define-fun let109!p () (Poly Int) (PConst mul_n37))
(define-fun let126!p () (Poly Int) (PMul let112!p let86!p))
(define-fun let125!p () (Poly Int) (PMul let109!p let86!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let125!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd let94!p let92!p) let123!p))
(define-fun let128!p () (Poly Int) (PMul let127!p let124!p))
(define-fun let108!p () (Poly Int) (PConst mul_n38))
(define-fun let119!p () (Poly Int) (PMul let118!p let54!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let45!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let117!p))
(define-fun let81!p () (Poly Int) (PConst mul_n39))
(define-fun let111!p () (Poly Int) (PMul let57!p let54!p))
(define-fun let110!p () (Poly Int) (PMul let109!p let54!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let54!p))
(define-fun let114!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let60!p let113!p) let111!p) let55!p) let110!p) let95!p) let93!p) let108!p) let91!p))
(define-fun let115!p () (Poly Int) (PMul let81!p let114!p))
(define-fun let64!p () (Poly Int) (PConst mul_n40))
(define-fun let106!p () (Poly Int) (PMul let81!p let105!p))
(define-fun let90!p () (Poly Int) (PConst mul_n41))
(define-fun let102!p () (Poly Int) (PConst is_zero_inv_n42))
(define-fun let97!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let96!p let95!p) let93!p) let91!p) let90!p) let89!p) let87!p) let86!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let97!p))
(define-fun let53!p () (Poly Int) (PConst is_zero_n43))
(define-fun let100!p () (Poly Int) (PMul let53!p let54!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let45!p))
(define-fun let98!p () (Poly Int) (PMul let53!p let97!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let54!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let45!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let55!p))
(define-fun let58!p () (Poly Int) (PConst mul_n44))
(define-fun let79!p () (Poly Int) (PMul let78!p let75!p))
(define-fun let62!p () (Poly Int) (PConst mul_n45))
(define-fun let70!p () (Poly Int) (PConst is_zero_inv_n46))
(define-fun let63!p () (Poly Int) (PMul let62!p let54!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let54!p))
(define-fun let52!p () (Poly Int) (PConst 3))
(define-fun let65!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let64!p let63!p) let61!p) let59!p) let57!p) let56!p) let53!p) let52!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let65!p))
(define-fun let44!p () (Poly Int) (PConst return_n10))
(define-fun let66!p () (Poly Int) (PMul let44!p let54!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let45!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let65!p))
; native part
(assert (>= return_n10 0)) ; native 0
(assert (< return_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= is_zero_n43 0)) ; native 2
(assert (< is_zero_n43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= is_zero_n17 0)) ; native 4
(assert (< is_zero_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n33 0)) ; native 6
(assert (< mul_n33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n44 0)) ; native 8
(assert (< mul_n44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= is_zero_n32 0)) ; native 10
(assert (< is_zero_n32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n45 0)) ; native 12
(assert (< mul_n45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n40 0)) ; native 14
(assert (< mul_n40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= is_zero_inv_n46 0)) ; native 16
(assert (< is_zero_inv_n46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= j_n5 0)) ; native 18
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n13 0)) ; native 20
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= f_n2 0)) ; native 22
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n39 0)) ; native 24
(assert (< mul_n39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= is_zero_n27 0)) ; native 26
(assert (< is_zero_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_n1 0)) ; native 28
(assert (< a_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n41 0)) ; native 30
(assert (< mul_n41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= k_n3 0)) ; native 32
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n34 0)) ; native 34
(assert (< mul_n34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n21 0)) ; native 36
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= c_n8 0)) ; native 38
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= is_zero_inv_n42 0)) ; native 40
(assert (< is_zero_inv_n42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n30 0)) ; native 42
(assert (< mul_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n38 0)) ; native 44
(assert (< mul_n38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n37 0)) ; native 46
(assert (< mul_n37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_n36 0)) ; native 48
(assert (< is_zero_n36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= e_n4 0)) ; native 50
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n20 0)) ; native 52
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n19 0)) ; native 54
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= is_zero_n25 0)) ; native 56
(assert (< is_zero_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n15 0)) ; native 58
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n14 0)) ; native 60
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= is_zero_n23 0)) ; native 62
(assert (< is_zero_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= is_zero_n29 0)) ; native 64
(assert (< is_zero_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= is_zero_inv_n35 0)) ; native 66
(assert (< is_zero_inv_n35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= d_n6 0)) ; native 68
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= h_n9 0)) ; native 70
(assert (< h_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= l_n12 0)) ; native 72
(assert (< l_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= i_n7 0)) ; native 74
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= g_n0 0)) ; native 76
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= is_zero_inv_n31 0)) ; native 78
(assert (< is_zero_inv_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= is_zero_inv_n28 0)) ; native 80
(assert (< is_zero_inv_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_n11 0)) ; native 82
(assert (< b_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= is_zero_inv_n26 0)) ; native 84
(assert (< is_zero_inv_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= is_zero_inv_n22 0)) ; native 86
(assert (< is_zero_inv_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n18 0)) ; native 88
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= is_zero_inv_n16 0)) ; native 90
(assert (< is_zero_inv_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert let266) ; native 92
(assert let264) ; native 93
(assert let262) ; native 94
(assert let260) ; native 95
(assert let258) ; native 96
(assert let256) ; native 97
(assert let254) ; native 98
(assert let252) ; native 99
(assert let250) ; native 100
(assert let248) ; native 101
(assert let246) ; native 102
(assert let244) ; native 103
(assert let241) ; native 104
(assert let238) ; native 105
(assert let235) ; native 106
(assert let231) ; native 107
(assert let228) ; native 108
(assert let225) ; native 109
(assert let222) ; native 110
(assert let218) ; native 111
(assert let215) ; native 112
(assert let212) ; native 113
(assert let209) ; native 114
(assert let205) ; native 115
(assert let200) ; native 116
(assert let196) ; native 117
(assert let191) ; native 118
(assert let186) ; native 119
(assert let182) ; native 120
(assert let177) ; native 121
(assert let173) ; native 122
(assert let159) ; native 123
(assert let156) ; native 124
(assert let151) ; native 125
(assert let147) ; native 126
(assert let132) ; native 127
(assert let129) ; native 128
(assert let122) ; native 129
(assert let116) ; native 130
(assert let107) ; native 131
(assert let104) ; native 132
(assert let99) ; native 133
(assert let85) ; native 134
(assert let80) ; native 135
(assert let72) ; native 136
(assert let69) ; native 137
(assert (not let51)) ; native 138
; selector definitions
(assert (= sel_1 (ite let13 1 0))) ; def sel_1
(assert (= sel_2 (ite let15 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let3 1 0))) ; def sel_4
(assert (= sel_5 (ite let7 1 0))) ; def sel_5
(assert (= sel_6 (ite let4 1 0))) ; def sel_6
(assert (= sel_7 (ite let1 1 0))) ; def sel_7
(assert (= sel_8 (ite let2 1 0))) ; def sel_8
(assert (= sel_9 (ite let11 1 0))) ; def sel_9
(assert (= sel_10 (ite let14 1 0))) ; def sel_10
(assert (= sel_11 (ite let12 1 0))) ; def sel_11
(assert (= sel_12 (ite let20 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let117!p let265!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let161!p let263!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let91!p let261!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let165!p let259!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let96!p let257!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let88!p let255!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let192!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let73!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let76!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let167!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let169!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let163!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let240!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let237!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let234!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let230!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let227!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let224!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let221!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let217!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let214!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let211!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let208!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let204!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let199!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let195!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let190!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let185!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let181!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let176!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let172!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let158!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let155!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let150!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let146!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let131!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let128!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let121!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let115!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let106!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let103!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let98!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let84!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let79!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let71!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let68!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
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
