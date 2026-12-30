; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-06v-032t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 41/41/41/41 disj 0/0/0/0 neg 1/0/1/0 other 82/0/82/0; selectors 6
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
(declare-fun e () Bool)
(declare-fun c () Bool)
(declare-fun d () Bool)
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun f () Bool)
(declare-fun return_n3 () Int)
(declare-fun mul_n38 () Int)
(declare-fun mul_n40 () Int)
(declare-fun d_n1 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n39 () Int)
(declare-fun is_zero_n13 () Int)
(declare-fun e_n0 () Int)
(declare-fun mul_n37 () Int)
(declare-fun is_zero_n33 () Int)
(declare-fun is_zero_n35 () Int)
(declare-fun mul_n36 () Int)
(declare-fun mul_n21 () Int)
(declare-fun f_n5 () Int)
(declare-fun is_zero_inv_n34 () Int)
(declare-fun is_zero_n27 () Int)
(declare-fun mul_n28 () Int)
(declare-fun is_zero_n31 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n29 () Int)
(declare-fun is_zero_n19 () Int)
(declare-fun is_zero_inv_n32 () Int)
(declare-fun is_zero_inv_n30 () Int)
(declare-fun c_n2 () Int)
(declare-fun is_zero_n25 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n14 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n10 () Int)
(declare-fun is_zero_inv_n26 () Int)
(declare-fun mul_n22 () Int)
(declare-fun is_zero_inv_n24 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n15 () Int)
(declare-fun a_n6 () Int)
(declare-fun is_zero_inv_n18 () Int)
(declare-fun mul_n16 () Int)
(declare-fun is_zero_inv_n12 () Int)
(declare-fun mul_n9 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Bool e)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool (not let1))
(define-fun let3 () Bool (not let2))
(define-fun let4 () Bool c)
(define-fun let5 () Bool (not let4))
(define-fun let6 () Bool (or let0 let4))
(define-fun let7 () Bool (not let6))
(define-fun let8 () Bool d)
(define-fun let9 () Bool a)
(define-fun let10 () Bool b)
(define-fun let11 () Bool (ite let10 let9 let8))
(define-fun let12 () Bool (or let9 let4 let11))
(define-fun let13 () Bool (= let12 let7))
(define-fun let14 () Bool (or let1 let6 let13 let1))
(define-fun let15 () Bool f)
(define-fun let16 () Bool (ite let15 let1 let10))
(define-fun let17 () Bool (ite let16 let15 let11))
(define-fun let18 () Bool (or let8 let17 let14))
(define-fun let19 () Bool (and let12 let18 let8 let13 let5))
(define-fun let20 () Bool (ite let9 let10 let17))
(define-fun let21 () Bool (=> let20 let17))
(define-fun let22 () Bool (=> let18 let20))
(define-fun let23 () Bool (=> let12 let19))
(define-fun let24 () Bool (or let23 let16 let5 let22))
(define-fun let25 () Bool (and let23 let23 let13 let16 let24 let21 let10 let19 let2 let18))
(define-fun let26 () Bool (ite let4 let25 let19))
(define-fun let27 () Bool (= let7 let25))
(define-fun let28 () Bool (and let21 let7 let2 let2 let7))
(define-fun let29 () Bool (and let27 let28 let27 let26))
(define-fun let30 () Bool (not let29))
(define-fun let31 () Bool (or let15 let21 let1 let14))
(define-fun let32 () Bool (= let31 let14))
(define-fun let33 () Bool (and let32 let30 let3))
(define-fun let34 () Bool (and let14 let8 let11))
(define-fun let35 () Bool (and let34 let33))
(define-fun let36 () Int return_n3)
(define-fun let37 () Int 1)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Bool (= let38 let35))
(define-fun let40 () Int 0)
(define-fun let41 () Bool (= (mod (- let40 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (or let38 let41))
(define-fun let43 () Bool (and let42 let39))
(define-fun let44 () Int mul_n38)
(define-fun let45 () Int mul_n40)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Bool (= (mod (- let46 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int d_n1)
(define-fun let49 () Int mul_n8)
(define-fun let50 () Int (+ let49 let48))
(define-fun let51 () Int mul_n39)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Bool (= (mod (- let52 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let55 () Int is_zero_n13)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Int (+ let56 let37))
(define-fun let58 () Int (* let57 let48))
(define-fun let59 () Bool (= (mod (- let58 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int e_n0)
(define-fun let61 () Int (* let60 let54))
(define-fun let62 () Int (+ let61 let37))
(define-fun let63 () Int mul_n37)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Bool (= (mod (- let64 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int is_zero_n33)
(define-fun let67 () Int (* let66 let54))
(define-fun let68 () Int (+ let67 let37))
(define-fun let69 () Int is_zero_n35)
(define-fun let70 () Int mul_n36)
(define-fun let71 () Int (+ let70 let55 let69 let54))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Bool (= (mod (- let72 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int 2)
(define-fun let75 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let76 () Int (* let69 let75))
(define-fun let77 () Int (+ let76 let74))
(define-fun let78 () Int (* let77 let57))
(define-fun let79 () Bool (= (mod (- let78 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int 3)
(define-fun let81 () Int mul_n21)
(define-fun let82 () Int (* let81 let54))
(define-fun let83 () Int f_n5)
(define-fun let84 () Int (+ let61 let83 let82 let56 let80))
(define-fun let85 () Int (* let69 let84))
(define-fun let86 () Bool (= (mod (- let85 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let69 let54))
(define-fun let88 () Int (+ let87 let37))
(define-fun let89 () Int is_zero_inv_n34)
(define-fun let90 () Int (* let89 let84))
(define-fun let91 () Bool (= (mod (- let90 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int is_zero_n27)
(define-fun let93 () Int (* let92 let74))
(define-fun let94 () Int mul_n28)
(define-fun let95 () Int (* let94 let54))
(define-fun let96 () Int is_zero_n31)
(define-fun let97 () Int (* let96 let54))
(define-fun let98 () Int mul_n7)
(define-fun let99 () Int (* let98 let74))
(define-fun let100 () Int mul_n29)
(define-fun let101 () Int (* let100 let75))
(define-fun let102 () Int is_zero_n19)
(define-fun let103 () Int (* let102 let54))
(define-fun let104 () Int (+ let103 let101 let99 let97 let95 let93 let74))
(define-fun let105 () Int (* let66 let104))
(define-fun let106 () Bool (= (mod (- let105 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int is_zero_inv_n32)
(define-fun let108 () Int (* let107 let104))
(define-fun let109 () Bool (= (mod (- let108 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int 4)
(define-fun let111 () Int (* let98 let75))
(define-fun let112 () Int (* let60 let75))
(define-fun let113 () Int (+ let112 let81 let111 let110))
(define-fun let114 () Int (* let96 let113))
(define-fun let115 () Bool (= (mod (- let114 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (+ let97 let37))
(define-fun let117 () Int is_zero_inv_n30)
(define-fun let118 () Int (* let117 let113))
(define-fun let119 () Bool (= (mod (- let118 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let99 let92))
(define-fun let121 () Bool (= (mod (- let120 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (+ let103 let92))
(define-fun let123 () Int c_n2)
(define-fun let124 () Int (* let123 let122))
(define-fun let125 () Bool (= (mod (- let124 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int 5)
(define-fun let127 () Int is_zero_n25)
(define-fun let128 () Int mul_n17)
(define-fun let129 () Int mul_n11)
(define-fun let130 () Int (* let129 let54))
(define-fun let131 () Int mul_n14)
(define-fun let132 () Int (* let131 let54))
(define-fun let133 () Int b_n4)
(define-fun let134 () Int (* let133 let75))
(define-fun let135 () Int mul_n23)
(define-fun let136 () Int (* let135 let74))
(define-fun let137 () Int mul_n10)
(define-fun let138 () Int (* let137 let54))
(define-fun let139 () Int (+ let61 let138 let136 let98 let134 let132 let130 let128 let81 let127 let103 let126))
(define-fun let140 () Int (* let92 let139))
(define-fun let141 () Bool (= (mod (- let140 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let92 let54))
(define-fun let143 () Int (+ let142 let37))
(define-fun let144 () Int is_zero_inv_n26)
(define-fun let145 () Int (* let144 let139))
(define-fun let146 () Bool (= (mod (- let145 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int mul_n22)
(define-fun let148 () Int (* let147 let54))
(define-fun let149 () Int (* let135 let54))
(define-fun let150 () Int (* let123 let54))
(define-fun let151 () Int (+ let150 let149 let133 let131 let148 let80))
(define-fun let152 () Int (* let127 let151))
(define-fun let153 () Bool (= (mod (- let152 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let127 let54))
(define-fun let155 () Int (+ let154 let37))
(define-fun let156 () Int is_zero_inv_n24)
(define-fun let157 () Int (* let156 let151))
(define-fun let158 () Bool (= (mod (- let157 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (+ let103 let37))
(define-fun let160 () Int (+ let138 let37))
(define-fun let161 () Int (* let160 let159))
(define-fun let162 () Bool (= (mod (- let161 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let48 let54))
(define-fun let164 () Int mul_n20)
(define-fun let165 () Int (* let164 let54))
(define-fun let166 () Int mul_n15)
(define-fun let167 () Int (* let166 let54))
(define-fun let168 () Int (* let49 let54))
(define-fun let169 () Int (+ let168 let167 let165 let163 let37))
(define-fun let170 () Int (* let128 let54))
(define-fun let171 () Int (+ let170 let37))
(define-fun let172 () Int (* let171 let169))
(define-fun let173 () Bool (= (mod (- let172 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (+ let168 let163 let167 let37))
(define-fun let175 () Int (+ let49 let166 let164 let48))
(define-fun let176 () Int (* let175 let174))
(define-fun let177 () Bool (= (mod (- let176 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (+ let168 let167 let133 let163))
(define-fun let179 () Int a_n6)
(define-fun let180 () Int (* let179 let178))
(define-fun let181 () Bool (= (mod (- let180 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (+ let123 let98 let128 let163 let130 let74))
(define-fun let183 () Int (* let102 let182))
(define-fun let184 () Bool (= (mod (- let183 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int is_zero_inv_n18)
(define-fun let186 () Int (* let185 let182))
(define-fun let187 () Bool (= (mod (- let186 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int mul_n16)
(define-fun let189 () Int (* let188 let55))
(define-fun let190 () Bool (= (mod (- let189 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (+ let163 let37))
(define-fun let192 () Int (* let191 let174))
(define-fun let193 () Bool (= (mod (- let192 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (+ let168 let83 let163))
(define-fun let195 () Int (+ let133 let131))
(define-fun let196 () Int (* let195 let194))
(define-fun let197 () Bool (= (mod (- let196 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let133 let54))
(define-fun let199 () Int (+ let61 let198 let37))
(define-fun let200 () Int (* let83 let199))
(define-fun let201 () Bool (= (mod (- let200 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (+ let112 let137 let111 let129 let80))
(define-fun let203 () Int (* let55 let202))
(define-fun let204 () Bool (= (mod (- let203 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int is_zero_inv_n12)
(define-fun let206 () Int (* let205 let202))
(define-fun let207 () Bool (= (mod (- let206 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let137 let75))
(define-fun let209 () Int (+ let208 let74))
(define-fun let210 () Int (* let209 let98))
(define-fun let211 () Bool (= (mod (- let210 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (+ let168 let163 let37))
(define-fun let213 () Int mul_n9)
(define-fun let214 () Int (* let213 let212))
(define-fun let215 () Bool (= (mod (- let214 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (+ let150 let37))
(define-fun let217 () Int (* let179 let54))
(define-fun let218 () Int (+ let217 let37))
(define-fun let219 () Int (* let218 let216))
(define-fun let220 () Bool (= (mod (- let219 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (+ let163 let179))
(define-fun let222 () Int (* let133 let221))
(define-fun let223 () Bool (= (mod (- let222 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let62 let216))
(define-fun let225 () Bool (= (mod (- let224 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Bool (and let225 let223 let220 let215 let211 let207 let204 let201 let197 let193 let190 let187 let184 let181 let177 let173 let162 let158 let153 let146 let141 let125 let121 let119 let115 let109 let106 let91 let86 let79 let73 let65 let59 let53 let47))
(define-fun let227 () Int (ite let0 let37 let40))
(define-fun let228 () Bool (= (mod (- let60 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (ite let8 let37 let40))
(define-fun let230 () Bool (= (mod (- let48 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (ite let15 let37 let40))
(define-fun let232 () Bool (= (mod (- let83 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (ite let10 let37 let40))
(define-fun let234 () Bool (= (mod (- let133 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (ite let9 let37 let40))
(define-fun let236 () Bool (= (mod (- let179 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (ite let4 let37 let40))
(define-fun let238 () Bool (= (mod (- let123 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (and let238 let236 let234 let232 let230 let228))
(define-fun let240 () Bool (and let239 let226))
(define-fun let241 () Bool (=> let240 let43))
(define-fun let242 () Bool (not let241))
(define-fun let123!p () (Poly Int) (PConst c_n2))
(define-fun let37!p () (Poly Int) (PConst 1))
(define-fun let40!p () (Poly Int) (PConst 0))
(define-fun let237!p () (Poly Int) (PAdd (PMul (PConst sel_1) let37!p) (PMul (PSub (PConst 1) (PConst sel_1)) let40!p)))
(define-fun let179!p () (Poly Int) (PConst a_n6))
(define-fun let235!p () (Poly Int) (PAdd (PMul (PConst sel_2) let37!p) (PMul (PSub (PConst 1) (PConst sel_2)) let40!p)))
(define-fun let133!p () (Poly Int) (PConst b_n4))
(define-fun let233!p () (Poly Int) (PAdd (PMul (PConst sel_3) let37!p) (PMul (PSub (PConst 1) (PConst sel_3)) let40!p)))
(define-fun let83!p () (Poly Int) (PConst f_n5))
(define-fun let231!p () (Poly Int) (PAdd (PMul (PConst sel_4) let37!p) (PMul (PSub (PConst 1) (PConst sel_4)) let40!p)))
(define-fun let48!p () (Poly Int) (PConst d_n1))
(define-fun let229!p () (Poly Int) (PAdd (PMul (PConst sel_5) let37!p) (PMul (PSub (PConst 1) (PConst sel_5)) let40!p)))
(define-fun let60!p () (Poly Int) (PConst e_n0))
(define-fun let227!p () (Poly Int) (PAdd (PMul (PConst sel_6) let37!p) (PMul (PSub (PConst 1) (PConst sel_6)) let40!p)))
(define-fun let54!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let61!p () (Poly Int) (PMul let60!p let54!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let37!p))
(define-fun let150!p () (Poly Int) (PMul let123!p let54!p))
(define-fun let216!p () (Poly Int) (PAdd let150!p let37!p))
(define-fun let224!p () (Poly Int) (PMul let62!p let216!p))
(define-fun let98!p () (Poly Int) (PConst mul_n7))
(define-fun let163!p () (Poly Int) (PMul let48!p let54!p))
(define-fun let221!p () (Poly Int) (PAdd let163!p let179!p))
(define-fun let222!p () (Poly Int) (PMul let133!p let221!p))
(define-fun let49!p () (Poly Int) (PConst mul_n8))
(define-fun let217!p () (Poly Int) (PMul let179!p let54!p))
(define-fun let218!p () (Poly Int) (PAdd let217!p let37!p))
(define-fun let219!p () (Poly Int) (PMul let218!p let216!p))
(define-fun let213!p () (Poly Int) (PConst mul_n9))
(define-fun let168!p () (Poly Int) (PMul let49!p let54!p))
(define-fun let212!p () (Poly Int) (PAdd (PAdd let168!p let163!p) let37!p))
(define-fun let214!p () (Poly Int) (PMul let213!p let212!p))
(define-fun let137!p () (Poly Int) (PConst mul_n10))
(define-fun let75!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let208!p () (Poly Int) (PMul let137!p let75!p))
(define-fun let74!p () (Poly Int) (PConst 2))
(define-fun let209!p () (Poly Int) (PAdd let208!p let74!p))
(define-fun let210!p () (Poly Int) (PMul let209!p let98!p))
(define-fun let129!p () (Poly Int) (PConst mul_n11))
(define-fun let205!p () (Poly Int) (PConst is_zero_inv_n12))
(define-fun let112!p () (Poly Int) (PMul let60!p let75!p))
(define-fun let111!p () (Poly Int) (PMul let98!p let75!p))
(define-fun let80!p () (Poly Int) (PConst 3))
(define-fun let202!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let112!p let137!p) let111!p) let129!p) let80!p))
(define-fun let206!p () (Poly Int) (PMul let205!p let202!p))
(define-fun let55!p () (Poly Int) (PConst is_zero_n13))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let37!p))
(define-fun let203!p () (Poly Int) (PMul let55!p let202!p))
(define-fun let198!p () (Poly Int) (PMul let133!p let54!p))
(define-fun let199!p () (Poly Int) (PAdd (PAdd let61!p let198!p) let37!p))
(define-fun let200!p () (Poly Int) (PMul let83!p let199!p))
(define-fun let131!p () (Poly Int) (PConst mul_n14))
(define-fun let195!p () (Poly Int) (PAdd let133!p let131!p))
(define-fun let194!p () (Poly Int) (PAdd (PAdd let168!p let83!p) let163!p))
(define-fun let196!p () (Poly Int) (PMul let195!p let194!p))
(define-fun let166!p () (Poly Int) (PConst mul_n15))
(define-fun let191!p () (Poly Int) (PAdd let163!p let37!p))
(define-fun let167!p () (Poly Int) (PMul let166!p let54!p))
(define-fun let174!p () (Poly Int) (PAdd (PAdd (PAdd let168!p let163!p) let167!p) let37!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let174!p))
(define-fun let188!p () (Poly Int) (PConst mul_n16))
(define-fun let189!p () (Poly Int) (PMul let188!p let55!p))
(define-fun let128!p () (Poly Int) (PConst mul_n17))
(define-fun let185!p () (Poly Int) (PConst is_zero_inv_n18))
(define-fun let130!p () (Poly Int) (PMul let129!p let54!p))
(define-fun let182!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let123!p let98!p) let128!p) let163!p) let130!p) let74!p))
(define-fun let186!p () (Poly Int) (PMul let185!p let182!p))
(define-fun let102!p () (Poly Int) (PConst is_zero_n19))
(define-fun let103!p () (Poly Int) (PMul let102!p let54!p))
(define-fun let159!p () (Poly Int) (PAdd let103!p let37!p))
(define-fun let183!p () (Poly Int) (PMul let102!p let182!p))
(define-fun let178!p () (Poly Int) (PAdd (PAdd (PAdd let168!p let167!p) let133!p) let163!p))
(define-fun let180!p () (Poly Int) (PMul let179!p let178!p))
(define-fun let164!p () (Poly Int) (PConst mul_n20))
(define-fun let175!p () (Poly Int) (PAdd (PAdd (PAdd let49!p let166!p) let164!p) let48!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let174!p))
(define-fun let81!p () (Poly Int) (PConst mul_n21))
(define-fun let170!p () (Poly Int) (PMul let128!p let54!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let37!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let54!p))
(define-fun let169!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let168!p let167!p) let165!p) let163!p) let37!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let169!p))
(define-fun let147!p () (Poly Int) (PConst mul_n22))
(define-fun let138!p () (Poly Int) (PMul let137!p let54!p))
(define-fun let160!p () (Poly Int) (PAdd let138!p let37!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let159!p))
(define-fun let135!p () (Poly Int) (PConst mul_n23))
(define-fun let156!p () (Poly Int) (PConst is_zero_inv_n24))
(define-fun let149!p () (Poly Int) (PMul let135!p let54!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let54!p))
(define-fun let151!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let150!p let149!p) let133!p) let131!p) let148!p) let80!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let151!p))
(define-fun let127!p () (Poly Int) (PConst is_zero_n25))
(define-fun let154!p () (Poly Int) (PMul let127!p let54!p))
(define-fun let155!p () (Poly Int) (PAdd let154!p let37!p))
(define-fun let152!p () (Poly Int) (PMul let127!p let151!p))
(define-fun let144!p () (Poly Int) (PConst is_zero_inv_n26))
(define-fun let136!p () (Poly Int) (PMul let135!p let74!p))
(define-fun let134!p () (Poly Int) (PMul let133!p let75!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let54!p))
(define-fun let126!p () (Poly Int) (PConst 5))
(define-fun let139!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let138!p) let136!p) let98!p) let134!p) let132!p) let130!p) let128!p) let81!p) let127!p) let103!p) let126!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let139!p))
(define-fun let92!p () (Poly Int) (PConst is_zero_n27))
(define-fun let142!p () (Poly Int) (PMul let92!p let54!p))
(define-fun let143!p () (Poly Int) (PAdd let142!p let37!p))
(define-fun let140!p () (Poly Int) (PMul let92!p let139!p))
(define-fun let122!p () (Poly Int) (PAdd let103!p let92!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let122!p))
(define-fun let94!p () (Poly Int) (PConst mul_n28))
(define-fun let99!p () (Poly Int) (PMul let98!p let74!p))
(define-fun let120!p () (Poly Int) (PMul let99!p let92!p))
(define-fun let100!p () (Poly Int) (PConst mul_n29))
(define-fun let117!p () (Poly Int) (PConst is_zero_inv_n30))
(define-fun let110!p () (Poly Int) (PConst 4))
(define-fun let113!p () (Poly Int) (PAdd (PAdd (PAdd let112!p let81!p) let111!p) let110!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let113!p))
(define-fun let96!p () (Poly Int) (PConst is_zero_n31))
(define-fun let97!p () (Poly Int) (PMul let96!p let54!p))
(define-fun let116!p () (Poly Int) (PAdd let97!p let37!p))
(define-fun let114!p () (Poly Int) (PMul let96!p let113!p))
(define-fun let107!p () (Poly Int) (PConst is_zero_inv_n32))
(define-fun let101!p () (Poly Int) (PMul let100!p let75!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let54!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let74!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let103!p let101!p) let99!p) let97!p) let95!p) let93!p) let74!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let104!p))
(define-fun let66!p () (Poly Int) (PConst is_zero_n33))
(define-fun let67!p () (Poly Int) (PMul let66!p let54!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let37!p))
(define-fun let105!p () (Poly Int) (PMul let66!p let104!p))
(define-fun let89!p () (Poly Int) (PConst is_zero_inv_n34))
(define-fun let82!p () (Poly Int) (PMul let81!p let54!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let61!p let83!p) let82!p) let56!p) let80!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let84!p))
(define-fun let69!p () (Poly Int) (PConst is_zero_n35))
(define-fun let87!p () (Poly Int) (PMul let69!p let54!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let37!p))
(define-fun let85!p () (Poly Int) (PMul let69!p let84!p))
(define-fun let76!p () (Poly Int) (PMul let69!p let75!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let74!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let57!p))
(define-fun let70!p () (Poly Int) (PConst mul_n36))
(define-fun let71!p () (Poly Int) (PAdd (PAdd (PAdd let70!p let55!p) let69!p) let54!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let63!p () (Poly Int) (PConst mul_n37))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let44!p () (Poly Int) (PConst mul_n38))
(define-fun let58!p () (Poly Int) (PMul let57!p let48!p))
(define-fun let51!p () (Poly Int) (PConst mul_n39))
(define-fun let50!p () (Poly Int) (PAdd let49!p let48!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let50!p))
(define-fun let45!p () (Poly Int) (PConst mul_n40))
(define-fun let46!p () (Poly Int) (PMul let45!p let44!p))
(define-fun let36!p () (Poly Int) (PConst return_n3))
; native part
(assert (>= return_n3 0)) ; native 0
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n38 0)) ; native 2
(assert (< mul_n38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n40 0)) ; native 4
(assert (< mul_n40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= d_n1 0)) ; native 6
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n8 0)) ; native 8
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n39 0)) ; native 10
(assert (< mul_n39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= is_zero_n13 0)) ; native 12
(assert (< is_zero_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= e_n0 0)) ; native 14
(assert (< e_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n37 0)) ; native 16
(assert (< mul_n37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= is_zero_n33 0)) ; native 18
(assert (< is_zero_n33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= is_zero_n35 0)) ; native 20
(assert (< is_zero_n35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n36 0)) ; native 22
(assert (< mul_n36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n21 0)) ; native 24
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= f_n5 0)) ; native 26
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= is_zero_inv_n34 0)) ; native 28
(assert (< is_zero_inv_n34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= is_zero_n27 0)) ; native 30
(assert (< is_zero_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n28 0)) ; native 32
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= is_zero_n31 0)) ; native 34
(assert (< is_zero_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n7 0)) ; native 36
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n29 0)) ; native 38
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= is_zero_n19 0)) ; native 40
(assert (< is_zero_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= is_zero_inv_n32 0)) ; native 42
(assert (< is_zero_inv_n32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= is_zero_inv_n30 0)) ; native 44
(assert (< is_zero_inv_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= c_n2 0)) ; native 46
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= is_zero_n25 0)) ; native 48
(assert (< is_zero_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n17 0)) ; native 50
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n11 0)) ; native 52
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n14 0)) ; native 54
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_n4 0)) ; native 56
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n23 0)) ; native 58
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n10 0)) ; native 60
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= is_zero_inv_n26 0)) ; native 62
(assert (< is_zero_inv_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= mul_n22 0)) ; native 64
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= is_zero_inv_n24 0)) ; native 66
(assert (< is_zero_inv_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n20 0)) ; native 68
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= mul_n15 0)) ; native 70
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_n6 0)) ; native 72
(assert (< a_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= is_zero_inv_n18 0)) ; native 74
(assert (< is_zero_inv_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n16 0)) ; native 76
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= is_zero_inv_n12 0)) ; native 78
(assert (< is_zero_inv_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n9 0)) ; native 80
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert let238) ; native 82
(assert let236) ; native 83
(assert let234) ; native 84
(assert let232) ; native 85
(assert let230) ; native 86
(assert let228) ; native 87
(assert let225) ; native 88
(assert let223) ; native 89
(assert let220) ; native 90
(assert let215) ; native 91
(assert let211) ; native 92
(assert let207) ; native 93
(assert let204) ; native 94
(assert let201) ; native 95
(assert let197) ; native 96
(assert let193) ; native 97
(assert let190) ; native 98
(assert let187) ; native 99
(assert let184) ; native 100
(assert let181) ; native 101
(assert let177) ; native 102
(assert let173) ; native 103
(assert let162) ; native 104
(assert let158) ; native 105
(assert let153) ; native 106
(assert let146) ; native 107
(assert let141) ; native 108
(assert let125) ; native 109
(assert let121) ; native 110
(assert let119) ; native 111
(assert let115) ; native 112
(assert let109) ; native 113
(assert let106) ; native 114
(assert let91) ; native 115
(assert let86) ; native 116
(assert let79) ; native 117
(assert let73) ; native 118
(assert let65) ; native 119
(assert let59) ; native 120
(assert let53) ; native 121
(assert let47) ; native 122
(assert (not let43)) ; native 123
; selector definitions
(assert (= sel_1 (ite let4 1 0))) ; def sel_1
(assert (= sel_2 (ite let9 1 0))) ; def sel_2
(assert (= sel_3 (ite let10 1 0))) ; def sel_3
(assert (= sel_4 (ite let15 1 0))) ; def sel_4
(assert (= sel_5 (ite let8 1 0))) ; def sel_5
(assert (= sel_6 (ite let0 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let123!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let179!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let133!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let83!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let48!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let60!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let224!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let222!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let219!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let214!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let210!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let206!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let203!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let200!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let196!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let192!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let189!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let186!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let183!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let180!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let176!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let172!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let161!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let157!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let152!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let145!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let140!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let124!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let120!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let118!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let114!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let108!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let105!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let90!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let85!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let78!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let72!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let64!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let58!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let52!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let46!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
