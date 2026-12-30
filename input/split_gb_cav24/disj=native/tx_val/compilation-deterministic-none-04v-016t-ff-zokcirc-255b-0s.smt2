; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-04v-016t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 60/60/60/60 disj 0/0/0/0 neg 1/1/1/1 other 128/0/128/0; selectors 0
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
(declare-fun return_n2_alt () Int)
(declare-fun mul_n24_alt () Int)
(declare-fun mul_n31_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun mul_n30_alt () Int)
(declare-fun mul_n5_alt () Int)
(declare-fun mul_n29_alt () Int)
(declare-fun b_n3_alt () Int)
(declare-fun mul_n25_alt () Int)
(declare-fun mul_n28_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun mul_n27_alt () Int)
(declare-fun mul_n26_alt () Int)
(declare-fun a_n4_alt () Int)
(declare-fun d_n0_alt () Int)
(declare-fun c_n1_alt () Int)
(declare-fun mul_n23_alt () Int)
(declare-fun mul_n21_alt () Int)
(declare-fun mul_n22_alt () Int)
(declare-fun mul_n20_alt () Int)
(declare-fun mul_n19_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun mul_n18_alt () Int)
(declare-fun mul_n10_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun mul_n11_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun mul_n6_alt () Int)
(declare-fun return_n2 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n31 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n30 () Int)
(declare-fun mul_n5 () Int)
(declare-fun mul_n29 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n25 () Int)
(declare-fun mul_n28 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n27 () Int)
(declare-fun mul_n26 () Int)
(declare-fun a_n4 () Int)
(declare-fun d_n0 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n19 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n18 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n6 () Int)
(define-fun let0 () Int return_n2_alt)
(define-fun let1 () Int 1)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int mul_n24_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int (+ let4 let1))
(define-fun let6 () Int mul_n31_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int mul_n17_alt)
(define-fun let10 () Int (* let9 let2))
(define-fun let11 () Int (+ let10 let1))
(define-fun let12 () Int mul_n30_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int mul_n5_alt)
(define-fun let16 () Int mul_n29_alt)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Bool (= (mod (- let17 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int b_n3_alt)
(define-fun let20 () Int (* let19 let2))
(define-fun let21 () Int mul_n25_alt)
(define-fun let22 () Int (+ let21 let20 let1))
(define-fun let23 () Int mul_n28_alt)
(define-fun let24 () Int (* let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int mul_n13_alt)
(define-fun let27 () Int (* let26 let2))
(define-fun let28 () Int (+ let27 let1))
(define-fun let29 () Int mul_n27_alt)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Bool (= (mod (- let30 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int mul_n26_alt)
(define-fun let33 () Int (* let32 let9))
(define-fun let34 () Bool (= (mod (- let33 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int a_n4_alt)
(define-fun let36 () Int d_n0_alt)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Bool (= (mod (- let37 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int 2)
(define-fun let40 () Int (* let19 let39))
(define-fun let41 () Int (+ let40 let2))
(define-fun let42 () Int c_n1_alt)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Bool (= (mod (- let43 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (+ let20 let1))
(define-fun let46 () Int mul_n23_alt)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Bool (= (mod (- let47 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int mul_n21_alt)
(define-fun let50 () Int (* let49 let2))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int mul_n22_alt)
(define-fun let53 () Int (* let52 let51))
(define-fun let54 () Bool (= (mod (- let53 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let51 let9))
(define-fun let56 () Bool (= (mod (- let55 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int mul_n20_alt)
(define-fun let58 () Int (* let57 let26))
(define-fun let59 () Bool (= (mod (- let58 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int mul_n19_alt)
(define-fun let61 () Int (* let60 let11))
(define-fun let62 () Bool (= (mod (- let61 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int mul_n12_alt)
(define-fun let64 () Int mul_n18_alt)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Bool (= (mod (- let65 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int mul_n10_alt)
(define-fun let68 () Int (+ let67 let19))
(define-fun let69 () Int (* let68 let68))
(define-fun let70 () Bool (= (mod (- let69 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int mul_n16_alt)
(define-fun let72 () Int (* let71 let35))
(define-fun let73 () Bool (= (mod (- let72 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let15 let2))
(define-fun let75 () Int (+ let74 let1))
(define-fun let76 () Int mul_n15_alt)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Bool (= (mod (- let77 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int mul_n9_alt)
(define-fun let80 () Int mul_n14_alt)
(define-fun let81 () Int (* let80 let79))
(define-fun let82 () Bool (= (mod (- let81 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let36 let68))
(define-fun let84 () Bool (= (mod (- let83 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let67 let2))
(define-fun let86 () Int (+ let85 let20 let1))
(define-fun let87 () Int (* let86 let63))
(define-fun let88 () Bool (= (mod (- let87 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let42 let2))
(define-fun let90 () Int (+ let89 let1))
(define-fun let91 () Int mul_n11_alt)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Bool (= (mod (- let92 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let79 let2))
(define-fun let95 () Int (+ let94 let1))
(define-fun let96 () Int (* let86 let95))
(define-fun let97 () Bool (= (mod (- let96 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (+ let74 let20 let1))
(define-fun let99 () Int (* let35 let98))
(define-fun let100 () Bool (= (mod (- let99 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int mul_n8_alt)
(define-fun let102 () Int (* let101 let75))
(define-fun let103 () Bool (= (mod (- let102 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int mul_n7_alt)
(define-fun let105 () Int (* let104 let45))
(define-fun let106 () Bool (= (mod (- let105 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int mul_n6_alt)
(define-fun let108 () Int (* let107 let35))
(define-fun let109 () Bool (= (mod (- let108 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let19 let42))
(define-fun let111 () Bool (= (mod (- let110 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let42 let19))
(define-fun let113 () Bool (= (mod (- let112 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let111 let109 let106 let103 let100 let97 let93 let88 let84 let82 let78 let73 let70 let66 let62 let59 let56 let54 let48 let44 let38 let34 let31 let25 let18 let14 let8))
(define-fun let115 () Int return_n2)
(define-fun let116 () Int mul_n24)
(define-fun let117 () Int (* let116 let2))
(define-fun let118 () Int (+ let117 let1))
(define-fun let119 () Int mul_n31)
(define-fun let120 () Int (* let119 let118))
(define-fun let121 () Bool (= (mod (- let120 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int mul_n17)
(define-fun let123 () Int (* let122 let2))
(define-fun let124 () Int (+ let123 let1))
(define-fun let125 () Int mul_n30)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Bool (= (mod (- let126 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int mul_n5)
(define-fun let129 () Int mul_n29)
(define-fun let130 () Int (* let129 let128))
(define-fun let131 () Bool (= (mod (- let130 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int b_n3)
(define-fun let133 () Int (* let132 let2))
(define-fun let134 () Int mul_n25)
(define-fun let135 () Int (+ let134 let133 let1))
(define-fun let136 () Int mul_n28)
(define-fun let137 () Int (* let136 let135))
(define-fun let138 () Bool (= (mod (- let137 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int mul_n13)
(define-fun let140 () Int (* let139 let2))
(define-fun let141 () Int (+ let140 let1))
(define-fun let142 () Int mul_n27)
(define-fun let143 () Int (* let142 let141))
(define-fun let144 () Bool (= (mod (- let143 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int mul_n26)
(define-fun let146 () Int (* let145 let122))
(define-fun let147 () Bool (= (mod (- let146 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int a_n4)
(define-fun let149 () Int d_n0)
(define-fun let150 () Int (* let149 let148))
(define-fun let151 () Bool (= (mod (- let150 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let132 let39))
(define-fun let153 () Int (+ let152 let2))
(define-fun let154 () Int c_n1)
(define-fun let155 () Int (* let154 let153))
(define-fun let156 () Bool (= (mod (- let155 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (+ let133 let1))
(define-fun let158 () Int mul_n23)
(define-fun let159 () Int (* let158 let157))
(define-fun let160 () Bool (= (mod (- let159 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int mul_n21)
(define-fun let162 () Int (* let161 let2))
(define-fun let163 () Int (+ let162 let1))
(define-fun let164 () Int mul_n22)
(define-fun let165 () Int (* let164 let163))
(define-fun let166 () Bool (= (mod (- let165 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let163 let122))
(define-fun let168 () Bool (= (mod (- let167 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int mul_n20)
(define-fun let170 () Int (* let169 let139))
(define-fun let171 () Bool (= (mod (- let170 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int mul_n19)
(define-fun let173 () Int (* let172 let124))
(define-fun let174 () Bool (= (mod (- let173 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int mul_n12)
(define-fun let176 () Int mul_n18)
(define-fun let177 () Int (* let176 let175))
(define-fun let178 () Bool (= (mod (- let177 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int mul_n10)
(define-fun let180 () Int (+ let179 let132))
(define-fun let181 () Int (* let180 let180))
(define-fun let182 () Bool (= (mod (- let181 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int mul_n16)
(define-fun let184 () Int (* let183 let148))
(define-fun let185 () Bool (= (mod (- let184 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let128 let2))
(define-fun let187 () Int (+ let186 let1))
(define-fun let188 () Int mul_n15)
(define-fun let189 () Int (* let188 let187))
(define-fun let190 () Bool (= (mod (- let189 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int mul_n9)
(define-fun let192 () Int mul_n14)
(define-fun let193 () Int (* let192 let191))
(define-fun let194 () Bool (= (mod (- let193 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let149 let180))
(define-fun let196 () Bool (= (mod (- let195 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let179 let2))
(define-fun let198 () Int (+ let197 let133 let1))
(define-fun let199 () Int (* let198 let175))
(define-fun let200 () Bool (= (mod (- let199 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let154 let2))
(define-fun let202 () Int (+ let201 let1))
(define-fun let203 () Int mul_n11)
(define-fun let204 () Int (* let203 let202))
(define-fun let205 () Bool (= (mod (- let204 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let191 let2))
(define-fun let207 () Int (+ let206 let1))
(define-fun let208 () Int (* let198 let207))
(define-fun let209 () Bool (= (mod (- let208 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (+ let186 let133 let1))
(define-fun let211 () Int (* let148 let210))
(define-fun let212 () Bool (= (mod (- let211 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int mul_n8)
(define-fun let214 () Int (* let213 let187))
(define-fun let215 () Bool (= (mod (- let214 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int mul_n7)
(define-fun let217 () Int (* let216 let157))
(define-fun let218 () Bool (= (mod (- let217 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int mul_n6)
(define-fun let220 () Int (* let219 let148))
(define-fun let221 () Bool (= (mod (- let220 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let132 let154))
(define-fun let223 () Bool (= (mod (- let222 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let154 let132))
(define-fun let225 () Bool (= (mod (- let224 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Bool (and let225 let223 let221 let218 let215 let212 let209 let205 let200 let196 let194 let190 let185 let182 let178 let174 let171 let168 let166 let160 let156 let151 let147 let144 let138 let131 let127 let121))
(define-fun let227 () Bool (= (mod (- let115 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Bool (not let227))
(define-fun let229 () Bool (= (mod (- let154 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Bool (= (mod (- let148 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Bool (= (mod (- let132 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Bool (= (mod (- let149 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Bool (and let232 let231 let230 let229))
(define-fun let234 () Bool (and let233 let228 let226 let114))
(define-fun let149!p () (Poly Int) (PConst d_n0))
(define-fun let36!p () (Poly Int) (PConst d_n0_alt))
(define-fun let132!p () (Poly Int) (PConst b_n3))
(define-fun let19!p () (Poly Int) (PConst b_n3_alt))
(define-fun let148!p () (Poly Int) (PConst a_n4))
(define-fun let35!p () (Poly Int) (PConst a_n4_alt))
(define-fun let154!p () (Poly Int) (PConst c_n1))
(define-fun let42!p () (Poly Int) (PConst c_n1_alt))
(define-fun let115!p () (Poly Int) (PConst return_n2))
(define-fun let0!p () (Poly Int) (PConst return_n2_alt))
(define-fun let224!p () (Poly Int) (PMul let154!p let132!p))
(define-fun let128!p () (Poly Int) (PConst mul_n5))
(define-fun let222!p () (Poly Int) (PMul let132!p let154!p))
(define-fun let219!p () (Poly Int) (PConst mul_n6))
(define-fun let220!p () (Poly Int) (PMul let219!p let148!p))
(define-fun let216!p () (Poly Int) (PConst mul_n7))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let133!p () (Poly Int) (PMul let132!p let2!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let157!p () (Poly Int) (PAdd let133!p let1!p))
(define-fun let217!p () (Poly Int) (PMul let216!p let157!p))
(define-fun let213!p () (Poly Int) (PConst mul_n8))
(define-fun let186!p () (Poly Int) (PMul let128!p let2!p))
(define-fun let187!p () (Poly Int) (PAdd let186!p let1!p))
(define-fun let214!p () (Poly Int) (PMul let213!p let187!p))
(define-fun let191!p () (Poly Int) (PConst mul_n9))
(define-fun let210!p () (Poly Int) (PAdd (PAdd let186!p let133!p) let1!p))
(define-fun let211!p () (Poly Int) (PMul let148!p let210!p))
(define-fun let179!p () (Poly Int) (PConst mul_n10))
(define-fun let197!p () (Poly Int) (PMul let179!p let2!p))
(define-fun let198!p () (Poly Int) (PAdd (PAdd let197!p let133!p) let1!p))
(define-fun let206!p () (Poly Int) (PMul let191!p let2!p))
(define-fun let207!p () (Poly Int) (PAdd let206!p let1!p))
(define-fun let208!p () (Poly Int) (PMul let198!p let207!p))
(define-fun let203!p () (Poly Int) (PConst mul_n11))
(define-fun let201!p () (Poly Int) (PMul let154!p let2!p))
(define-fun let202!p () (Poly Int) (PAdd let201!p let1!p))
(define-fun let204!p () (Poly Int) (PMul let203!p let202!p))
(define-fun let175!p () (Poly Int) (PConst mul_n12))
(define-fun let199!p () (Poly Int) (PMul let198!p let175!p))
(define-fun let139!p () (Poly Int) (PConst mul_n13))
(define-fun let180!p () (Poly Int) (PAdd let179!p let132!p))
(define-fun let195!p () (Poly Int) (PMul let149!p let180!p))
(define-fun let192!p () (Poly Int) (PConst mul_n14))
(define-fun let193!p () (Poly Int) (PMul let192!p let191!p))
(define-fun let188!p () (Poly Int) (PConst mul_n15))
(define-fun let189!p () (Poly Int) (PMul let188!p let187!p))
(define-fun let183!p () (Poly Int) (PConst mul_n16))
(define-fun let184!p () (Poly Int) (PMul let183!p let148!p))
(define-fun let122!p () (Poly Int) (PConst mul_n17))
(define-fun let181!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let176!p () (Poly Int) (PConst mul_n18))
(define-fun let177!p () (Poly Int) (PMul let176!p let175!p))
(define-fun let172!p () (Poly Int) (PConst mul_n19))
(define-fun let123!p () (Poly Int) (PMul let122!p let2!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let1!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let124!p))
(define-fun let169!p () (Poly Int) (PConst mul_n20))
(define-fun let170!p () (Poly Int) (PMul let169!p let139!p))
(define-fun let161!p () (Poly Int) (PConst mul_n21))
(define-fun let162!p () (Poly Int) (PMul let161!p let2!p))
(define-fun let163!p () (Poly Int) (PAdd let162!p let1!p))
(define-fun let167!p () (Poly Int) (PMul let163!p let122!p))
(define-fun let164!p () (Poly Int) (PConst mul_n22))
(define-fun let165!p () (Poly Int) (PMul let164!p let163!p))
(define-fun let158!p () (Poly Int) (PConst mul_n23))
(define-fun let159!p () (Poly Int) (PMul let158!p let157!p))
(define-fun let116!p () (Poly Int) (PConst mul_n24))
(define-fun let39!p () (Poly Int) (PConst 2))
(define-fun let152!p () (Poly Int) (PMul let132!p let39!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let2!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let153!p))
(define-fun let134!p () (Poly Int) (PConst mul_n25))
(define-fun let150!p () (Poly Int) (PMul let149!p let148!p))
(define-fun let145!p () (Poly Int) (PConst mul_n26))
(define-fun let146!p () (Poly Int) (PMul let145!p let122!p))
(define-fun let142!p () (Poly Int) (PConst mul_n27))
(define-fun let140!p () (Poly Int) (PMul let139!p let2!p))
(define-fun let141!p () (Poly Int) (PAdd let140!p let1!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let141!p))
(define-fun let136!p () (Poly Int) (PConst mul_n28))
(define-fun let135!p () (Poly Int) (PAdd (PAdd let134!p let133!p) let1!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let135!p))
(define-fun let129!p () (Poly Int) (PConst mul_n29))
(define-fun let130!p () (Poly Int) (PMul let129!p let128!p))
(define-fun let125!p () (Poly Int) (PConst mul_n30))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let119!p () (Poly Int) (PConst mul_n31))
(define-fun let117!p () (Poly Int) (PMul let116!p let2!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let1!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let118!p))
(define-fun let112!p () (Poly Int) (PMul let42!p let19!p))
(define-fun let15!p () (Poly Int) (PConst mul_n5_alt))
(define-fun let110!p () (Poly Int) (PMul let19!p let42!p))
(define-fun let107!p () (Poly Int) (PConst mul_n6_alt))
(define-fun let108!p () (Poly Int) (PMul let107!p let35!p))
(define-fun let104!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let20!p () (Poly Int) (PMul let19!p let2!p))
(define-fun let45!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let45!p))
(define-fun let101!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let74!p () (Poly Int) (PMul let15!p let2!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let1!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let75!p))
(define-fun let79!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let98!p () (Poly Int) (PAdd (PAdd let74!p let20!p) let1!p))
(define-fun let99!p () (Poly Int) (PMul let35!p let98!p))
(define-fun let67!p () (Poly Int) (PConst mul_n10_alt))
(define-fun let85!p () (Poly Int) (PMul let67!p let2!p))
(define-fun let86!p () (Poly Int) (PAdd (PAdd let85!p let20!p) let1!p))
(define-fun let94!p () (Poly Int) (PMul let79!p let2!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let1!p))
(define-fun let96!p () (Poly Int) (PMul let86!p let95!p))
(define-fun let91!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let89!p () (Poly Int) (PMul let42!p let2!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let1!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let63!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let87!p () (Poly Int) (PMul let86!p let63!p))
(define-fun let26!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let68!p () (Poly Int) (PAdd let67!p let19!p))
(define-fun let83!p () (Poly Int) (PMul let36!p let68!p))
(define-fun let80!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let81!p () (Poly Int) (PMul let80!p let79!p))
(define-fun let76!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let71!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let72!p () (Poly Int) (PMul let71!p let35!p))
(define-fun let9!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let69!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let64!p () (Poly Int) (PConst mul_n18_alt))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let60!p () (Poly Int) (PConst mul_n19_alt))
(define-fun let10!p () (Poly Int) (PMul let9!p let2!p))
(define-fun let11!p () (Poly Int) (PAdd let10!p let1!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let11!p))
(define-fun let57!p () (Poly Int) (PConst mul_n20_alt))
(define-fun let58!p () (Poly Int) (PMul let57!p let26!p))
(define-fun let49!p () (Poly Int) (PConst mul_n21_alt))
(define-fun let50!p () (Poly Int) (PMul let49!p let2!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let55!p () (Poly Int) (PMul let51!p let9!p))
(define-fun let52!p () (Poly Int) (PConst mul_n22_alt))
(define-fun let53!p () (Poly Int) (PMul let52!p let51!p))
(define-fun let46!p () (Poly Int) (PConst mul_n23_alt))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let3!p () (Poly Int) (PConst mul_n24_alt))
(define-fun let40!p () (Poly Int) (PMul let19!p let39!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let2!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let21!p () (Poly Int) (PConst mul_n25_alt))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let32!p () (Poly Int) (PConst mul_n26_alt))
(define-fun let33!p () (Poly Int) (PMul let32!p let9!p))
(define-fun let29!p () (Poly Int) (PConst mul_n27_alt))
(define-fun let27!p () (Poly Int) (PMul let26!p let2!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let23!p () (Poly Int) (PConst mul_n28_alt))
(define-fun let22!p () (Poly Int) (PAdd (PAdd let21!p let20!p) let1!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let22!p))
(define-fun let16!p () (Poly Int) (PConst mul_n29_alt))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let12!p () (Poly Int) (PConst mul_n30_alt))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let6!p () (Poly Int) (PConst mul_n31_alt))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let5!p () (Poly Int) (PAdd let4!p let1!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
; native part
(assert (>= return_n2_alt 0)) ; native 0
(assert (< return_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n24_alt 0)) ; native 2
(assert (< mul_n24_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n31_alt 0)) ; native 4
(assert (< mul_n31_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n17_alt 0)) ; native 6
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n30_alt 0)) ; native 8
(assert (< mul_n30_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n5_alt 0)) ; native 10
(assert (< mul_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n29_alt 0)) ; native 12
(assert (< mul_n29_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_n3_alt 0)) ; native 14
(assert (< b_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n25_alt 0)) ; native 16
(assert (< mul_n25_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n28_alt 0)) ; native 18
(assert (< mul_n28_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n13_alt 0)) ; native 20
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n27_alt 0)) ; native 22
(assert (< mul_n27_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n26_alt 0)) ; native 24
(assert (< mul_n26_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_n4_alt 0)) ; native 26
(assert (< a_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= d_n0_alt 0)) ; native 28
(assert (< d_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n1_alt 0)) ; native 30
(assert (< c_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n23_alt 0)) ; native 32
(assert (< mul_n23_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n21_alt 0)) ; native 34
(assert (< mul_n21_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n22_alt 0)) ; native 36
(assert (< mul_n22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n20_alt 0)) ; native 38
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n19_alt 0)) ; native 40
(assert (< mul_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n12_alt 0)) ; native 42
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n18_alt 0)) ; native 44
(assert (< mul_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n10_alt 0)) ; native 46
(assert (< mul_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n16_alt 0)) ; native 48
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n15_alt 0)) ; native 50
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n9_alt 0)) ; native 52
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n14_alt 0)) ; native 54
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n11_alt 0)) ; native 56
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n8_alt 0)) ; native 58
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n7_alt 0)) ; native 60
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n6_alt 0)) ; native 62
(assert (< mul_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= return_n2 0)) ; native 64
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n24 0)) ; native 66
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n31 0)) ; native 68
(assert (< mul_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= mul_n17 0)) ; native 70
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n30 0)) ; native 72
(assert (< mul_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= mul_n5 0)) ; native 74
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n29 0)) ; native 76
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_n3 0)) ; native 78
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n25 0)) ; native 80
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= mul_n28 0)) ; native 82
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= mul_n13 0)) ; native 84
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= mul_n27 0)) ; native 86
(assert (< mul_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n26 0)) ; native 88
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_n4 0)) ; native 90
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= d_n0 0)) ; native 92
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= c_n1 0)) ; native 94
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= mul_n23 0)) ; native 96
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= mul_n21 0)) ; native 98
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= mul_n22 0)) ; native 100
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= mul_n20 0)) ; native 102
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= mul_n19 0)) ; native 104
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= mul_n12 0)) ; native 106
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= mul_n18 0)) ; native 108
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= mul_n10 0)) ; native 110
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= mul_n16 0)) ; native 112
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= mul_n15 0)) ; native 114
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= mul_n9 0)) ; native 116
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= mul_n14 0)) ; native 118
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= mul_n11 0)) ; native 120
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= mul_n8 0)) ; native 122
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= mul_n7 0)) ; native 124
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= mul_n6 0)) ; native 126
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert let232) ; native 128
(assert let231) ; native 129
(assert let230) ; native 130
(assert let229) ; native 131
(assert let228) ; native 132
(assert let225) ; native 133
(assert let223) ; native 134
(assert let221) ; native 135
(assert let218) ; native 136
(assert let215) ; native 137
(assert let212) ; native 138
(assert let209) ; native 139
(assert let205) ; native 140
(assert let200) ; native 141
(assert let196) ; native 142
(assert let194) ; native 143
(assert let190) ; native 144
(assert let185) ; native 145
(assert let182) ; native 146
(assert let178) ; native 147
(assert let174) ; native 148
(assert let171) ; native 149
(assert let168) ; native 150
(assert let166) ; native 151
(assert let160) ; native 152
(assert let156) ; native 153
(assert let151) ; native 154
(assert let147) ; native 155
(assert let144) ; native 156
(assert let138) ; native 157
(assert let131) ; native 158
(assert let127) ; native 159
(assert let121) ; native 160
(assert let113) ; native 161
(assert let111) ; native 162
(assert let109) ; native 163
(assert let106) ; native 164
(assert let103) ; native 165
(assert let100) ; native 166
(assert let97) ; native 167
(assert let93) ; native 168
(assert let88) ; native 169
(assert let84) ; native 170
(assert let82) ; native 171
(assert let78) ; native 172
(assert let73) ; native 173
(assert let70) ; native 174
(assert let66) ; native 175
(assert let62) ; native 176
(assert let59) ; native 177
(assert let56) ; native 178
(assert let54) ; native 179
(assert let48) ; native 180
(assert let44) ; native 181
(assert let38) ; native 182
(assert let34) ; native 183
(assert let31) ; native 184
(assert let25) ; native 185
(assert let18) ; native 186
(assert let14) ; native 187
(assert let8) ; native 188
; algebraic part
(assert (eqmodP1 let149!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let132!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let148!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let154!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (not (eqmodP1 let115!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 132
(assert (eqmodP1 let224!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let222!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let220!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let217!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let214!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let211!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let208!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let204!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let199!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let195!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let193!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let189!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let184!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let181!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let177!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let173!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let170!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let167!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let165!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let159!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let155!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let150!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let146!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let143!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let137!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let130!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let126!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let120!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let112!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let110!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let108!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let105!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let102!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let99!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let96!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let92!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(assert (eqmodP1 let87!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 169
(assert (eqmodP1 let83!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 170
(assert (eqmodP1 let81!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 171
(assert (eqmodP1 let77!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let72!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let69!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let65!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let61!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let58!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let55!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let53!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let47!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let43!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let37!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let33!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let30!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let24!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let17!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let13!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let7!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(check-sat)
(exit)
