; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-12v-016t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 120/0/120/0; selectors 0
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
(declare-fun return_n9_alt () Int)
(declare-fun is_zero_n24_alt () Int)
(declare-fun mul_n29_alt () Int)
(declare-fun mul_n25_alt () Int)
(declare-fun mul_n28_alt () Int)
(declare-fun is_zero_n27_alt () Int)
(declare-fun j_n5_alt () Int)
(declare-fun d_n6_alt () Int)
(declare-fun l_n1_alt () Int)
(declare-fun a_n12_alt () Int)
(declare-fun g_n0_alt () Int)
(declare-fun is_zero_inv_n26_alt () Int)
(declare-fun e_n4_alt () Int)
(declare-fun b_n10_alt () Int)
(declare-fun is_zero_n19_alt () Int)
(declare-fun mul_n22_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun f_n2_alt () Int)
(declare-fun mul_n20_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun is_zero_inv_n23_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun mul_n21_alt () Int)
(declare-fun k_n3_alt () Int)
(declare-fun i_n7_alt () Int)
(declare-fun h_n11_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun is_zero_inv_n18_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun c_n8_alt () Int)
(declare-fun return_n9 () Int)
(declare-fun is_zero_n24 () Int)
(declare-fun mul_n29 () Int)
(declare-fun mul_n25 () Int)
(declare-fun mul_n28 () Int)
(declare-fun is_zero_n27 () Int)
(declare-fun j_n5 () Int)
(declare-fun d_n6 () Int)
(declare-fun l_n1 () Int)
(declare-fun a_n12 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n26 () Int)
(declare-fun e_n4 () Int)
(declare-fun b_n10 () Int)
(declare-fun is_zero_n19 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n2 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n13 () Int)
(declare-fun is_zero_inv_n23 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n21 () Int)
(declare-fun k_n3 () Int)
(declare-fun i_n7 () Int)
(declare-fun h_n11 () Int)
(declare-fun mul_n17 () Int)
(declare-fun is_zero_inv_n18 () Int)
(declare-fun mul_n14 () Int)
(declare-fun c_n8 () Int)
(define-fun let0 () Int return_n9_alt)
(define-fun let1 () Int is_zero_n24_alt)
(define-fun let2 () Int mul_n29_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Bool (= (mod (- let3 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let5 () Int 1)
(define-fun let6 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let7 () Int mul_n25_alt)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int (+ let8 let5))
(define-fun let10 () Int mul_n28_alt)
(define-fun let11 () Int (* let10 let6))
(define-fun let12 () Int (+ let11 let5))
(define-fun let13 () Int (* let12 let9))
(define-fun let14 () Bool (= (mod (- let13 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int is_zero_n27_alt)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int (+ let16 let5))
(define-fun let18 () Int j_n5_alt)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int 0)
(define-fun let22 () Int 5)
(define-fun let23 () Int d_n6_alt)
(define-fun let24 () Int (* let23 let6))
(define-fun let25 () Int l_n1_alt)
(define-fun let26 () Int (* let25 let6))
(define-fun let27 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let28 () Int a_n12_alt)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int g_n0_alt)
(define-fun let31 () Int (* let30 let6))
(define-fun let32 () Int (+ let31 let29 let26 let24 let22))
(define-fun let33 () Int (* let15 let32))
(define-fun let34 () Bool (= (mod (- let33 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int is_zero_inv_n26_alt)
(define-fun let36 () Int (* let35 let32))
(define-fun let37 () Bool (= (mod (- let36 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int e_n4_alt)
(define-fun let39 () Int (* let38 let6))
(define-fun let40 () Int (+ let39 let5))
(define-fun let41 () Int b_n10_alt)
(define-fun let42 () Int (* let41 let6))
(define-fun let43 () Int (+ let42 let5))
(define-fun let44 () Int (* let43 let40))
(define-fun let45 () Bool (= (mod (- let44 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int 6)
(define-fun let47 () Int is_zero_n19_alt)
(define-fun let48 () Int (* let47 let6))
(define-fun let49 () Int mul_n22_alt)
(define-fun let50 () Int (* let49 let6))
(define-fun let51 () Int mul_n15_alt)
(define-fun let52 () Int (* let51 let6))
(define-fun let53 () Int f_n2_alt)
(define-fun let54 () Int (* let53 let27))
(define-fun let55 () Int mul_n20_alt)
(define-fun let56 () Int (* let55 let27))
(define-fun let57 () Int mul_n13_alt)
(define-fun let58 () Int (* let57 let27))
(define-fun let59 () Int (+ let58 let56 let39 let54 let52 let50 let48 let46))
(define-fun let60 () Int (* let1 let59))
(define-fun let61 () Bool (= (mod (- let60 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let1 let6))
(define-fun let63 () Int (+ let62 let5))
(define-fun let64 () Int is_zero_inv_n23_alt)
(define-fun let65 () Int (* let64 let59))
(define-fun let66 () Bool (= (mod (- let65 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int mul_n16_alt)
(define-fun let68 () Int (* let67 let6))
(define-fun let69 () Int (+ let68 let5))
(define-fun let70 () Int mul_n21_alt)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Bool (= (mod (- let71 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int k_n3_alt)
(define-fun let74 () Int (* let73 let41))
(define-fun let75 () Bool (= (mod (- let74 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int i_n7_alt)
(define-fun let77 () Int (* let53 let6))
(define-fun let78 () Int (* let57 let6))
(define-fun let79 () Int (+ let78 let77 let76))
(define-fun let80 () Int (* let47 let79))
(define-fun let81 () Bool (= (mod (- let80 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int 2)
(define-fun let83 () Int h_n11_alt)
(define-fun let84 () Int mul_n17_alt)
(define-fun let85 () Int (* let76 let6))
(define-fun let86 () Int (+ let53 let85 let84 let26 let83 let82))
(define-fun let87 () Int (* let47 let86))
(define-fun let88 () Bool (= (mod (- let87 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (+ let48 let5))
(define-fun let90 () Int is_zero_inv_n18_alt)
(define-fun let91 () Int (* let90 let86))
(define-fun let92 () Bool (= (mod (- let91 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let18 let6))
(define-fun let94 () Int (+ let93 let5))
(define-fun let95 () Int (* let94 let67))
(define-fun let96 () Bool (= (mod (- let95 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (+ let31 let5))
(define-fun let98 () Int (* let73 let97))
(define-fun let99 () Bool (= (mod (- let98 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (+ let78 let77 let5))
(define-fun let101 () Int mul_n14_alt)
(define-fun let102 () Int (* let101 let100))
(define-fun let103 () Bool (= (mod (- let102 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let83 let6))
(define-fun let105 () Int (+ let104 let5))
(define-fun let106 () Int (+ let24 let5))
(define-fun let107 () Int (* let106 let105))
(define-fun let108 () Bool (= (mod (- let107 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int c_n8_alt)
(define-fun let110 () Int (+ let109 let77))
(define-fun let111 () Int (* let38 let110))
(define-fun let112 () Bool (= (mod (- let111 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Bool (and let112 let108 let103 let99 let96 let92 let88 let81 let75 let72 let66 let61 let45 let37 let34 let20 let14 let4))
(define-fun let114 () Int return_n9)
(define-fun let115 () Int is_zero_n24)
(define-fun let116 () Int mul_n29)
(define-fun let117 () Int (* let116 let115))
(define-fun let118 () Bool (= (mod (- let117 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int mul_n25)
(define-fun let120 () Int (* let119 let6))
(define-fun let121 () Int (+ let120 let5))
(define-fun let122 () Int mul_n28)
(define-fun let123 () Int (* let122 let6))
(define-fun let124 () Int (+ let123 let5))
(define-fun let125 () Int (* let124 let121))
(define-fun let126 () Bool (= (mod (- let125 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int is_zero_n27)
(define-fun let128 () Int (* let127 let6))
(define-fun let129 () Int (+ let128 let5))
(define-fun let130 () Int j_n5)
(define-fun let131 () Int (* let130 let129))
(define-fun let132 () Bool (= (mod (- let131 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int d_n6)
(define-fun let134 () Int (* let133 let6))
(define-fun let135 () Int l_n1)
(define-fun let136 () Int (* let135 let6))
(define-fun let137 () Int a_n12)
(define-fun let138 () Int (* let137 let27))
(define-fun let139 () Int g_n0)
(define-fun let140 () Int (* let139 let6))
(define-fun let141 () Int (+ let140 let138 let136 let134 let22))
(define-fun let142 () Int (* let127 let141))
(define-fun let143 () Bool (= (mod (- let142 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int is_zero_inv_n26)
(define-fun let145 () Int (* let144 let141))
(define-fun let146 () Bool (= (mod (- let145 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int e_n4)
(define-fun let148 () Int (* let147 let6))
(define-fun let149 () Int (+ let148 let5))
(define-fun let150 () Int b_n10)
(define-fun let151 () Int (* let150 let6))
(define-fun let152 () Int (+ let151 let5))
(define-fun let153 () Int (* let152 let149))
(define-fun let154 () Bool (= (mod (- let153 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int is_zero_n19)
(define-fun let156 () Int (* let155 let6))
(define-fun let157 () Int mul_n22)
(define-fun let158 () Int (* let157 let6))
(define-fun let159 () Int mul_n15)
(define-fun let160 () Int (* let159 let6))
(define-fun let161 () Int f_n2)
(define-fun let162 () Int (* let161 let27))
(define-fun let163 () Int mul_n20)
(define-fun let164 () Int (* let163 let27))
(define-fun let165 () Int mul_n13)
(define-fun let166 () Int (* let165 let27))
(define-fun let167 () Int (+ let166 let164 let148 let162 let160 let158 let156 let46))
(define-fun let168 () Int (* let115 let167))
(define-fun let169 () Bool (= (mod (- let168 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let115 let6))
(define-fun let171 () Int (+ let170 let5))
(define-fun let172 () Int is_zero_inv_n23)
(define-fun let173 () Int (* let172 let167))
(define-fun let174 () Bool (= (mod (- let173 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int mul_n16)
(define-fun let176 () Int (* let175 let6))
(define-fun let177 () Int (+ let176 let5))
(define-fun let178 () Int mul_n21)
(define-fun let179 () Int (* let178 let177))
(define-fun let180 () Bool (= (mod (- let179 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int k_n3)
(define-fun let182 () Int (* let181 let150))
(define-fun let183 () Bool (= (mod (- let182 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int i_n7)
(define-fun let185 () Int (* let161 let6))
(define-fun let186 () Int (* let165 let6))
(define-fun let187 () Int (+ let186 let185 let184))
(define-fun let188 () Int (* let155 let187))
(define-fun let189 () Bool (= (mod (- let188 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int h_n11)
(define-fun let191 () Int mul_n17)
(define-fun let192 () Int (* let184 let6))
(define-fun let193 () Int (+ let161 let192 let191 let136 let190 let82))
(define-fun let194 () Int (* let155 let193))
(define-fun let195 () Bool (= (mod (- let194 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (+ let156 let5))
(define-fun let197 () Int is_zero_inv_n18)
(define-fun let198 () Int (* let197 let193))
(define-fun let199 () Bool (= (mod (- let198 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let130 let6))
(define-fun let201 () Int (+ let200 let5))
(define-fun let202 () Int (* let201 let175))
(define-fun let203 () Bool (= (mod (- let202 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (+ let140 let5))
(define-fun let205 () Int (* let181 let204))
(define-fun let206 () Bool (= (mod (- let205 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (+ let186 let185 let5))
(define-fun let208 () Int mul_n14)
(define-fun let209 () Int (* let208 let207))
(define-fun let210 () Bool (= (mod (- let209 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let190 let6))
(define-fun let212 () Int (+ let211 let5))
(define-fun let213 () Int (+ let134 let5))
(define-fun let214 () Int (* let213 let212))
(define-fun let215 () Bool (= (mod (- let214 let208) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int c_n8)
(define-fun let217 () Int (+ let216 let185))
(define-fun let218 () Int (* let147 let217))
(define-fun let219 () Bool (= (mod (- let218 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Bool (and let219 let215 let210 let206 let203 let199 let195 let189 let183 let180 let174 let169 let154 let146 let143 let132 let126 let118))
(define-fun let221 () Bool (= (mod (- let114 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Bool (not let221))
(define-fun let223 () Bool (= (mod (- let139 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Bool (= (mod (- let216 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Bool (= (mod (- let181 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Bool (= (mod (- let135 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Bool (= (mod (- let137 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Bool (= (mod (- let184 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Bool (= (mod (- let130 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Bool (= (mod (- let133 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Bool (= (mod (- let150 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Bool (= (mod (- let147 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Bool (= (mod (- let190 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Bool (= (mod (- let161 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Bool (and let234 let233 let232 let231 let230 let229 let228 let227 let226 let225 let224 let223))
(define-fun let236 () Bool (and let235 let222 let220 let113))
(define-fun let161!p () (Poly Int) (PConst f_n2))
(define-fun let53!p () (Poly Int) (PConst f_n2_alt))
(define-fun let190!p () (Poly Int) (PConst h_n11))
(define-fun let83!p () (Poly Int) (PConst h_n11_alt))
(define-fun let147!p () (Poly Int) (PConst e_n4))
(define-fun let38!p () (Poly Int) (PConst e_n4_alt))
(define-fun let150!p () (Poly Int) (PConst b_n10))
(define-fun let41!p () (Poly Int) (PConst b_n10_alt))
(define-fun let133!p () (Poly Int) (PConst d_n6))
(define-fun let23!p () (Poly Int) (PConst d_n6_alt))
(define-fun let130!p () (Poly Int) (PConst j_n5))
(define-fun let18!p () (Poly Int) (PConst j_n5_alt))
(define-fun let184!p () (Poly Int) (PConst i_n7))
(define-fun let76!p () (Poly Int) (PConst i_n7_alt))
(define-fun let137!p () (Poly Int) (PConst a_n12))
(define-fun let28!p () (Poly Int) (PConst a_n12_alt))
(define-fun let135!p () (Poly Int) (PConst l_n1))
(define-fun let25!p () (Poly Int) (PConst l_n1_alt))
(define-fun let181!p () (Poly Int) (PConst k_n3))
(define-fun let73!p () (Poly Int) (PConst k_n3_alt))
(define-fun let216!p () (Poly Int) (PConst c_n8))
(define-fun let109!p () (Poly Int) (PConst c_n8_alt))
(define-fun let139!p () (Poly Int) (PConst g_n0))
(define-fun let30!p () (Poly Int) (PConst g_n0_alt))
(define-fun let114!p () (Poly Int) (PConst return_n9))
(define-fun let0!p () (Poly Int) (PConst return_n9_alt))
(define-fun let6!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let185!p () (Poly Int) (PMul let161!p let6!p))
(define-fun let217!p () (Poly Int) (PAdd let216!p let185!p))
(define-fun let218!p () (Poly Int) (PMul let147!p let217!p))
(define-fun let165!p () (Poly Int) (PConst mul_n13))
(define-fun let134!p () (Poly Int) (PMul let133!p let6!p))
(define-fun let5!p () (Poly Int) (PConst 1))
(define-fun let213!p () (Poly Int) (PAdd let134!p let5!p))
(define-fun let211!p () (Poly Int) (PMul let190!p let6!p))
(define-fun let212!p () (Poly Int) (PAdd let211!p let5!p))
(define-fun let214!p () (Poly Int) (PMul let213!p let212!p))
(define-fun let208!p () (Poly Int) (PConst mul_n14))
(define-fun let186!p () (Poly Int) (PMul let165!p let6!p))
(define-fun let207!p () (Poly Int) (PAdd (PAdd let186!p let185!p) let5!p))
(define-fun let209!p () (Poly Int) (PMul let208!p let207!p))
(define-fun let159!p () (Poly Int) (PConst mul_n15))
(define-fun let140!p () (Poly Int) (PMul let139!p let6!p))
(define-fun let204!p () (Poly Int) (PAdd let140!p let5!p))
(define-fun let205!p () (Poly Int) (PMul let181!p let204!p))
(define-fun let175!p () (Poly Int) (PConst mul_n16))
(define-fun let200!p () (Poly Int) (PMul let130!p let6!p))
(define-fun let201!p () (Poly Int) (PAdd let200!p let5!p))
(define-fun let202!p () (Poly Int) (PMul let201!p let175!p))
(define-fun let191!p () (Poly Int) (PConst mul_n17))
(define-fun let197!p () (Poly Int) (PConst is_zero_inv_n18))
(define-fun let192!p () (Poly Int) (PMul let184!p let6!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let6!p))
(define-fun let82!p () (Poly Int) (PConst 2))
(define-fun let193!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let161!p let192!p) let191!p) let136!p) let190!p) let82!p))
(define-fun let198!p () (Poly Int) (PMul let197!p let193!p))
(define-fun let155!p () (Poly Int) (PConst is_zero_n19))
(define-fun let156!p () (Poly Int) (PMul let155!p let6!p))
(define-fun let196!p () (Poly Int) (PAdd let156!p let5!p))
(define-fun let194!p () (Poly Int) (PMul let155!p let193!p))
(define-fun let21!p () (Poly Int) (PConst 0))
(define-fun let187!p () (Poly Int) (PAdd (PAdd let186!p let185!p) let184!p))
(define-fun let188!p () (Poly Int) (PMul let155!p let187!p))
(define-fun let163!p () (Poly Int) (PConst mul_n20))
(define-fun let182!p () (Poly Int) (PMul let181!p let150!p))
(define-fun let178!p () (Poly Int) (PConst mul_n21))
(define-fun let176!p () (Poly Int) (PMul let175!p let6!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let5!p))
(define-fun let179!p () (Poly Int) (PMul let178!p let177!p))
(define-fun let157!p () (Poly Int) (PConst mul_n22))
(define-fun let172!p () (Poly Int) (PConst is_zero_inv_n23))
(define-fun let27!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let166!p () (Poly Int) (PMul let165!p let27!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let27!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let6!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let27!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let6!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let6!p))
(define-fun let46!p () (Poly Int) (PConst 6))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let166!p let164!p) let148!p) let162!p) let160!p) let158!p) let156!p) let46!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let167!p))
(define-fun let115!p () (Poly Int) (PConst is_zero_n24))
(define-fun let170!p () (Poly Int) (PMul let115!p let6!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let5!p))
(define-fun let168!p () (Poly Int) (PMul let115!p let167!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let6!p))
(define-fun let152!p () (Poly Int) (PAdd let151!p let5!p))
(define-fun let149!p () (Poly Int) (PAdd let148!p let5!p))
(define-fun let153!p () (Poly Int) (PMul let152!p let149!p))
(define-fun let119!p () (Poly Int) (PConst mul_n25))
(define-fun let144!p () (Poly Int) (PConst is_zero_inv_n26))
(define-fun let138!p () (Poly Int) (PMul let137!p let27!p))
(define-fun let22!p () (Poly Int) (PConst 5))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let140!p let138!p) let136!p) let134!p) let22!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let141!p))
(define-fun let127!p () (Poly Int) (PConst is_zero_n27))
(define-fun let128!p () (Poly Int) (PMul let127!p let6!p))
(define-fun let129!p () (Poly Int) (PAdd let128!p let5!p))
(define-fun let142!p () (Poly Int) (PMul let127!p let141!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let129!p))
(define-fun let122!p () (Poly Int) (PConst mul_n28))
(define-fun let123!p () (Poly Int) (PMul let122!p let6!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let5!p))
(define-fun let120!p () (Poly Int) (PMul let119!p let6!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let5!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let121!p))
(define-fun let116!p () (Poly Int) (PConst mul_n29))
(define-fun let117!p () (Poly Int) (PMul let116!p let115!p))
(define-fun let77!p () (Poly Int) (PMul let53!p let6!p))
(define-fun let110!p () (Poly Int) (PAdd let109!p let77!p))
(define-fun let111!p () (Poly Int) (PMul let38!p let110!p))
(define-fun let57!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let24!p () (Poly Int) (PMul let23!p let6!p))
(define-fun let106!p () (Poly Int) (PAdd let24!p let5!p))
(define-fun let104!p () (Poly Int) (PMul let83!p let6!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let5!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let105!p))
(define-fun let101!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let78!p () (Poly Int) (PMul let57!p let6!p))
(define-fun let100!p () (Poly Int) (PAdd (PAdd let78!p let77!p) let5!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let100!p))
(define-fun let51!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let31!p () (Poly Int) (PMul let30!p let6!p))
(define-fun let97!p () (Poly Int) (PAdd let31!p let5!p))
(define-fun let98!p () (Poly Int) (PMul let73!p let97!p))
(define-fun let67!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let93!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let5!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let67!p))
(define-fun let84!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let90!p () (Poly Int) (PConst is_zero_inv_n18_alt))
(define-fun let85!p () (Poly Int) (PMul let76!p let6!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let6!p))
(define-fun let86!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let53!p let85!p) let84!p) let26!p) let83!p) let82!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let86!p))
(define-fun let47!p () (Poly Int) (PConst is_zero_n19_alt))
(define-fun let48!p () (Poly Int) (PMul let47!p let6!p))
(define-fun let89!p () (Poly Int) (PAdd let48!p let5!p))
(define-fun let87!p () (Poly Int) (PMul let47!p let86!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let77!p) let76!p))
(define-fun let80!p () (Poly Int) (PMul let47!p let79!p))
(define-fun let55!p () (Poly Int) (PConst mul_n20_alt))
(define-fun let74!p () (Poly Int) (PMul let73!p let41!p))
(define-fun let70!p () (Poly Int) (PConst mul_n21_alt))
(define-fun let68!p () (Poly Int) (PMul let67!p let6!p))
(define-fun let69!p () (Poly Int) (PAdd let68!p let5!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let49!p () (Poly Int) (PConst mul_n22_alt))
(define-fun let64!p () (Poly Int) (PConst is_zero_inv_n23_alt))
(define-fun let58!p () (Poly Int) (PMul let57!p let27!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let27!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let6!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let27!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let6!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let6!p))
(define-fun let59!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let58!p let56!p) let39!p) let54!p) let52!p) let50!p) let48!p) let46!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let59!p))
(define-fun let1!p () (Poly Int) (PConst is_zero_n24_alt))
(define-fun let62!p () (Poly Int) (PMul let1!p let6!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let5!p))
(define-fun let60!p () (Poly Int) (PMul let1!p let59!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let6!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let5!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let5!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let40!p))
(define-fun let7!p () (Poly Int) (PConst mul_n25_alt))
(define-fun let35!p () (Poly Int) (PConst is_zero_inv_n26_alt))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let32!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let31!p let29!p) let26!p) let24!p) let22!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let32!p))
(define-fun let15!p () (Poly Int) (PConst is_zero_n27_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let5!p))
(define-fun let33!p () (Poly Int) (PMul let15!p let32!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let10!p () (Poly Int) (PConst mul_n28_alt))
(define-fun let11!p () (Poly Int) (PMul let10!p let6!p))
(define-fun let12!p () (Poly Int) (PAdd let11!p let5!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let9!p () (Poly Int) (PAdd let8!p let5!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let9!p))
(define-fun let2!p () (Poly Int) (PConst mul_n29_alt))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
; native part
(assert (>= return_n9_alt 0)) ; native 0
(assert (< return_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= is_zero_n24_alt 0)) ; native 2
(assert (< is_zero_n24_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n29_alt 0)) ; native 4
(assert (< mul_n29_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n25_alt 0)) ; native 6
(assert (< mul_n25_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n28_alt 0)) ; native 8
(assert (< mul_n28_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= is_zero_n27_alt 0)) ; native 10
(assert (< is_zero_n27_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= j_n5_alt 0)) ; native 12
(assert (< j_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= d_n6_alt 0)) ; native 14
(assert (< d_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= l_n1_alt 0)) ; native 16
(assert (< l_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_n12_alt 0)) ; native 18
(assert (< a_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= g_n0_alt 0)) ; native 20
(assert (< g_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= is_zero_inv_n26_alt 0)) ; native 22
(assert (< is_zero_inv_n26_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= e_n4_alt 0)) ; native 24
(assert (< e_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_n10_alt 0)) ; native 26
(assert (< b_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= is_zero_n19_alt 0)) ; native 28
(assert (< is_zero_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n22_alt 0)) ; native 30
(assert (< mul_n22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n15_alt 0)) ; native 32
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= f_n2_alt 0)) ; native 34
(assert (< f_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n20_alt 0)) ; native 36
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n13_alt 0)) ; native 38
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= is_zero_inv_n23_alt 0)) ; native 40
(assert (< is_zero_inv_n23_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n16_alt 0)) ; native 42
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n21_alt 0)) ; native 44
(assert (< mul_n21_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= k_n3_alt 0)) ; native 46
(assert (< k_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= i_n7_alt 0)) ; native 48
(assert (< i_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= h_n11_alt 0)) ; native 50
(assert (< h_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n17_alt 0)) ; native 52
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= is_zero_inv_n18_alt 0)) ; native 54
(assert (< is_zero_inv_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n14_alt 0)) ; native 56
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= c_n8_alt 0)) ; native 58
(assert (< c_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= return_n9 0)) ; native 60
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= is_zero_n24 0)) ; native 62
(assert (< is_zero_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= mul_n29 0)) ; native 64
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n25 0)) ; native 66
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n28 0)) ; native 68
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= is_zero_n27 0)) ; native 70
(assert (< is_zero_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= j_n5 0)) ; native 72
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= d_n6 0)) ; native 74
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= l_n1 0)) ; native 76
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_n12 0)) ; native 78
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= g_n0 0)) ; native 80
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= is_zero_inv_n26 0)) ; native 82
(assert (< is_zero_inv_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= e_n4 0)) ; native 84
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_n10 0)) ; native 86
(assert (< b_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= is_zero_n19 0)) ; native 88
(assert (< is_zero_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= mul_n22 0)) ; native 90
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= mul_n15 0)) ; native 92
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= f_n2 0)) ; native 94
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= mul_n20 0)) ; native 96
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= mul_n13 0)) ; native 98
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= is_zero_inv_n23 0)) ; native 100
(assert (< is_zero_inv_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= mul_n16 0)) ; native 102
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= mul_n21 0)) ; native 104
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= k_n3 0)) ; native 106
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= i_n7 0)) ; native 108
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= h_n11 0)) ; native 110
(assert (< h_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= mul_n17 0)) ; native 112
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= is_zero_inv_n18 0)) ; native 114
(assert (< is_zero_inv_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= mul_n14 0)) ; native 116
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= c_n8 0)) ; native 118
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert let234) ; native 120
(assert let233) ; native 121
(assert let232) ; native 122
(assert let231) ; native 123
(assert let230) ; native 124
(assert let229) ; native 125
(assert let228) ; native 126
(assert let227) ; native 127
(assert let226) ; native 128
(assert let225) ; native 129
(assert let224) ; native 130
(assert let223) ; native 131
(assert let222) ; native 132
(assert let219) ; native 133
(assert let215) ; native 134
(assert let210) ; native 135
(assert let206) ; native 136
(assert let203) ; native 137
(assert let199) ; native 138
(assert let195) ; native 139
(assert let189) ; native 140
(assert let183) ; native 141
(assert let180) ; native 142
(assert let174) ; native 143
(assert let169) ; native 144
(assert let154) ; native 145
(assert let146) ; native 146
(assert let143) ; native 147
(assert let132) ; native 148
(assert let126) ; native 149
(assert let118) ; native 150
(assert let112) ; native 151
(assert let108) ; native 152
(assert let103) ; native 153
(assert let99) ; native 154
(assert let96) ; native 155
(assert let92) ; native 156
(assert let88) ; native 157
(assert let81) ; native 158
(assert let75) ; native 159
(assert let72) ; native 160
(assert let66) ; native 161
(assert let61) ; native 162
(assert let45) ; native 163
(assert let37) ; native 164
(assert let34) ; native 165
(assert let20) ; native 166
(assert let14) ; native 167
(assert let4) ; native 168
; algebraic part
(assert (eqmodP1 let161!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let190!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let147!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let150!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let133!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let130!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let184!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let137!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let135!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let181!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let216!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let139!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (not (eqmodP1 let114!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 132
(assert (eqmodP1 let218!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let214!p let208!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let209!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let205!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let202!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let198!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let194!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let188!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let182!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let179!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let173!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let168!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let153!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let145!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let142!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let131!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let125!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let117!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let111!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let107!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let102!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let98!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let95!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (eqmodP1 let91!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 156
(assert (eqmodP1 let87!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 157
(assert (eqmodP1 let80!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 158
(assert (eqmodP1 let74!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 159
(assert (eqmodP1 let71!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 160
(assert (eqmodP1 let65!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 161
(assert (eqmodP1 let60!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 162
(assert (eqmodP1 let44!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 163
(assert (eqmodP1 let36!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 164
(assert (eqmodP1 let33!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 165
(assert (eqmodP1 let19!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 166
(assert (eqmodP1 let13!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 167
(assert (eqmodP1 let3!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 168
(check-sat)
(exit)
