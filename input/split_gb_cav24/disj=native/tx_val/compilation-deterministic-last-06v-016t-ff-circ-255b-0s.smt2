; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-06v-016t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 42/42/42/42 disj 0/0/0/0 neg 1/1/1/1 other 100/0/100/0; selectors 0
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
(declare-fun mul_n24_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun is_zero_n23_alt () Int)
(declare-fun is_zero_n19_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun c_n2_alt () Int)
(declare-fun mul_n21_alt () Int)
(declare-fun is_zero_inv_n22_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun mul_n20_alt () Int)
(declare-fun f_n5_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun e_n6_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun d_n1_alt () Int)
(declare-fun b_n4_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun mul_n10_alt () Int)
(declare-fun a_n0_alt () Int)
(declare-fun is_zero_inv_n18_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun mul_n11_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n16 () Int)
(declare-fun is_zero_n23 () Int)
(declare-fun is_zero_n19 () Int)
(declare-fun mul_n15 () Int)
(declare-fun c_n2 () Int)
(declare-fun mul_n21 () Int)
(declare-fun is_zero_inv_n22 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n20 () Int)
(declare-fun f_n5 () Int)
(declare-fun mul_n8 () Int)
(declare-fun e_n6 () Int)
(declare-fun mul_n9 () Int)
(declare-fun d_n1 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n10 () Int)
(declare-fun a_n0 () Int)
(declare-fun is_zero_inv_n18 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n12 () Int)
(declare-fun return_n3_alt () Int)
(declare-fun return_n3 () Int)
(define-fun let0 () Int mul_n24_alt)
(define-fun let1 () Int mul_n17_alt)
(define-fun let2 () Int mul_n16_alt)
(define-fun let3 () Int (+ let2 let1))
(define-fun let4 () Int 1)
(define-fun let5 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let6 () Int is_zero_n23_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Int (+ let7 let4))
(define-fun let9 () Int (* let8 let3))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int 0)
(define-fun let12 () Int 3)
(define-fun let13 () Int is_zero_n19_alt)
(define-fun let14 () Int (* let13 let5))
(define-fun let15 () Int mul_n15_alt)
(define-fun let16 () Int (* let15 let5))
(define-fun let17 () Int c_n2_alt)
(define-fun let18 () Int mul_n21_alt)
(define-fun let19 () Int (* let2 let5))
(define-fun let20 () Int (+ let19 let18 let17 let16 let14 let12))
(define-fun let21 () Int (* let6 let20))
(define-fun let22 () Bool (= (mod (- let21 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int is_zero_inv_n22_alt)
(define-fun let24 () Int (* let23 let20))
(define-fun let25 () Bool (= (mod (- let24 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int mul_n13_alt)
(define-fun let27 () Int mul_n20_alt)
(define-fun let28 () Int (+ let27 let26 let13 let5))
(define-fun let29 () Int f_n5_alt)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Bool (= (mod (- let30 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (* let26 let5))
(define-fun let33 () Int (+ let32 let14 let4))
(define-fun let34 () Int mul_n8_alt)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Bool (= (mod (- let35 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int 2)
(define-fun let38 () Int e_n6_alt)
(define-fun let39 () Int mul_n9_alt)
(define-fun let40 () Int (* let39 let5))
(define-fun let41 () Int (* let29 let5))
(define-fun let42 () Int d_n1_alt)
(define-fun let43 () Int b_n4_alt)
(define-fun let44 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184511)
(define-fun let45 () Int mul_n7_alt)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int mul_n10_alt)
(define-fun let48 () Int a_n0_alt)
(define-fun let49 () Int (+ let48 let47 let46 let43 let42 let34 let41 let40 let38 let37))
(define-fun let50 () Int (* let13 let49))
(define-fun let51 () Bool (= (mod (- let50 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (+ let14 let4))
(define-fun let53 () Int is_zero_inv_n18_alt)
(define-fun let54 () Int (* let53 let49))
(define-fun let55 () Bool (= (mod (- let54 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (+ let48 let19))
(define-fun let57 () Int (* let45 let5))
(define-fun let58 () Int (+ let34 let41 let47 let57 let40 let4))
(define-fun let59 () Int (* let58 let56))
(define-fun let60 () Bool (= (mod (- let59 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (+ let16 let4))
(define-fun let62 () Int (* let61 let43))
(define-fun let63 () Bool (= (mod (- let62 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let38 let5))
(define-fun let65 () Int (+ let64 let4))
(define-fun let66 () Int (* let17 let65))
(define-fun let67 () Bool (= (mod (- let66 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int mul_n14_alt)
(define-fun let69 () Int mul_n11_alt)
(define-fun let70 () Int (* let69 let5))
(define-fun let71 () Int (* let43 let5))
(define-fun let72 () Int (+ let71 let26 let70))
(define-fun let73 () Int (* let34 let72))
(define-fun let74 () Bool (= (mod (- let73 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int mul_n12_alt)
(define-fun let76 () Int (* let75 let17))
(define-fun let77 () Bool (= (mod (- let76 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let34 let5))
(define-fun let79 () Int (+ let78 let39 let45))
(define-fun let80 () Int (* let17 let79))
(define-fun let81 () Bool (= (mod (- let80 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (+ let71 let42))
(define-fun let83 () Int (* let58 let82))
(define-fun let84 () Bool (= (mod (- let83 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let45 let37))
(define-fun let86 () Int (* let39 let37))
(define-fun let87 () Int (* let34 let44))
(define-fun let88 () Int (+ let87 let86 let85))
(define-fun let89 () Int (* let88 let29))
(define-fun let90 () Bool (= (mod (- let89 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (+ let57 let4))
(define-fun let92 () Int (* let34 let37))
(define-fun let93 () Int (* let92 let91))
(define-fun let94 () Bool (= (mod (- let93 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let42 let38))
(define-fun let96 () Bool (= (mod (- let95 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (+ let71 let4))
(define-fun let98 () Int (* let48 let97))
(define-fun let99 () Bool (= (mod (- let98 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Bool (and let99 let96 let94 let90 let84 let81 let77 let74 let67 let63 let60 let55 let51 let36 let31 let25 let22 let10))
(define-fun let101 () Int mul_n24)
(define-fun let102 () Int mul_n17)
(define-fun let103 () Int mul_n16)
(define-fun let104 () Int (+ let103 let102))
(define-fun let105 () Int is_zero_n23)
(define-fun let106 () Int (* let105 let5))
(define-fun let107 () Int (+ let106 let4))
(define-fun let108 () Int (* let107 let104))
(define-fun let109 () Bool (= (mod (- let108 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int is_zero_n19)
(define-fun let111 () Int (* let110 let5))
(define-fun let112 () Int mul_n15)
(define-fun let113 () Int (* let112 let5))
(define-fun let114 () Int c_n2)
(define-fun let115 () Int mul_n21)
(define-fun let116 () Int (* let103 let5))
(define-fun let117 () Int (+ let116 let115 let114 let113 let111 let12))
(define-fun let118 () Int (* let105 let117))
(define-fun let119 () Bool (= (mod (- let118 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int is_zero_inv_n22)
(define-fun let121 () Int (* let120 let117))
(define-fun let122 () Bool (= (mod (- let121 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int mul_n13)
(define-fun let124 () Int mul_n20)
(define-fun let125 () Int (+ let124 let123 let110 let5))
(define-fun let126 () Int f_n5)
(define-fun let127 () Int (* let126 let125))
(define-fun let128 () Bool (= (mod (- let127 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let123 let5))
(define-fun let130 () Int (+ let129 let111 let4))
(define-fun let131 () Int mul_n8)
(define-fun let132 () Int (* let131 let130))
(define-fun let133 () Bool (= (mod (- let132 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int e_n6)
(define-fun let135 () Int mul_n9)
(define-fun let136 () Int (* let135 let5))
(define-fun let137 () Int (* let126 let5))
(define-fun let138 () Int d_n1)
(define-fun let139 () Int b_n4)
(define-fun let140 () Int mul_n7)
(define-fun let141 () Int (* let140 let44))
(define-fun let142 () Int mul_n10)
(define-fun let143 () Int a_n0)
(define-fun let144 () Int (+ let143 let142 let141 let139 let138 let131 let137 let136 let134 let37))
(define-fun let145 () Int (* let110 let144))
(define-fun let146 () Bool (= (mod (- let145 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (+ let111 let4))
(define-fun let148 () Int is_zero_inv_n18)
(define-fun let149 () Int (* let148 let144))
(define-fun let150 () Bool (= (mod (- let149 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (+ let143 let116))
(define-fun let152 () Int (* let140 let5))
(define-fun let153 () Int (+ let131 let137 let142 let152 let136 let4))
(define-fun let154 () Int (* let153 let151))
(define-fun let155 () Bool (= (mod (- let154 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (+ let113 let4))
(define-fun let157 () Int (* let156 let139))
(define-fun let158 () Bool (= (mod (- let157 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let134 let5))
(define-fun let160 () Int (+ let159 let4))
(define-fun let161 () Int (* let114 let160))
(define-fun let162 () Bool (= (mod (- let161 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int mul_n14)
(define-fun let164 () Int mul_n11)
(define-fun let165 () Int (* let164 let5))
(define-fun let166 () Int (* let139 let5))
(define-fun let167 () Int (+ let166 let123 let165))
(define-fun let168 () Int (* let131 let167))
(define-fun let169 () Bool (= (mod (- let168 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int mul_n12)
(define-fun let171 () Int (* let170 let114))
(define-fun let172 () Bool (= (mod (- let171 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let131 let5))
(define-fun let174 () Int (+ let173 let135 let140))
(define-fun let175 () Int (* let114 let174))
(define-fun let176 () Bool (= (mod (- let175 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (+ let166 let138))
(define-fun let178 () Int (* let153 let177))
(define-fun let179 () Bool (= (mod (- let178 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let140 let37))
(define-fun let181 () Int (* let135 let37))
(define-fun let182 () Int (* let131 let44))
(define-fun let183 () Int (+ let182 let181 let180))
(define-fun let184 () Int (* let183 let126))
(define-fun let185 () Bool (= (mod (- let184 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (+ let152 let4))
(define-fun let187 () Int (* let131 let37))
(define-fun let188 () Int (* let187 let186))
(define-fun let189 () Bool (= (mod (- let188 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let138 let134))
(define-fun let191 () Bool (= (mod (- let190 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (+ let166 let4))
(define-fun let193 () Int (* let143 let192))
(define-fun let194 () Bool (= (mod (- let193 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (and let194 let191 let189 let185 let179 let176 let172 let169 let162 let158 let155 let150 let146 let133 let128 let122 let119 let109))
(define-fun let196 () Int return_n3_alt)
(define-fun let197 () Int return_n3)
(define-fun let198 () Bool (= (mod (- let197 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Bool (not let198))
(define-fun let200 () Bool (= (mod (- let114 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Bool (= (mod (- let126 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Bool (= (mod (- let138 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Bool (= (mod (- let134 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Bool (= (mod (- let139 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Bool (= (mod (- let143 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Bool (and let205 let204 let203 let202 let201 let200))
(define-fun let207 () Bool (and let206 let199 let195 let100))
(define-fun let143!p () (Poly Int) (PConst a_n0))
(define-fun let48!p () (Poly Int) (PConst a_n0_alt))
(define-fun let139!p () (Poly Int) (PConst b_n4))
(define-fun let43!p () (Poly Int) (PConst b_n4_alt))
(define-fun let134!p () (Poly Int) (PConst e_n6))
(define-fun let38!p () (Poly Int) (PConst e_n6_alt))
(define-fun let138!p () (Poly Int) (PConst d_n1))
(define-fun let42!p () (Poly Int) (PConst d_n1_alt))
(define-fun let126!p () (Poly Int) (PConst f_n5))
(define-fun let29!p () (Poly Int) (PConst f_n5_alt))
(define-fun let114!p () (Poly Int) (PConst c_n2))
(define-fun let17!p () (Poly Int) (PConst c_n2_alt))
(define-fun let197!p () (Poly Int) (PConst return_n3))
(define-fun let196!p () (Poly Int) (PConst return_n3_alt))
(define-fun let5!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let166!p () (Poly Int) (PMul let139!p let5!p))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let192!p () (Poly Int) (PAdd let166!p let4!p))
(define-fun let193!p () (Poly Int) (PMul let143!p let192!p))
(define-fun let140!p () (Poly Int) (PConst mul_n7))
(define-fun let190!p () (Poly Int) (PMul let138!p let134!p))
(define-fun let131!p () (Poly Int) (PConst mul_n8))
(define-fun let37!p () (Poly Int) (PConst 2))
(define-fun let187!p () (Poly Int) (PMul let131!p let37!p))
(define-fun let152!p () (Poly Int) (PMul let140!p let5!p))
(define-fun let186!p () (Poly Int) (PAdd let152!p let4!p))
(define-fun let188!p () (Poly Int) (PMul let187!p let186!p))
(define-fun let135!p () (Poly Int) (PConst mul_n9))
(define-fun let44!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184511))
(define-fun let182!p () (Poly Int) (PMul let131!p let44!p))
(define-fun let181!p () (Poly Int) (PMul let135!p let37!p))
(define-fun let180!p () (Poly Int) (PMul let140!p let37!p))
(define-fun let183!p () (Poly Int) (PAdd (PAdd let182!p let181!p) let180!p))
(define-fun let184!p () (Poly Int) (PMul let183!p let126!p))
(define-fun let142!p () (Poly Int) (PConst mul_n10))
(define-fun let137!p () (Poly Int) (PMul let126!p let5!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let5!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let131!p let137!p) let142!p) let152!p) let136!p) let4!p))
(define-fun let177!p () (Poly Int) (PAdd let166!p let138!p))
(define-fun let178!p () (Poly Int) (PMul let153!p let177!p))
(define-fun let164!p () (Poly Int) (PConst mul_n11))
(define-fun let173!p () (Poly Int) (PMul let131!p let5!p))
(define-fun let174!p () (Poly Int) (PAdd (PAdd let173!p let135!p) let140!p))
(define-fun let175!p () (Poly Int) (PMul let114!p let174!p))
(define-fun let170!p () (Poly Int) (PConst mul_n12))
(define-fun let171!p () (Poly Int) (PMul let170!p let114!p))
(define-fun let123!p () (Poly Int) (PConst mul_n13))
(define-fun let165!p () (Poly Int) (PMul let164!p let5!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd let166!p let123!p) let165!p))
(define-fun let168!p () (Poly Int) (PMul let131!p let167!p))
(define-fun let163!p () (Poly Int) (PConst mul_n14))
(define-fun let159!p () (Poly Int) (PMul let134!p let5!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let4!p))
(define-fun let161!p () (Poly Int) (PMul let114!p let160!p))
(define-fun let112!p () (Poly Int) (PConst mul_n15))
(define-fun let113!p () (Poly Int) (PMul let112!p let5!p))
(define-fun let156!p () (Poly Int) (PAdd let113!p let4!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let139!p))
(define-fun let103!p () (Poly Int) (PConst mul_n16))
(define-fun let116!p () (Poly Int) (PMul let103!p let5!p))
(define-fun let151!p () (Poly Int) (PAdd let143!p let116!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let151!p))
(define-fun let102!p () (Poly Int) (PConst mul_n17))
(define-fun let148!p () (Poly Int) (PConst is_zero_inv_n18))
(define-fun let141!p () (Poly Int) (PMul let140!p let44!p))
(define-fun let144!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let143!p let142!p) let141!p) let139!p) let138!p) let131!p) let137!p) let136!p) let134!p) let37!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let144!p))
(define-fun let110!p () (Poly Int) (PConst is_zero_n19))
(define-fun let111!p () (Poly Int) (PMul let110!p let5!p))
(define-fun let147!p () (Poly Int) (PAdd let111!p let4!p))
(define-fun let145!p () (Poly Int) (PMul let110!p let144!p))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let129!p () (Poly Int) (PMul let123!p let5!p))
(define-fun let130!p () (Poly Int) (PAdd (PAdd let129!p let111!p) let4!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let130!p))
(define-fun let124!p () (Poly Int) (PConst mul_n20))
(define-fun let125!p () (Poly Int) (PAdd (PAdd (PAdd let124!p let123!p) let110!p) let5!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let125!p))
(define-fun let115!p () (Poly Int) (PConst mul_n21))
(define-fun let120!p () (Poly Int) (PConst is_zero_inv_n22))
(define-fun let12!p () (Poly Int) (PConst 3))
(define-fun let117!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let116!p let115!p) let114!p) let113!p) let111!p) let12!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let117!p))
(define-fun let105!p () (Poly Int) (PConst is_zero_n23))
(define-fun let106!p () (Poly Int) (PMul let105!p let5!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let4!p))
(define-fun let118!p () (Poly Int) (PMul let105!p let117!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let102!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let104!p))
(define-fun let101!p () (Poly Int) (PConst mul_n24))
(define-fun let71!p () (Poly Int) (PMul let43!p let5!p))
(define-fun let97!p () (Poly Int) (PAdd let71!p let4!p))
(define-fun let98!p () (Poly Int) (PMul let48!p let97!p))
(define-fun let45!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let95!p () (Poly Int) (PMul let42!p let38!p))
(define-fun let34!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let92!p () (Poly Int) (PMul let34!p let37!p))
(define-fun let57!p () (Poly Int) (PMul let45!p let5!p))
(define-fun let91!p () (Poly Int) (PAdd let57!p let4!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let91!p))
(define-fun let39!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let87!p () (Poly Int) (PMul let34!p let44!p))
(define-fun let86!p () (Poly Int) (PMul let39!p let37!p))
(define-fun let85!p () (Poly Int) (PMul let45!p let37!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let87!p let86!p) let85!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let29!p))
(define-fun let47!p () (Poly Int) (PConst mul_n10_alt))
(define-fun let41!p () (Poly Int) (PMul let29!p let5!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let5!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let34!p let41!p) let47!p) let57!p) let40!p) let4!p))
(define-fun let82!p () (Poly Int) (PAdd let71!p let42!p))
(define-fun let83!p () (Poly Int) (PMul let58!p let82!p))
(define-fun let69!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let78!p () (Poly Int) (PMul let34!p let5!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let39!p) let45!p))
(define-fun let80!p () (Poly Int) (PMul let17!p let79!p))
(define-fun let75!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let76!p () (Poly Int) (PMul let75!p let17!p))
(define-fun let26!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let70!p () (Poly Int) (PMul let69!p let5!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd let71!p let26!p) let70!p))
(define-fun let73!p () (Poly Int) (PMul let34!p let72!p))
(define-fun let68!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let64!p () (Poly Int) (PMul let38!p let5!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let4!p))
(define-fun let66!p () (Poly Int) (PMul let17!p let65!p))
(define-fun let15!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let5!p))
(define-fun let61!p () (Poly Int) (PAdd let16!p let4!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let43!p))
(define-fun let2!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let19!p () (Poly Int) (PMul let2!p let5!p))
(define-fun let56!p () (Poly Int) (PAdd let48!p let19!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let56!p))
(define-fun let1!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let53!p () (Poly Int) (PConst is_zero_inv_n18_alt))
(define-fun let46!p () (Poly Int) (PMul let45!p let44!p))
(define-fun let49!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let48!p let47!p) let46!p) let43!p) let42!p) let34!p) let41!p) let40!p) let38!p) let37!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let49!p))
(define-fun let13!p () (Poly Int) (PConst is_zero_n19_alt))
(define-fun let14!p () (Poly Int) (PMul let13!p let5!p))
(define-fun let52!p () (Poly Int) (PAdd let14!p let4!p))
(define-fun let50!p () (Poly Int) (PMul let13!p let49!p))
(define-fun let32!p () (Poly Int) (PMul let26!p let5!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let32!p let14!p) let4!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
(define-fun let27!p () (Poly Int) (PConst mul_n20_alt))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd let27!p let26!p) let13!p) let5!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let18!p () (Poly Int) (PConst mul_n21_alt))
(define-fun let23!p () (Poly Int) (PConst is_zero_inv_n22_alt))
(define-fun let20!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let19!p let18!p) let17!p) let16!p) let14!p) let12!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let20!p))
(define-fun let6!p () (Poly Int) (PConst is_zero_n23_alt))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let4!p))
(define-fun let21!p () (Poly Int) (PMul let6!p let20!p))
(define-fun let3!p () (Poly Int) (PAdd let2!p let1!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let3!p))
(define-fun let0!p () (Poly Int) (PConst mul_n24_alt))
; native part
(assert (>= mul_n24_alt 0)) ; native 0
(assert (< mul_n24_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n17_alt 0)) ; native 2
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n16_alt 0)) ; native 4
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= is_zero_n23_alt 0)) ; native 6
(assert (< is_zero_n23_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= is_zero_n19_alt 0)) ; native 8
(assert (< is_zero_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n15_alt 0)) ; native 10
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n2_alt 0)) ; native 12
(assert (< c_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n21_alt 0)) ; native 14
(assert (< mul_n21_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= is_zero_inv_n22_alt 0)) ; native 16
(assert (< is_zero_inv_n22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n13_alt 0)) ; native 18
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n20_alt 0)) ; native 20
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= f_n5_alt 0)) ; native 22
(assert (< f_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n8_alt 0)) ; native 24
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= e_n6_alt 0)) ; native 26
(assert (< e_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n9_alt 0)) ; native 28
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= d_n1_alt 0)) ; native 30
(assert (< d_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_n4_alt 0)) ; native 32
(assert (< b_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n7_alt 0)) ; native 34
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n10_alt 0)) ; native 36
(assert (< mul_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_n0_alt 0)) ; native 38
(assert (< a_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= is_zero_inv_n18_alt 0)) ; native 40
(assert (< is_zero_inv_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n14_alt 0)) ; native 42
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n11_alt 0)) ; native 44
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n12_alt 0)) ; native 46
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n24 0)) ; native 48
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n17 0)) ; native 50
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n16 0)) ; native 52
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= is_zero_n23 0)) ; native 54
(assert (< is_zero_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= is_zero_n19 0)) ; native 56
(assert (< is_zero_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n15 0)) ; native 58
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= c_n2 0)) ; native 60
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n21 0)) ; native 62
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= is_zero_inv_n22 0)) ; native 64
(assert (< is_zero_inv_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n13 0)) ; native 66
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n20 0)) ; native 68
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= f_n5 0)) ; native 70
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n8 0)) ; native 72
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= e_n6 0)) ; native 74
(assert (< e_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n9 0)) ; native 76
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= d_n1 0)) ; native 78
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= b_n4 0)) ; native 80
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= mul_n7 0)) ; native 82
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= mul_n10 0)) ; native 84
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_n0 0)) ; native 86
(assert (< a_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= is_zero_inv_n18 0)) ; native 88
(assert (< is_zero_inv_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= mul_n14 0)) ; native 90
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= mul_n11 0)) ; native 92
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= mul_n12 0)) ; native 94
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= return_n3_alt 0)) ; native 96
(assert (< return_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= return_n3 0)) ; native 98
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert let205) ; native 100
(assert let204) ; native 101
(assert let203) ; native 102
(assert let202) ; native 103
(assert let201) ; native 104
(assert let200) ; native 105
(assert let199) ; native 106
(assert let194) ; native 107
(assert let191) ; native 108
(assert let189) ; native 109
(assert let185) ; native 110
(assert let179) ; native 111
(assert let176) ; native 112
(assert let172) ; native 113
(assert let169) ; native 114
(assert let162) ; native 115
(assert let158) ; native 116
(assert let155) ; native 117
(assert let150) ; native 118
(assert let146) ; native 119
(assert let133) ; native 120
(assert let128) ; native 121
(assert let122) ; native 122
(assert let119) ; native 123
(assert let109) ; native 124
(assert let99) ; native 125
(assert let96) ; native 126
(assert let94) ; native 127
(assert let90) ; native 128
(assert let84) ; native 129
(assert let81) ; native 130
(assert let77) ; native 131
(assert let74) ; native 132
(assert let67) ; native 133
(assert let63) ; native 134
(assert let60) ; native 135
(assert let55) ; native 136
(assert let51) ; native 137
(assert let36) ; native 138
(assert let31) ; native 139
(assert let25) ; native 140
(assert let22) ; native 141
(assert let10) ; native 142
; algebraic part
(assert (eqmodP1 let143!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let139!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let134!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let138!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let126!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let114!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (not (eqmodP1 let197!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 106
(assert (eqmodP1 let193!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let190!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let188!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let184!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let178!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let175!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let171!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let168!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let161!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let157!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let154!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let149!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let145!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let132!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let127!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let121!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let118!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let108!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let98!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let95!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let93!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let89!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let83!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let80!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let76!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let73!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let66!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let62!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let59!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let54!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let50!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let35!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let30!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let24!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let21!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let9!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(check-sat)
(exit)
