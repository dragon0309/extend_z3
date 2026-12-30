; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-10v-016t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 47/47/47/47 disj 0/0/0/0 neg 1/0/1/0 other 96/0/96/0; selectors 10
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
(declare-fun g () Bool)
(declare-fun d () Bool)
(declare-fun a () Bool)
(declare-fun h () Bool)
(declare-fun b () Bool)
(declare-fun e () Bool)
(declare-fun c () Bool)
(declare-fun f () Bool)
(declare-fun j () Bool)
(declare-fun return_n0 () Int)
(declare-fun mul_n11 () Int)
(declare-fun i_n5 () Int)
(declare-fun g_n9 () Int)
(declare-fun mul_n47 () Int)
(declare-fun mul_n46 () Int)
(declare-fun mul_n19 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n45 () Int)
(declare-fun mul_n44 () Int)
(declare-fun mul_n18 () Int)
(declare-fun mul_n43 () Int)
(declare-fun mul_n42 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n41 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n40 () Int)
(declare-fun mul_n39 () Int)
(declare-fun mul_n34 () Int)
(declare-fun mul_n38 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n37 () Int)
(declare-fun mul_n36 () Int)
(declare-fun mul_n30 () Int)
(declare-fun mul_n35 () Int)
(declare-fun mul_n29 () Int)
(declare-fun mul_n33 () Int)
(declare-fun mul_n32 () Int)
(declare-fun mul_n31 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n20 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n28 () Int)
(declare-fun a_n10 () Int)
(declare-fun mul_n27 () Int)
(declare-fun mul_n26 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n25 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n21 () Int)
(declare-fun d_n4 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n16 () Int)
(declare-fun b_n8 () Int)
(declare-fun mul_n15 () Int)
(declare-fun e_n2 () Int)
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
(define-fun let0 () Bool i)
(define-fun let1 () Bool g)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Bool d)
(define-fun let4 () Bool a)
(define-fun let5 () Bool (and let4 let3))
(define-fun let6 () Bool h)
(define-fun let7 () Bool b)
(define-fun let8 () Bool e)
(define-fun let9 () Bool (or let8 let7))
(define-fun let10 () Bool (=> let8 let9))
(define-fun let11 () Bool (and let10 let3 let7 let2 let6))
(define-fun let12 () Bool c)
(define-fun let13 () Bool (not let12))
(define-fun let14 () Bool (ite let4 let3 let13))
(define-fun let15 () Bool (not let1))
(define-fun let16 () Bool f)
(define-fun let17 () Bool j)
(define-fun let18 () Bool (ite let6 let16 let17))
(define-fun let19 () Bool (and let13 let9 let5 let18))
(define-fun let20 () Bool (or let12 let19 let15 let19 let16 let4 let15))
(define-fun let21 () Bool (ite let17 let16 let11))
(define-fun let22 () Bool (and let18 let21 let20 let0 let1))
(define-fun let23 () Bool (or let22 let20 let21 let12 let10 let22 let2 let6 let9 let14 let11 let5 let5))
(define-fun let24 () Bool (or let14 let23 let2))
(define-fun let25 () Int return_n0)
(define-fun let26 () Int 1)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (= let27 let24))
(define-fun let29 () Int 0)
(define-fun let30 () Bool (= (mod (- let29 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (or let27 let30))
(define-fun let32 () Bool (and let31 let28))
(define-fun let33 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let34 () Int (* let25 let33))
(define-fun let35 () Int (+ let34 let26))
(define-fun let36 () Int mul_n11)
(define-fun let37 () Int (* let36 let33))
(define-fun let38 () Int i_n5)
(define-fun let39 () Int g_n9)
(define-fun let40 () Int (+ let39 let38 let37))
(define-fun let41 () Int mul_n47)
(define-fun let42 () Int (* let41 let40))
(define-fun let43 () Bool (= (mod (- let42 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int mul_n46)
(define-fun let45 () Int mul_n19)
(define-fun let46 () Int (* let45 let33))
(define-fun let47 () Int c_n6)
(define-fun let48 () Int (+ let47 let46))
(define-fun let49 () Int (* let48 let44))
(define-fun let50 () Bool (= (mod (- let49 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int mul_n12)
(define-fun let52 () Int (* let51 let33))
(define-fun let53 () Int (+ let52 let26))
(define-fun let54 () Int mul_n45)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Bool (= (mod (- let55 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int mul_n44)
(define-fun let58 () Int (* let57 let53))
(define-fun let59 () Bool (= (mod (- let58 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int mul_n18)
(define-fun let61 () Int (* let60 let33))
(define-fun let62 () Int (+ let61 let26))
(define-fun let63 () Int mul_n43)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Bool (= (mod (- let64 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int mul_n42)
(define-fun let67 () Int (* let66 let48))
(define-fun let68 () Bool (= (mod (- let67 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int mul_n13)
(define-fun let70 () Int mul_n41)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Bool (= (mod (- let71 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int h_n7)
(define-fun let74 () Int (* let73 let33))
(define-fun let75 () Int (+ let74 let26))
(define-fun let76 () Int mul_n40)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Bool (= (mod (- let77 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int mul_n39)
(define-fun let80 () Int (* let79 let40))
(define-fun let81 () Bool (= (mod (- let80 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int mul_n34)
(define-fun let83 () Int (* let82 let33))
(define-fun let84 () Int (+ let83 let26))
(define-fun let85 () Int mul_n38)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Bool (= (mod (- let86 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int mul_n14)
(define-fun let89 () Int mul_n37)
(define-fun let90 () Int (* let89 let88))
(define-fun let91 () Bool (= (mod (- let90 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let47 let33))
(define-fun let93 () Int (+ let92 let26))
(define-fun let94 () Int mul_n36)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Bool (= (mod (- let95 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int mul_n30)
(define-fun let98 () Int (* let97 let33))
(define-fun let99 () Int (+ let98 let61 let26))
(define-fun let100 () Int mul_n35)
(define-fun let101 () Int (* let100 let99))
(define-fun let102 () Bool (= (mod (- let101 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int mul_n29)
(define-fun let104 () Int (* let84 let103))
(define-fun let105 () Bool (= (mod (- let104 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int mul_n33)
(define-fun let107 () Int (* let106 let39))
(define-fun let108 () Bool (= (mod (- let107 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int mul_n32)
(define-fun let110 () Int (* let109 let38))
(define-fun let111 () Bool (= (mod (- let110 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let103 let33))
(define-fun let113 () Int (+ let112 let26))
(define-fun let114 () Int mul_n31)
(define-fun let115 () Int (* let114 let113))
(define-fun let116 () Bool (= (mod (- let115 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (+ let97 let60))
(define-fun let118 () Int j_n3)
(define-fun let119 () Int mul_n20)
(define-fun let120 () Int (+ let119 let118))
(define-fun let121 () Int (* let120 let117))
(define-fun let122 () Bool (= (mod (- let121 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int f_n1)
(define-fun let124 () Int (+ let123 let61))
(define-fun let125 () Int (* let118 let124))
(define-fun let126 () Bool (= (mod (- let125 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int mul_n28)
(define-fun let128 () Int a_n10)
(define-fun let129 () Int (* let128 let33))
(define-fun let130 () Int (+ let129 let26))
(define-fun let131 () Int mul_n27)
(define-fun let132 () Int (* let131 let130))
(define-fun let133 () Bool (= (mod (- let132 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let123 let33))
(define-fun let135 () Int (+ let134 let26))
(define-fun let136 () Int mul_n26)
(define-fun let137 () Int (* let136 let135))
(define-fun let138 () Bool (= (mod (- let137 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int mul_n23)
(define-fun let140 () Int (* let139 let33))
(define-fun let141 () Int (+ let140 let26))
(define-fun let142 () Int mul_n25)
(define-fun let143 () Int (* let142 let141))
(define-fun let144 () Bool (= (mod (- let143 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int mul_n24)
(define-fun let146 () Int (* let145 let39))
(define-fun let147 () Bool (= (mod (- let146 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let93 let141))
(define-fun let149 () Bool (= (mod (- let148 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int mul_n22)
(define-fun let151 () Int (* let150 let120))
(define-fun let152 () Bool (= (mod (- let151 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int mul_n21)
(define-fun let154 () Int (* let153 let51))
(define-fun let155 () Bool (= (mod (- let154 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let69 let33))
(define-fun let157 () Int (+ let156 let26))
(define-fun let158 () Int (* let93 let157))
(define-fun let159 () Bool (= (mod (- let158 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let118 let33))
(define-fun let161 () Int (+ let123 let160))
(define-fun let162 () Int (* let73 let161))
(define-fun let163 () Bool (= (mod (- let162 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int d_n4)
(define-fun let165 () Int (+ let164 let47 let33))
(define-fun let166 () Int (* let128 let165))
(define-fun let167 () Bool (= (mod (- let166 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int mul_n17)
(define-fun let169 () Int (* let168 let73))
(define-fun let170 () Bool (= (mod (- let169 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let38 let33))
(define-fun let172 () Int (* let39 let33))
(define-fun let173 () Int (+ let172 let171 let36 let26))
(define-fun let174 () Int mul_n16)
(define-fun let175 () Int (* let174 let173))
(define-fun let176 () Bool (= (mod (- let175 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int b_n8)
(define-fun let178 () Int mul_n15)
(define-fun let179 () Int (* let178 let177))
(define-fun let180 () Bool (= (mod (- let179 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let88 let33))
(define-fun let182 () Int (+ let181 let26))
(define-fun let183 () Int (* let182 let164))
(define-fun let184 () Bool (= (mod (- let183 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int e_n2)
(define-fun let186 () Int (* let185 let69))
(define-fun let187 () Bool (= (mod (- let186 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let177 let33))
(define-fun let189 () Int (+ let188 let26))
(define-fun let190 () Int (* let185 let33))
(define-fun let191 () Int (+ let190 let26))
(define-fun let192 () Int (* let191 let189))
(define-fun let193 () Bool (= (mod (- let192 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let128 let164))
(define-fun let195 () Bool (= (mod (- let194 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int 2)
(define-fun let197 () Int (* let39 let196))
(define-fun let198 () Int (* let197 let38))
(define-fun let199 () Bool (= (mod (- let198 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Bool (and let199 let195 let193 let187 let184 let180 let176 let170 let167 let163 let159 let155 let152 let149 let147 let144 let138 let133 let126 let122 let116 let111 let108 let105 let102 let96 let91 let87 let81 let78 let72 let68 let65 let59 let56 let50 let43))
(define-fun let201 () Int (ite let16 let26 let29))
(define-fun let202 () Bool (= (mod (- let123 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (ite let17 let26 let29))
(define-fun let204 () Bool (= (mod (- let118 let203) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (ite let3 let26 let29))
(define-fun let206 () Bool (= (mod (- let164 let205) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (ite let12 let26 let29))
(define-fun let208 () Bool (= (mod (- let47 let207) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (ite let8 let26 let29))
(define-fun let210 () Bool (= (mod (- let185 let209) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (ite let6 let26 let29))
(define-fun let212 () Bool (= (mod (- let73 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (ite let7 let26 let29))
(define-fun let214 () Bool (= (mod (- let177 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (ite let4 let26 let29))
(define-fun let216 () Bool (= (mod (- let128 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (ite let0 let26 let29))
(define-fun let218 () Bool (= (mod (- let38 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (ite let1 let26 let29))
(define-fun let220 () Bool (= (mod (- let39 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Bool (and let220 let218 let216 let214 let212 let210 let208 let206 let204 let202))
(define-fun let222 () Bool (and let221 let200))
(define-fun let223 () Bool (=> let222 let32))
(define-fun let224 () Bool (not let223))
(define-fun let39!p () (Poly Int) (PConst g_n9))
(define-fun let26!p () (Poly Int) (PConst 1))
(define-fun let29!p () (Poly Int) (PConst 0))
(define-fun let219!p () (Poly Int) (PAdd (PMul (PConst sel_1) let26!p) (PMul (PSub (PConst 1) (PConst sel_1)) let29!p)))
(define-fun let38!p () (Poly Int) (PConst i_n5))
(define-fun let217!p () (Poly Int) (PAdd (PMul (PConst sel_2) let26!p) (PMul (PSub (PConst 1) (PConst sel_2)) let29!p)))
(define-fun let128!p () (Poly Int) (PConst a_n10))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_3) let26!p) (PMul (PSub (PConst 1) (PConst sel_3)) let29!p)))
(define-fun let177!p () (Poly Int) (PConst b_n8))
(define-fun let213!p () (Poly Int) (PAdd (PMul (PConst sel_4) let26!p) (PMul (PSub (PConst 1) (PConst sel_4)) let29!p)))
(define-fun let73!p () (Poly Int) (PConst h_n7))
(define-fun let211!p () (Poly Int) (PAdd (PMul (PConst sel_5) let26!p) (PMul (PSub (PConst 1) (PConst sel_5)) let29!p)))
(define-fun let185!p () (Poly Int) (PConst e_n2))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_6) let26!p) (PMul (PSub (PConst 1) (PConst sel_6)) let29!p)))
(define-fun let47!p () (Poly Int) (PConst c_n6))
(define-fun let207!p () (Poly Int) (PAdd (PMul (PConst sel_7) let26!p) (PMul (PSub (PConst 1) (PConst sel_7)) let29!p)))
(define-fun let164!p () (Poly Int) (PConst d_n4))
(define-fun let205!p () (Poly Int) (PAdd (PMul (PConst sel_8) let26!p) (PMul (PSub (PConst 1) (PConst sel_8)) let29!p)))
(define-fun let118!p () (Poly Int) (PConst j_n3))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_9) let26!p) (PMul (PSub (PConst 1) (PConst sel_9)) let29!p)))
(define-fun let123!p () (Poly Int) (PConst f_n1))
(define-fun let201!p () (Poly Int) (PAdd (PMul (PConst sel_10) let26!p) (PMul (PSub (PConst 1) (PConst sel_10)) let29!p)))
(define-fun let196!p () (Poly Int) (PConst 2))
(define-fun let197!p () (Poly Int) (PMul let39!p let196!p))
(define-fun let198!p () (Poly Int) (PMul let197!p let38!p))
(define-fun let36!p () (Poly Int) (PConst mul_n11))
(define-fun let194!p () (Poly Int) (PMul let128!p let164!p))
(define-fun let51!p () (Poly Int) (PConst mul_n12))
(define-fun let33!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let190!p () (Poly Int) (PMul let185!p let33!p))
(define-fun let191!p () (Poly Int) (PAdd let190!p let26!p))
(define-fun let188!p () (Poly Int) (PMul let177!p let33!p))
(define-fun let189!p () (Poly Int) (PAdd let188!p let26!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let189!p))
(define-fun let69!p () (Poly Int) (PConst mul_n13))
(define-fun let186!p () (Poly Int) (PMul let185!p let69!p))
(define-fun let88!p () (Poly Int) (PConst mul_n14))
(define-fun let181!p () (Poly Int) (PMul let88!p let33!p))
(define-fun let182!p () (Poly Int) (PAdd let181!p let26!p))
(define-fun let183!p () (Poly Int) (PMul let182!p let164!p))
(define-fun let178!p () (Poly Int) (PConst mul_n15))
(define-fun let179!p () (Poly Int) (PMul let178!p let177!p))
(define-fun let174!p () (Poly Int) (PConst mul_n16))
(define-fun let172!p () (Poly Int) (PMul let39!p let33!p))
(define-fun let171!p () (Poly Int) (PMul let38!p let33!p))
(define-fun let173!p () (Poly Int) (PAdd (PAdd (PAdd let172!p let171!p) let36!p) let26!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let173!p))
(define-fun let168!p () (Poly Int) (PConst mul_n17))
(define-fun let169!p () (Poly Int) (PMul let168!p let73!p))
(define-fun let60!p () (Poly Int) (PConst mul_n18))
(define-fun let165!p () (Poly Int) (PAdd (PAdd let164!p let47!p) let33!p))
(define-fun let166!p () (Poly Int) (PMul let128!p let165!p))
(define-fun let45!p () (Poly Int) (PConst mul_n19))
(define-fun let160!p () (Poly Int) (PMul let118!p let33!p))
(define-fun let161!p () (Poly Int) (PAdd let123!p let160!p))
(define-fun let162!p () (Poly Int) (PMul let73!p let161!p))
(define-fun let119!p () (Poly Int) (PConst mul_n20))
(define-fun let92!p () (Poly Int) (PMul let47!p let33!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let26!p))
(define-fun let156!p () (Poly Int) (PMul let69!p let33!p))
(define-fun let157!p () (Poly Int) (PAdd let156!p let26!p))
(define-fun let158!p () (Poly Int) (PMul let93!p let157!p))
(define-fun let153!p () (Poly Int) (PConst mul_n21))
(define-fun let154!p () (Poly Int) (PMul let153!p let51!p))
(define-fun let150!p () (Poly Int) (PConst mul_n22))
(define-fun let120!p () (Poly Int) (PAdd let119!p let118!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let120!p))
(define-fun let139!p () (Poly Int) (PConst mul_n23))
(define-fun let140!p () (Poly Int) (PMul let139!p let33!p))
(define-fun let141!p () (Poly Int) (PAdd let140!p let26!p))
(define-fun let148!p () (Poly Int) (PMul let93!p let141!p))
(define-fun let145!p () (Poly Int) (PConst mul_n24))
(define-fun let146!p () (Poly Int) (PMul let145!p let39!p))
(define-fun let142!p () (Poly Int) (PConst mul_n25))
(define-fun let143!p () (Poly Int) (PMul let142!p let141!p))
(define-fun let136!p () (Poly Int) (PConst mul_n26))
(define-fun let134!p () (Poly Int) (PMul let123!p let33!p))
(define-fun let135!p () (Poly Int) (PAdd let134!p let26!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let135!p))
(define-fun let131!p () (Poly Int) (PConst mul_n27))
(define-fun let129!p () (Poly Int) (PMul let128!p let33!p))
(define-fun let130!p () (Poly Int) (PAdd let129!p let26!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let130!p))
(define-fun let127!p () (Poly Int) (PConst mul_n28))
(define-fun let61!p () (Poly Int) (PMul let60!p let33!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let61!p))
(define-fun let125!p () (Poly Int) (PMul let118!p let124!p))
(define-fun let97!p () (Poly Int) (PConst mul_n30))
(define-fun let117!p () (Poly Int) (PAdd let97!p let60!p))
(define-fun let121!p () (Poly Int) (PMul let120!p let117!p))
(define-fun let114!p () (Poly Int) (PConst mul_n31))
(define-fun let103!p () (Poly Int) (PConst mul_n29))
(define-fun let112!p () (Poly Int) (PMul let103!p let33!p))
(define-fun let113!p () (Poly Int) (PAdd let112!p let26!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let113!p))
(define-fun let109!p () (Poly Int) (PConst mul_n32))
(define-fun let110!p () (Poly Int) (PMul let109!p let38!p))
(define-fun let106!p () (Poly Int) (PConst mul_n33))
(define-fun let107!p () (Poly Int) (PMul let106!p let39!p))
(define-fun let82!p () (Poly Int) (PConst mul_n34))
(define-fun let83!p () (Poly Int) (PMul let82!p let33!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let26!p))
(define-fun let104!p () (Poly Int) (PMul let84!p let103!p))
(define-fun let100!p () (Poly Int) (PConst mul_n35))
(define-fun let98!p () (Poly Int) (PMul let97!p let33!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd let98!p let61!p) let26!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let99!p))
(define-fun let94!p () (Poly Int) (PConst mul_n36))
(define-fun let95!p () (Poly Int) (PMul let94!p let93!p))
(define-fun let89!p () (Poly Int) (PConst mul_n37))
(define-fun let90!p () (Poly Int) (PMul let89!p let88!p))
(define-fun let85!p () (Poly Int) (PConst mul_n38))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let79!p () (Poly Int) (PConst mul_n39))
(define-fun let37!p () (Poly Int) (PMul let36!p let33!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd let39!p let38!p) let37!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let40!p))
(define-fun let76!p () (Poly Int) (PConst mul_n40))
(define-fun let74!p () (Poly Int) (PMul let73!p let33!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let26!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let70!p () (Poly Int) (PConst mul_n41))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let66!p () (Poly Int) (PConst mul_n42))
(define-fun let46!p () (Poly Int) (PMul let45!p let33!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let46!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let48!p))
(define-fun let63!p () (Poly Int) (PConst mul_n43))
(define-fun let62!p () (Poly Int) (PAdd let61!p let26!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let57!p () (Poly Int) (PConst mul_n44))
(define-fun let52!p () (Poly Int) (PMul let51!p let33!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let26!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let53!p))
(define-fun let54!p () (Poly Int) (PConst mul_n45))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let44!p () (Poly Int) (PConst mul_n46))
(define-fun let49!p () (Poly Int) (PMul let48!p let44!p))
(define-fun let41!p () (Poly Int) (PConst mul_n47))
(define-fun let42!p () (Poly Int) (PMul let41!p let40!p))
(define-fun let25!p () (Poly Int) (PConst return_n0))
(define-fun let34!p () (Poly Int) (PMul let25!p let33!p))
(define-fun let35!p () (Poly Int) (PAdd let34!p let26!p))
; native part
(assert (>= return_n0 0)) ; native 0
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n11 0)) ; native 2
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= i_n5 0)) ; native 4
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= g_n9 0)) ; native 6
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n47 0)) ; native 8
(assert (< mul_n47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n46 0)) ; native 10
(assert (< mul_n46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n19 0)) ; native 12
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= c_n6 0)) ; native 14
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n12 0)) ; native 16
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n45 0)) ; native 18
(assert (< mul_n45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n44 0)) ; native 20
(assert (< mul_n44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n18 0)) ; native 22
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n43 0)) ; native 24
(assert (< mul_n43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n42 0)) ; native 26
(assert (< mul_n42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n13 0)) ; native 28
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n41 0)) ; native 30
(assert (< mul_n41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= h_n7 0)) ; native 32
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n40 0)) ; native 34
(assert (< mul_n40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n39 0)) ; native 36
(assert (< mul_n39 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n34 0)) ; native 38
(assert (< mul_n34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n38 0)) ; native 40
(assert (< mul_n38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n14 0)) ; native 42
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n37 0)) ; native 44
(assert (< mul_n37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n36 0)) ; native 46
(assert (< mul_n36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n30 0)) ; native 48
(assert (< mul_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= mul_n35 0)) ; native 50
(assert (< mul_n35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n29 0)) ; native 52
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n33 0)) ; native 54
(assert (< mul_n33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n32 0)) ; native 56
(assert (< mul_n32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n31 0)) ; native 58
(assert (< mul_n31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= j_n3 0)) ; native 60
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n20 0)) ; native 62
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= f_n1 0)) ; native 64
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= mul_n28 0)) ; native 66
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_n10 0)) ; native 68
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= mul_n27 0)) ; native 70
(assert (< mul_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n26 0)) ; native 72
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= mul_n23 0)) ; native 74
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= mul_n25 0)) ; native 76
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= mul_n24 0)) ; native 78
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n22 0)) ; native 80
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= mul_n21 0)) ; native 82
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= d_n4 0)) ; native 84
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= mul_n17 0)) ; native 86
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n16 0)) ; native 88
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_n8 0)) ; native 90
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= mul_n15 0)) ; native 92
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= e_n2 0)) ; native 94
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert let220) ; native 96
(assert let218) ; native 97
(assert let216) ; native 98
(assert let214) ; native 99
(assert let212) ; native 100
(assert let210) ; native 101
(assert let208) ; native 102
(assert let206) ; native 103
(assert let204) ; native 104
(assert let202) ; native 105
(assert let199) ; native 106
(assert let195) ; native 107
(assert let193) ; native 108
(assert let187) ; native 109
(assert let184) ; native 110
(assert let180) ; native 111
(assert let176) ; native 112
(assert let170) ; native 113
(assert let167) ; native 114
(assert let163) ; native 115
(assert let159) ; native 116
(assert let155) ; native 117
(assert let152) ; native 118
(assert let149) ; native 119
(assert let147) ; native 120
(assert let144) ; native 121
(assert let138) ; native 122
(assert let133) ; native 123
(assert let126) ; native 124
(assert let122) ; native 125
(assert let116) ; native 126
(assert let111) ; native 127
(assert let108) ; native 128
(assert let105) ; native 129
(assert let102) ; native 130
(assert let96) ; native 131
(assert let91) ; native 132
(assert let87) ; native 133
(assert let81) ; native 134
(assert let78) ; native 135
(assert let72) ; native 136
(assert let68) ; native 137
(assert let65) ; native 138
(assert let59) ; native 139
(assert let56) ; native 140
(assert let50) ; native 141
(assert let43) ; native 142
(assert (not let32)) ; native 143
; selector definitions
(assert (= sel_1 (ite let1 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
(assert (= sel_3 (ite let4 1 0))) ; def sel_3
(assert (= sel_4 (ite let7 1 0))) ; def sel_4
(assert (= sel_5 (ite let6 1 0))) ; def sel_5
(assert (= sel_6 (ite let8 1 0))) ; def sel_6
(assert (= sel_7 (ite let12 1 0))) ; def sel_7
(assert (= sel_8 (ite let3 1 0))) ; def sel_8
(assert (= sel_9 (ite let17 1 0))) ; def sel_9
(assert (= sel_10 (ite let16 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let39!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let38!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let128!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let177!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let73!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let185!p let209!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let47!p let207!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let164!p let205!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let118!p let203!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let123!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let198!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let194!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let192!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let186!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let183!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let179!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let175!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let169!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let166!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let162!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let158!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let154!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let151!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let148!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let146!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let143!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let137!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let132!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let125!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let121!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let115!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let110!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let107!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let104!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let101!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let95!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let90!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let86!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let80!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let77!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let71!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let67!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let64!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let58!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let55!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let49!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let42!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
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
(check-sat)
(exit)
