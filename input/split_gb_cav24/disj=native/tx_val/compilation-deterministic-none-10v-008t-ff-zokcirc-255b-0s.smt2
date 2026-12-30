; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-10v-008t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 42/42/42/42 disj 0/0/0/0 neg 1/1/1/1 other 104/0/104/0; selectors 0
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
(declare-fun return_n0_alt () Int)
(declare-fun mul_n11_alt () Int)
(declare-fun mul_n25_alt () Int)
(declare-fun mul_n20_alt () Int)
(declare-fun mul_n24_alt () Int)
(declare-fun mul_n23_alt () Int)
(declare-fun g_n9_alt () Int)
(declare-fun e_n2_alt () Int)
(declare-fun mul_n22_alt () Int)
(declare-fun i_n5_alt () Int)
(declare-fun mul_n21_alt () Int)
(declare-fun h_n7_alt () Int)
(declare-fun a_n10_alt () Int)
(declare-fun j_n3_alt () Int)
(declare-fun mul_n19_alt () Int)
(declare-fun c_n6_alt () Int)
(declare-fun mul_n18_alt () Int)
(declare-fun b_n8_alt () Int)
(declare-fun mul_n17_alt () Int)
(declare-fun mul_n13_alt () Int)
(declare-fun mul_n16_alt () Int)
(declare-fun mul_n14_alt () Int)
(declare-fun mul_n15_alt () Int)
(declare-fun d_n4_alt () Int)
(declare-fun mul_n12_alt () Int)
(declare-fun f_n1_alt () Int)
(declare-fun return_n0 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n25 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n23 () Int)
(declare-fun g_n9 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n22 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n21 () Int)
(declare-fun h_n7 () Int)
(declare-fun a_n10 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n19 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n18 () Int)
(declare-fun b_n8 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n15 () Int)
(declare-fun d_n4 () Int)
(declare-fun mul_n12 () Int)
(declare-fun f_n1 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n0_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int mul_n11_alt)
(define-fun let6 () Int mul_n25_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int mul_n20_alt)
(define-fun let10 () Int (* let9 let1))
(define-fun let11 () Int (+ let10 let0))
(define-fun let12 () Int mul_n24_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int mul_n23_alt)
(define-fun let16 () Int (* let15 let1))
(define-fun let17 () Int (+ let16 let0))
(define-fun let18 () Int g_n9_alt)
(define-fun let19 () Int (* let18 let1))
(define-fun let20 () Int (+ let19 let0))
(define-fun let21 () Int (* let20 let17))
(define-fun let22 () Bool (= (mod (- let21 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int e_n2_alt)
(define-fun let24 () Int mul_n22_alt)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Bool (= (mod (- let25 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int i_n5_alt)
(define-fun let28 () Int mul_n21_alt)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Bool (= (mod (- let29 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int h_n7_alt)
(define-fun let32 () Int a_n10_alt)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int j_n3_alt)
(define-fun let36 () Int mul_n19_alt)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Bool (= (mod (- let37 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int c_n6_alt)
(define-fun let40 () Int mul_n18_alt)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Bool (= (mod (- let41 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int b_n8_alt)
(define-fun let44 () Int mul_n17_alt)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int mul_n13_alt)
(define-fun let48 () Int mul_n16_alt)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Bool (= (mod (- let49 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int mul_n14_alt)
(define-fun let52 () Int (* let51 let1))
(define-fun let53 () Int (+ let52 let0))
(define-fun let54 () Int mul_n15_alt)
(define-fun let55 () Int (* let54 let1))
(define-fun let56 () Int (+ let55 let0))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Bool (= (mod (- let57 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let35 let1))
(define-fun let60 () Int (+ let59 let0))
(define-fun let61 () Int d_n4_alt)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Bool (= (mod (- let62 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let61 let1))
(define-fun let65 () Int (+ let64 let0))
(define-fun let66 () Int (* let32 let65))
(define-fun let67 () Bool (= (mod (- let66 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int mul_n12_alt)
(define-fun let69 () Int (* let68 let43))
(define-fun let70 () Bool (= (mod (- let69 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int f_n1_alt)
(define-fun let72 () Int (* let71 let39))
(define-fun let73 () Bool (= (mod (- let72 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let27 let1))
(define-fun let75 () Int (+ let74 let0))
(define-fun let76 () Int (* let23 let75))
(define-fun let77 () Bool (= (mod (- let76 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (and let77 let73 let70 let67 let63 let58 let50 let46 let42 let38 let34 let30 let26 let22 let14 let8))
(define-fun let79 () Int return_n0)
(define-fun let80 () Int (* let79 let1))
(define-fun let81 () Int (+ let80 let0))
(define-fun let82 () Int mul_n11)
(define-fun let83 () Int mul_n25)
(define-fun let84 () Int (* let83 let82))
(define-fun let85 () Bool (= (mod (- let84 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int mul_n20)
(define-fun let87 () Int (* let86 let1))
(define-fun let88 () Int (+ let87 let0))
(define-fun let89 () Int mul_n24)
(define-fun let90 () Int (* let89 let88))
(define-fun let91 () Bool (= (mod (- let90 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int mul_n23)
(define-fun let93 () Int (* let92 let1))
(define-fun let94 () Int (+ let93 let0))
(define-fun let95 () Int g_n9)
(define-fun let96 () Int (* let95 let1))
(define-fun let97 () Int (+ let96 let0))
(define-fun let98 () Int (* let97 let94))
(define-fun let99 () Bool (= (mod (- let98 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int e_n2)
(define-fun let101 () Int mul_n22)
(define-fun let102 () Int (* let101 let100))
(define-fun let103 () Bool (= (mod (- let102 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int i_n5)
(define-fun let105 () Int mul_n21)
(define-fun let106 () Int (* let105 let104))
(define-fun let107 () Bool (= (mod (- let106 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int h_n7)
(define-fun let109 () Int a_n10)
(define-fun let110 () Int (* let109 let108))
(define-fun let111 () Bool (= (mod (- let110 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int j_n3)
(define-fun let113 () Int mul_n19)
(define-fun let114 () Int (* let113 let112))
(define-fun let115 () Bool (= (mod (- let114 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int c_n6)
(define-fun let117 () Int mul_n18)
(define-fun let118 () Int (* let117 let116))
(define-fun let119 () Bool (= (mod (- let118 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int b_n8)
(define-fun let121 () Int mul_n17)
(define-fun let122 () Int (* let121 let120))
(define-fun let123 () Bool (= (mod (- let122 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int mul_n13)
(define-fun let125 () Int mul_n16)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Bool (= (mod (- let126 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int mul_n14)
(define-fun let129 () Int (* let128 let1))
(define-fun let130 () Int (+ let129 let0))
(define-fun let131 () Int mul_n15)
(define-fun let132 () Int (* let131 let1))
(define-fun let133 () Int (+ let132 let0))
(define-fun let134 () Int (* let133 let130))
(define-fun let135 () Bool (= (mod (- let134 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let112 let1))
(define-fun let137 () Int (+ let136 let0))
(define-fun let138 () Int d_n4)
(define-fun let139 () Int (* let138 let137))
(define-fun let140 () Bool (= (mod (- let139 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let138 let1))
(define-fun let142 () Int (+ let141 let0))
(define-fun let143 () Int (* let109 let142))
(define-fun let144 () Bool (= (mod (- let143 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int mul_n12)
(define-fun let146 () Int (* let145 let120))
(define-fun let147 () Bool (= (mod (- let146 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int f_n1)
(define-fun let149 () Int (* let148 let116))
(define-fun let150 () Bool (= (mod (- let149 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let104 let1))
(define-fun let152 () Int (+ let151 let0))
(define-fun let153 () Int (* let100 let152))
(define-fun let154 () Bool (= (mod (- let153 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Bool (and let154 let150 let147 let144 let140 let135 let127 let123 let119 let115 let111 let107 let103 let99 let91 let85))
(define-fun let156 () Bool (= (mod (- let79 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (not let156))
(define-fun let158 () Bool (= (mod (- let104 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Bool (= (mod (- let120 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Bool (= (mod (- let112 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Bool (= (mod (- let116 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Bool (= (mod (- let100 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Bool (= (mod (- let109 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Bool (= (mod (- let138 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Bool (= (mod (- let95 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Bool (= (mod (- let148 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Bool (= (mod (- let108 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Bool (and let167 let166 let165 let164 let163 let162 let161 let160 let159 let158))
(define-fun let169 () Bool (and let168 let157 let155 let78))
(define-fun let108!p () (Poly Int) (PConst h_n7))
(define-fun let31!p () (Poly Int) (PConst h_n7_alt))
(define-fun let148!p () (Poly Int) (PConst f_n1))
(define-fun let71!p () (Poly Int) (PConst f_n1_alt))
(define-fun let95!p () (Poly Int) (PConst g_n9))
(define-fun let18!p () (Poly Int) (PConst g_n9_alt))
(define-fun let138!p () (Poly Int) (PConst d_n4))
(define-fun let61!p () (Poly Int) (PConst d_n4_alt))
(define-fun let109!p () (Poly Int) (PConst a_n10))
(define-fun let32!p () (Poly Int) (PConst a_n10_alt))
(define-fun let100!p () (Poly Int) (PConst e_n2))
(define-fun let23!p () (Poly Int) (PConst e_n2_alt))
(define-fun let116!p () (Poly Int) (PConst c_n6))
(define-fun let39!p () (Poly Int) (PConst c_n6_alt))
(define-fun let112!p () (Poly Int) (PConst j_n3))
(define-fun let35!p () (Poly Int) (PConst j_n3_alt))
(define-fun let120!p () (Poly Int) (PConst b_n8))
(define-fun let43!p () (Poly Int) (PConst b_n8_alt))
(define-fun let104!p () (Poly Int) (PConst i_n5))
(define-fun let27!p () (Poly Int) (PConst i_n5_alt))
(define-fun let79!p () (Poly Int) (PConst return_n0))
(define-fun let2!p () (Poly Int) (PConst return_n0_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let151!p () (Poly Int) (PMul let104!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let152!p () (Poly Int) (PAdd let151!p let0!p))
(define-fun let153!p () (Poly Int) (PMul let100!p let152!p))
(define-fun let82!p () (Poly Int) (PConst mul_n11))
(define-fun let149!p () (Poly Int) (PMul let148!p let116!p))
(define-fun let145!p () (Poly Int) (PConst mul_n12))
(define-fun let146!p () (Poly Int) (PMul let145!p let120!p))
(define-fun let124!p () (Poly Int) (PConst mul_n13))
(define-fun let141!p () (Poly Int) (PMul let138!p let1!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let0!p))
(define-fun let143!p () (Poly Int) (PMul let109!p let142!p))
(define-fun let128!p () (Poly Int) (PConst mul_n14))
(define-fun let136!p () (Poly Int) (PMul let112!p let1!p))
(define-fun let137!p () (Poly Int) (PAdd let136!p let0!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let137!p))
(define-fun let131!p () (Poly Int) (PConst mul_n15))
(define-fun let132!p () (Poly Int) (PMul let131!p let1!p))
(define-fun let133!p () (Poly Int) (PAdd let132!p let0!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let1!p))
(define-fun let130!p () (Poly Int) (PAdd let129!p let0!p))
(define-fun let134!p () (Poly Int) (PMul let133!p let130!p))
(define-fun let125!p () (Poly Int) (PConst mul_n16))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let121!p () (Poly Int) (PConst mul_n17))
(define-fun let122!p () (Poly Int) (PMul let121!p let120!p))
(define-fun let117!p () (Poly Int) (PConst mul_n18))
(define-fun let118!p () (Poly Int) (PMul let117!p let116!p))
(define-fun let113!p () (Poly Int) (PConst mul_n19))
(define-fun let114!p () (Poly Int) (PMul let113!p let112!p))
(define-fun let86!p () (Poly Int) (PConst mul_n20))
(define-fun let110!p () (Poly Int) (PMul let109!p let108!p))
(define-fun let105!p () (Poly Int) (PConst mul_n21))
(define-fun let106!p () (Poly Int) (PMul let105!p let104!p))
(define-fun let101!p () (Poly Int) (PConst mul_n22))
(define-fun let102!p () (Poly Int) (PMul let101!p let100!p))
(define-fun let92!p () (Poly Int) (PConst mul_n23))
(define-fun let96!p () (Poly Int) (PMul let95!p let1!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let0!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let1!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let0!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let94!p))
(define-fun let89!p () (Poly Int) (PConst mul_n24))
(define-fun let87!p () (Poly Int) (PMul let86!p let1!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let0!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let88!p))
(define-fun let83!p () (Poly Int) (PConst mul_n25))
(define-fun let84!p () (Poly Int) (PMul let83!p let82!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let1!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let0!p))
(define-fun let74!p () (Poly Int) (PMul let27!p let1!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let0!p))
(define-fun let76!p () (Poly Int) (PMul let23!p let75!p))
(define-fun let5!p () (Poly Int) (PConst mul_n11_alt))
(define-fun let72!p () (Poly Int) (PMul let71!p let39!p))
(define-fun let68!p () (Poly Int) (PConst mul_n12_alt))
(define-fun let69!p () (Poly Int) (PMul let68!p let43!p))
(define-fun let47!p () (Poly Int) (PConst mul_n13_alt))
(define-fun let64!p () (Poly Int) (PMul let61!p let1!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let0!p))
(define-fun let66!p () (Poly Int) (PMul let32!p let65!p))
(define-fun let51!p () (Poly Int) (PConst mul_n14_alt))
(define-fun let59!p () (Poly Int) (PMul let35!p let1!p))
(define-fun let60!p () (Poly Int) (PAdd let59!p let0!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let54!p () (Poly Int) (PConst mul_n15_alt))
(define-fun let55!p () (Poly Int) (PMul let54!p let1!p))
(define-fun let56!p () (Poly Int) (PAdd let55!p let0!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let1!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let0!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let48!p () (Poly Int) (PConst mul_n16_alt))
(define-fun let49!p () (Poly Int) (PMul let48!p let47!p))
(define-fun let44!p () (Poly Int) (PConst mul_n17_alt))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let40!p () (Poly Int) (PConst mul_n18_alt))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let36!p () (Poly Int) (PConst mul_n19_alt))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let9!p () (Poly Int) (PConst mul_n20_alt))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let28!p () (Poly Int) (PConst mul_n21_alt))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let24!p () (Poly Int) (PConst mul_n22_alt))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let15!p () (Poly Int) (PConst mul_n23_alt))
(define-fun let19!p () (Poly Int) (PMul let18!p let1!p))
(define-fun let20!p () (Poly Int) (PAdd let19!p let0!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let1!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let0!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let17!p))
(define-fun let12!p () (Poly Int) (PConst mul_n24_alt))
(define-fun let10!p () (Poly Int) (PMul let9!p let1!p))
(define-fun let11!p () (Poly Int) (PAdd let10!p let0!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let6!p () (Poly Int) (PConst mul_n25_alt))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n0_alt 0)) ; native 0
(assert (< return_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n11_alt 0)) ; native 2
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n25_alt 0)) ; native 4
(assert (< mul_n25_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n20_alt 0)) ; native 6
(assert (< mul_n20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n24_alt 0)) ; native 8
(assert (< mul_n24_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n23_alt 0)) ; native 10
(assert (< mul_n23_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= g_n9_alt 0)) ; native 12
(assert (< g_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= e_n2_alt 0)) ; native 14
(assert (< e_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n22_alt 0)) ; native 16
(assert (< mul_n22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= i_n5_alt 0)) ; native 18
(assert (< i_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n21_alt 0)) ; native 20
(assert (< mul_n21_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= h_n7_alt 0)) ; native 22
(assert (< h_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_n10_alt 0)) ; native 24
(assert (< a_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= j_n3_alt 0)) ; native 26
(assert (< j_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n19_alt 0)) ; native 28
(assert (< mul_n19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n6_alt 0)) ; native 30
(assert (< c_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n18_alt 0)) ; native 32
(assert (< mul_n18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n8_alt 0)) ; native 34
(assert (< b_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n17_alt 0)) ; native 36
(assert (< mul_n17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n13_alt 0)) ; native 38
(assert (< mul_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n16_alt 0)) ; native 40
(assert (< mul_n16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n14_alt 0)) ; native 42
(assert (< mul_n14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n15_alt 0)) ; native 44
(assert (< mul_n15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= d_n4_alt 0)) ; native 46
(assert (< d_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n12_alt 0)) ; native 48
(assert (< mul_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= f_n1_alt 0)) ; native 50
(assert (< f_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= return_n0 0)) ; native 52
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n11 0)) ; native 54
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= mul_n25 0)) ; native 56
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n20 0)) ; native 58
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= mul_n24 0)) ; native 60
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= mul_n23 0)) ; native 62
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= g_n9 0)) ; native 64
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= e_n2 0)) ; native 66
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= mul_n22 0)) ; native 68
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= i_n5 0)) ; native 70
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= mul_n21 0)) ; native 72
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= h_n7 0)) ; native 74
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_n10 0)) ; native 76
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= j_n3 0)) ; native 78
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= mul_n19 0)) ; native 80
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= c_n6 0)) ; native 82
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= mul_n18 0)) ; native 84
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_n8 0)) ; native 86
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= mul_n17 0)) ; native 88
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= mul_n13 0)) ; native 90
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= mul_n16 0)) ; native 92
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= mul_n14 0)) ; native 94
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= mul_n15 0)) ; native 96
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= d_n4 0)) ; native 98
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= mul_n12 0)) ; native 100
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= f_n1 0)) ; native 102
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert let167) ; native 104
(assert let166) ; native 105
(assert let165) ; native 106
(assert let164) ; native 107
(assert let163) ; native 108
(assert let162) ; native 109
(assert let161) ; native 110
(assert let160) ; native 111
(assert let159) ; native 112
(assert let158) ; native 113
(assert let157) ; native 114
(assert let154) ; native 115
(assert let150) ; native 116
(assert let147) ; native 117
(assert let144) ; native 118
(assert let140) ; native 119
(assert let135) ; native 120
(assert let127) ; native 121
(assert let123) ; native 122
(assert let119) ; native 123
(assert let115) ; native 124
(assert let111) ; native 125
(assert let107) ; native 126
(assert let103) ; native 127
(assert let99) ; native 128
(assert let91) ; native 129
(assert let85) ; native 130
(assert let77) ; native 131
(assert let73) ; native 132
(assert let70) ; native 133
(assert let67) ; native 134
(assert let63) ; native 135
(assert let58) ; native 136
(assert let50) ; native 137
(assert let46) ; native 138
(assert let42) ; native 139
(assert let38) ; native 140
(assert let34) ; native 141
(assert let30) ; native 142
(assert let26) ; native 143
(assert let22) ; native 144
(assert let14) ; native 145
(assert let8) ; native 146
; algebraic part
(assert (eqmodP1 let108!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let148!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let95!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let138!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let109!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let100!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let116!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let112!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let120!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let104!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (not (eqmodP1 let79!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 114
(assert (eqmodP1 let153!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let149!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let146!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let143!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let139!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let134!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let126!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let122!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let118!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let114!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let110!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let106!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let102!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let98!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let90!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let84!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let76!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let72!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let69!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let66!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let62!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let57!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let49!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let45!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let41!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let37!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let33!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let29!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let25!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let21!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let13!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let7!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(check-sat)
(exit)
