; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-04v-016t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/0/1/0 other 60/0/60/0; selectors 4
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
(declare-fun d () Bool)
(declare-fun a () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun return_n2 () Int)
(declare-fun mul_n18 () Int)
(declare-fun mul_n30 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n29 () Int)
(declare-fun mul_n28 () Int)
(declare-fun mul_n6 () Int)
(declare-fun mul_n5 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n27 () Int)
(declare-fun mul_n26 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n25 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n11 () Int)
(declare-fun a_n4 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n19 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n14 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n7 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool d)
(define-fun let1 () Bool a)
(define-fun let2 () Bool c)
(define-fun let3 () Bool (=> let1 let2))
(define-fun let4 () Bool b)
(define-fun let5 () Bool (ite let4 let1 let3))
(define-fun let6 () Bool (and let5 let0 let4))
(define-fun let7 () Bool (ite let0 let6 let5))
(define-fun let8 () Bool (= let2 let7))
(define-fun let9 () Bool (ite let7 let8 let1))
(define-fun let10 () Bool (=> let1 let9))
(define-fun let11 () Bool (ite let4 let6 let6))
(define-fun let12 () Bool (and let11 let3 let11))
(define-fun let13 () Bool (ite let12 let10 let5))
(define-fun let14 () Bool (and let13 let10))
(define-fun let15 () Bool (and let14 let0))
(define-fun let16 () Bool (and let8 let3 let8 let9 let3 let6 let9 let2 let7 let5 let11))
(define-fun let17 () Bool (ite let13 let16 let14))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Bool (or let18 let15))
(define-fun let20 () Int return_n2)
(define-fun let21 () Int 1)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Bool (= let22 let19))
(define-fun let24 () Int 0)
(define-fun let25 () Bool (= (mod (- let24 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (or let22 let25))
(define-fun let27 () Bool (and let26 let23))
(define-fun let28 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let29 () Int (* let20 let28))
(define-fun let30 () Int (+ let29 let21))
(define-fun let31 () Int mul_n18)
(define-fun let32 () Int (* let31 let28))
(define-fun let33 () Int (+ let32 let21))
(define-fun let34 () Int mul_n30)
(define-fun let35 () Int (* let34 let28))
(define-fun let36 () Int mul_n17)
(define-fun let37 () Int mul_n15)
(define-fun let38 () Int mul_n29)
(define-fun let39 () Int (+ let38 let37 let36 let35))
(define-fun let40 () Int (* let39 let33))
(define-fun let41 () Bool (= (mod (- let40 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int 2)
(define-fun let43 () Int (* let36 let42))
(define-fun let44 () Int (* let38 let42))
(define-fun let45 () Int (+ let44 let43))
(define-fun let46 () Int (* let45 let37))
(define-fun let47 () Bool (= (mod (- let46 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let36 let28))
(define-fun let49 () Int mul_n28)
(define-fun let50 () Int (+ let49 let48))
(define-fun let51 () Int mul_n6)
(define-fun let52 () Int mul_n5)
(define-fun let53 () Int (* let52 let28))
(define-fun let54 () Int mul_n16)
(define-fun let55 () Int (+ let54 let53 let51 let21))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Bool (= (mod (- let56 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int mul_n8)
(define-fun let59 () Int mul_n27)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Bool (= (mod (- let60 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (+ let53 let51 let21))
(define-fun let63 () Int mul_n26)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Bool (= (mod (- let64 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int mul_n9)
(define-fun let67 () Int (+ let66 let53 let51 let21))
(define-fun let68 () Int mul_n25)
(define-fun let69 () Int (* let68 let67))
(define-fun let70 () Bool (= (mod (- let69 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int c_n1)
(define-fun let72 () Int mul_n24)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Bool (= (mod (- let73 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int mul_n11)
(define-fun let76 () Int a_n4)
(define-fun let77 () Int (+ let76 let75))
(define-fun let78 () Int mul_n23)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Bool (= (mod (- let79 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int mul_n22)
(define-fun let82 () Int (* let81 let58))
(define-fun let83 () Bool (= (mod (- let82 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (+ let53 let21))
(define-fun let85 () Int mul_n21)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Bool (= (mod (- let86 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int mul_n20)
(define-fun let89 () Int (* let88 let77))
(define-fun let90 () Bool (= (mod (- let89 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let51 let28))
(define-fun let92 () Int (* let66 let28))
(define-fun let93 () Int (* let71 let28))
(define-fun let94 () Int mul_n10)
(define-fun let95 () Int (+ let52 let94 let93 let92 let91))
(define-fun let96 () Int mul_n19)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Bool (= (mod (- let97 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let95 let84))
(define-fun let100 () Bool (= (mod (- let99 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int d_n0)
(define-fun let102 () Int (* let36 let101))
(define-fun let103 () Bool (= (mod (- let102 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int mul_n12)
(define-fun let105 () Int (* let104 let28))
(define-fun let106 () Int (+ let105 let21))
(define-fun let107 () Int (* let55 let106))
(define-fun let108 () Bool (= (mod (- let107 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (+ let105 let52 let91))
(define-fun let110 () Int (* let37 let109))
(define-fun let111 () Bool (= (mod (- let110 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int mul_n14)
(define-fun let113 () Int (* let112 let58))
(define-fun let114 () Bool (= (mod (- let113 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let58 let84))
(define-fun let116 () Bool (= (mod (- let115 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let75 let28))
(define-fun let118 () Int (* let76 let28))
(define-fun let119 () Int (+ let118 let117 let21))
(define-fun let120 () Int (* let76 let119))
(define-fun let121 () Bool (= (mod (- let120 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (+ let52 let94 let118 let93 let92 let91))
(define-fun let123 () Int (* let67 let122))
(define-fun let124 () Bool (= (mod (- let123 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let71 let42))
(define-fun let126 () Int (* let125 let67))
(define-fun let127 () Bool (= (mod (- let126 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (+ let58 let52 let91 let28))
(define-fun let129 () Int (* let101 let128))
(define-fun let130 () Bool (= (mod (- let129 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int b_n3)
(define-fun let132 () Int mul_n7)
(define-fun let133 () Int (* let132 let131))
(define-fun let134 () Bool (= (mod (- let133 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let62 let101))
(define-fun let136 () Bool (= (mod (- let135 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (+ let76 let52 let28))
(define-fun let138 () Int (* let131 let137))
(define-fun let139 () Bool (= (mod (- let138 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (+ let93 let21))
(define-fun let141 () Int (* let76 let140))
(define-fun let142 () Bool (= (mod (- let141 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Bool (and let142 let139 let136 let134 let130 let127 let124 let121 let116 let114 let111 let108 let103 let100 let98 let90 let87 let83 let80 let74 let70 let65 let61 let57 let47 let41))
(define-fun let144 () Int (ite let4 let21 let24))
(define-fun let145 () Bool (= (mod (- let131 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (ite let0 let21 let24))
(define-fun let147 () Bool (= (mod (- let101 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (ite let2 let21 let24))
(define-fun let149 () Bool (= (mod (- let71 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (ite let1 let21 let24))
(define-fun let151 () Bool (= (mod (- let76 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Bool (and let151 let149 let147 let145))
(define-fun let153 () Bool (and let152 let143))
(define-fun let154 () Bool (=> let153 let27))
(define-fun let155 () Bool (not let154))
(define-fun let76!p () (Poly Int) (PConst a_n4))
(define-fun let21!p () (Poly Int) (PConst 1))
(define-fun let24!p () (Poly Int) (PConst 0))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_1) let21!p) (PMul (PSub (PConst 1) (PConst sel_1)) let24!p)))
(define-fun let71!p () (Poly Int) (PConst c_n1))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_2) let21!p) (PMul (PSub (PConst 1) (PConst sel_2)) let24!p)))
(define-fun let101!p () (Poly Int) (PConst d_n0))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_3) let21!p) (PMul (PSub (PConst 1) (PConst sel_3)) let24!p)))
(define-fun let131!p () (Poly Int) (PConst b_n3))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_4) let21!p) (PMul (PSub (PConst 1) (PConst sel_4)) let24!p)))
(define-fun let28!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let93!p () (Poly Int) (PMul let71!p let28!p))
(define-fun let140!p () (Poly Int) (PAdd let93!p let21!p))
(define-fun let141!p () (Poly Int) (PMul let76!p let140!p))
(define-fun let52!p () (Poly Int) (PConst mul_n5))
(define-fun let137!p () (Poly Int) (PAdd (PAdd let76!p let52!p) let28!p))
(define-fun let138!p () (Poly Int) (PMul let131!p let137!p))
(define-fun let51!p () (Poly Int) (PConst mul_n6))
(define-fun let53!p () (Poly Int) (PMul let52!p let28!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let53!p let51!p) let21!p))
(define-fun let135!p () (Poly Int) (PMul let62!p let101!p))
(define-fun let132!p () (Poly Int) (PConst mul_n7))
(define-fun let133!p () (Poly Int) (PMul let132!p let131!p))
(define-fun let58!p () (Poly Int) (PConst mul_n8))
(define-fun let91!p () (Poly Int) (PMul let51!p let28!p))
(define-fun let128!p () (Poly Int) (PAdd (PAdd (PAdd let58!p let52!p) let91!p) let28!p))
(define-fun let129!p () (Poly Int) (PMul let101!p let128!p))
(define-fun let66!p () (Poly Int) (PConst mul_n9))
(define-fun let42!p () (Poly Int) (PConst 2))
(define-fun let125!p () (Poly Int) (PMul let71!p let42!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd let66!p let53!p) let51!p) let21!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let67!p))
(define-fun let94!p () (Poly Int) (PConst mul_n10))
(define-fun let118!p () (Poly Int) (PMul let76!p let28!p))
(define-fun let92!p () (Poly Int) (PMul let66!p let28!p))
(define-fun let122!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let94!p) let118!p) let93!p) let92!p) let91!p))
(define-fun let123!p () (Poly Int) (PMul let67!p let122!p))
(define-fun let75!p () (Poly Int) (PConst mul_n11))
(define-fun let117!p () (Poly Int) (PMul let75!p let28!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd let118!p let117!p) let21!p))
(define-fun let120!p () (Poly Int) (PMul let76!p let119!p))
(define-fun let104!p () (Poly Int) (PConst mul_n12))
(define-fun let84!p () (Poly Int) (PAdd let53!p let21!p))
(define-fun let115!p () (Poly Int) (PMul let58!p let84!p))
(define-fun let112!p () (Poly Int) (PConst mul_n14))
(define-fun let113!p () (Poly Int) (PMul let112!p let58!p))
(define-fun let37!p () (Poly Int) (PConst mul_n15))
(define-fun let105!p () (Poly Int) (PMul let104!p let28!p))
(define-fun let109!p () (Poly Int) (PAdd (PAdd let105!p let52!p) let91!p))
(define-fun let110!p () (Poly Int) (PMul let37!p let109!p))
(define-fun let54!p () (Poly Int) (PConst mul_n16))
(define-fun let55!p () (Poly Int) (PAdd (PAdd (PAdd let54!p let53!p) let51!p) let21!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let21!p))
(define-fun let107!p () (Poly Int) (PMul let55!p let106!p))
(define-fun let36!p () (Poly Int) (PConst mul_n17))
(define-fun let102!p () (Poly Int) (PMul let36!p let101!p))
(define-fun let31!p () (Poly Int) (PConst mul_n18))
(define-fun let95!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let52!p let94!p) let93!p) let92!p) let91!p))
(define-fun let99!p () (Poly Int) (PMul let95!p let84!p))
(define-fun let96!p () (Poly Int) (PConst mul_n19))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let88!p () (Poly Int) (PConst mul_n20))
(define-fun let77!p () (Poly Int) (PAdd let76!p let75!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let77!p))
(define-fun let85!p () (Poly Int) (PConst mul_n21))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let81!p () (Poly Int) (PConst mul_n22))
(define-fun let82!p () (Poly Int) (PMul let81!p let58!p))
(define-fun let78!p () (Poly Int) (PConst mul_n23))
(define-fun let79!p () (Poly Int) (PMul let78!p let77!p))
(define-fun let72!p () (Poly Int) (PConst mul_n24))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let68!p () (Poly Int) (PConst mul_n25))
(define-fun let69!p () (Poly Int) (PMul let68!p let67!p))
(define-fun let63!p () (Poly Int) (PConst mul_n26))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let59!p () (Poly Int) (PConst mul_n27))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let49!p () (Poly Int) (PConst mul_n28))
(define-fun let48!p () (Poly Int) (PMul let36!p let28!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let48!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let50!p))
(define-fun let38!p () (Poly Int) (PConst mul_n29))
(define-fun let44!p () (Poly Int) (PMul let38!p let42!p))
(define-fun let43!p () (Poly Int) (PMul let36!p let42!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let43!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let37!p))
(define-fun let34!p () (Poly Int) (PConst mul_n30))
(define-fun let35!p () (Poly Int) (PMul let34!p let28!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd (PAdd let38!p let37!p) let36!p) let35!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let28!p))
(define-fun let33!p () (Poly Int) (PAdd let32!p let21!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let33!p))
(define-fun let20!p () (Poly Int) (PConst return_n2))
(define-fun let29!p () (Poly Int) (PMul let20!p let28!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let21!p))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n18 0)) ; native 2
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n30 0)) ; native 4
(assert (< mul_n30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n17 0)) ; native 6
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n15 0)) ; native 8
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n29 0)) ; native 10
(assert (< mul_n29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n28 0)) ; native 12
(assert (< mul_n28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n6 0)) ; native 14
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n5 0)) ; native 16
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n16 0)) ; native 18
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n8 0)) ; native 20
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n27 0)) ; native 22
(assert (< mul_n27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n26 0)) ; native 24
(assert (< mul_n26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n9 0)) ; native 26
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n25 0)) ; native 28
(assert (< mul_n25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n1 0)) ; native 30
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n24 0)) ; native 32
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n11 0)) ; native 34
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_n4 0)) ; native 36
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n23 0)) ; native 38
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n22 0)) ; native 40
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n21 0)) ; native 42
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n20 0)) ; native 44
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n10 0)) ; native 46
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n19 0)) ; native 48
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= d_n0 0)) ; native 50
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= mul_n12 0)) ; native 52
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= mul_n14 0)) ; native 54
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_n3 0)) ; native 56
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= mul_n7 0)) ; native 58
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let151) ; native 60
(assert let149) ; native 61
(assert let147) ; native 62
(assert let145) ; native 63
(assert let142) ; native 64
(assert let139) ; native 65
(assert let136) ; native 66
(assert let134) ; native 67
(assert let130) ; native 68
(assert let127) ; native 69
(assert let124) ; native 70
(assert let121) ; native 71
(assert let116) ; native 72
(assert let114) ; native 73
(assert let111) ; native 74
(assert let108) ; native 75
(assert let103) ; native 76
(assert let100) ; native 77
(assert let98) ; native 78
(assert let90) ; native 79
(assert let87) ; native 80
(assert let83) ; native 81
(assert let80) ; native 82
(assert let74) ; native 83
(assert let70) ; native 84
(assert let65) ; native 85
(assert let61) ; native 86
(assert let57) ; native 87
(assert let47) ; native 88
(assert let41) ; native 89
(assert (not let27)) ; native 90
; selector definitions
(assert (= sel_1 (ite let1 1 0))) ; def sel_1
(assert (= sel_2 (ite let2 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let4 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let76!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let71!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let101!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let131!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let141!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let138!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let135!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let133!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let129!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let126!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let123!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let120!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let115!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let113!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let110!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let107!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let102!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let99!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let97!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let89!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let86!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let82!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let79!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let73!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let69!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let64!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let60!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let56!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let46!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let40!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
