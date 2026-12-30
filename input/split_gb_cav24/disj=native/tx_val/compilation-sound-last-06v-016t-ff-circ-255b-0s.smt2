; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-06v-016t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 23/23/23/23 disj 0/0/0/0 neg 1/0/1/0 other 48/0/48/0; selectors 6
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
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun f () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun e () Bool)
(declare-fun return_n3 () Int)
(declare-fun mul_n23 () Int)
(declare-fun is_zero_n19 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n21 () Int)
(declare-fun is_zero_n12 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n20 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n15 () Int)
(declare-fun c_n2 () Int)
(declare-fun mul_n16 () Int)
(declare-fun is_zero_inv_n18 () Int)
(declare-fun mul_n17 () Int)
(declare-fun f_n5 () Int)
(declare-fun d_n1 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n13 () Int)
(declare-fun e_n6 () Int)
(declare-fun a_n0 () Int)
(declare-fun is_zero_inv_n11 () Int)
(declare-fun mul_n7 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool f)
(define-fun let3 () Bool (or let2 let1 let0))
(define-fun let4 () Bool (not let3))
(define-fun let5 () Bool d)
(define-fun let6 () Bool c)
(define-fun let7 () Bool (= let6 let5))
(define-fun let8 () Bool e)
(define-fun let9 () Bool (ite let8 let2 let3))
(define-fun let10 () Bool (or let1 let0 let6 let8 let1 let2 let5 let0 let5 let6 let8))
(define-fun let11 () Bool (ite let7 let10 let9))
(define-fun let12 () Bool (or let11 let7))
(define-fun let13 () Bool (ite let9 let3 let12))
(define-fun let14 () Bool (=> let13 let12))
(define-fun let15 () Bool (ite let14 let2 let4))
(define-fun let16 () Bool (or let10 let13 let6 let14))
(define-fun let17 () Bool (not let16))
(define-fun let18 () Bool (or let9 let0 let4))
(define-fun let19 () Bool (=> let18 let10))
(define-fun let20 () Bool (ite let18 let19 let17))
(define-fun let21 () Bool (and let20 let15))
(define-fun let22 () Int return_n3)
(define-fun let23 () Int 1)
(define-fun let24 () Bool (= (mod (- let23 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Bool (= let24 let21))
(define-fun let26 () Int 0)
(define-fun let27 () Bool (= (mod (- let26 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (or let24 let27))
(define-fun let29 () Bool (and let28 let25))
(define-fun let30 () Int mul_n23)
(define-fun let31 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let32 () Int is_zero_n19)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Int mul_n22)
(define-fun let35 () Int (* let34 let31))
(define-fun let36 () Int (+ let35 let33 let23))
(define-fun let37 () Int mul_n21)
(define-fun let38 () Int (* let37 let31))
(define-fun let39 () Int (+ let38 let23))
(define-fun let40 () Int (* let39 let36))
(define-fun let41 () Bool (= (mod (- let40 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int is_zero_n12)
(define-fun let43 () Int (* let39 let42))
(define-fun let44 () Bool (= (mod (- let43 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int mul_n8)
(define-fun let46 () Int (* let45 let31))
(define-fun let47 () Int (+ let46 let23))
(define-fun let48 () Int mul_n20)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Bool (= (mod (- let49 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int b_n4)
(define-fun let52 () Int (* let51 let31))
(define-fun let53 () Int (+ let52 let23))
(define-fun let54 () Int mul_n10)
(define-fun let55 () Int (* let54 let31))
(define-fun let56 () Int (+ let45 let55))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Bool (= (mod (- let57 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int 3)
(define-fun let60 () Int mul_n14)
(define-fun let61 () Int (* let60 let31))
(define-fun let62 () Int (* let42 let31))
(define-fun let63 () Int mul_n15)
(define-fun let64 () Int c_n2)
(define-fun let65 () Int mul_n16)
(define-fun let66 () Int (* let65 let31))
(define-fun let67 () Int (+ let66 let64 let63 let62 let61 let59))
(define-fun let68 () Int (* let32 let67))
(define-fun let69 () Bool (= (mod (- let68 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (+ let33 let23))
(define-fun let71 () Int is_zero_inv_n18)
(define-fun let72 () Int (* let71 let67))
(define-fun let73 () Bool (= (mod (- let72 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int mul_n17)
(define-fun let75 () Int f_n5)
(define-fun let76 () Int (+ let46 let75))
(define-fun let77 () Int (+ let66 let23))
(define-fun let78 () Int (* let77 let76))
(define-fun let79 () Bool (= (mod (- let78 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (+ let61 let63 let23))
(define-fun let81 () Int (* let80 let60))
(define-fun let82 () Bool (= (mod (- let81 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (+ let46 let60))
(define-fun let84 () Int (+ let46 let54 let23))
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Bool (= (mod (- let85 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int d_n1)
(define-fun let88 () Int mul_n9)
(define-fun let89 () Int (* let88 let31))
(define-fun let90 () Int (+ let89 let64 let87))
(define-fun let91 () Int mul_n13)
(define-fun let92 () Int (* let91 let31))
(define-fun let93 () Int (+ let45 let92 let55))
(define-fun let94 () Int (* let93 let90))
(define-fun let95 () Bool (= (mod (- let94 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (+ let62 let45 let55))
(define-fun let97 () Int (* let87 let31))
(define-fun let98 () Int (* let64 let31))
(define-fun let99 () Int (+ let88 let98 let97 let23))
(define-fun let100 () Int (* let99 let96))
(define-fun let101 () Bool (= (mod (- let100 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int 2)
(define-fun let103 () Int e_n6)
(define-fun let104 () Int (* let103 let102))
(define-fun let105 () Int (* let87 let102))
(define-fun let106 () Int (* let51 let102))
(define-fun let107 () Int (* let64 let102))
(define-fun let108 () Int a_n0)
(define-fun let109 () Int (* let108 let102))
(define-fun let110 () Int (+ let109 let75 let107 let106 let105 let104))
(define-fun let111 () Int (* let42 let110))
(define-fun let112 () Bool (= (mod (- let111 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (+ let62 let23))
(define-fun let114 () Int is_zero_inv_n11)
(define-fun let115 () Int (* let114 let110))
(define-fun let116 () Bool (= (mod (- let115 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (+ let45 let75 let31))
(define-fun let118 () Int (* let103 let117))
(define-fun let119 () Bool (= (mod (- let118 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let107 let87))
(define-fun let121 () Bool (= (mod (- let120 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int mul_n7)
(define-fun let123 () Int (* let122 let53))
(define-fun let124 () Bool (= (mod (- let123 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let108 let31))
(define-fun let126 () Int (+ let125 let23))
(define-fun let127 () Int (* let75 let31))
(define-fun let128 () Int (+ let127 let23))
(define-fun let129 () Int (* let128 let126))
(define-fun let130 () Bool (= (mod (- let129 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (and let130 let124 let121 let119 let116 let112 let101 let95 let86 let82 let79 let73 let69 let58 let50 let44 let41))
(define-fun let132 () Int (ite let1 let23 let26))
(define-fun let133 () Bool (= (mod (- let108 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (ite let5 let23 let26))
(define-fun let135 () Bool (= (mod (- let87 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (ite let0 let23 let26))
(define-fun let137 () Bool (= (mod (- let51 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (ite let6 let23 let26))
(define-fun let139 () Bool (= (mod (- let64 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (ite let8 let23 let26))
(define-fun let141 () Bool (= (mod (- let103 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (ite let2 let23 let26))
(define-fun let143 () Bool (= (mod (- let75 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Bool (and let143 let141 let139 let137 let135 let133))
(define-fun let145 () Bool (and let144 let131))
(define-fun let146 () Bool (=> let145 let29))
(define-fun let147 () Bool (not let146))
(define-fun let75!p () (Poly Int) (PConst f_n5))
(define-fun let23!p () (Poly Int) (PConst 1))
(define-fun let26!p () (Poly Int) (PConst 0))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_1) let23!p) (PMul (PSub (PConst 1) (PConst sel_1)) let26!p)))
(define-fun let103!p () (Poly Int) (PConst e_n6))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_2) let23!p) (PMul (PSub (PConst 1) (PConst sel_2)) let26!p)))
(define-fun let64!p () (Poly Int) (PConst c_n2))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_3) let23!p) (PMul (PSub (PConst 1) (PConst sel_3)) let26!p)))
(define-fun let51!p () (Poly Int) (PConst b_n4))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_4) let23!p) (PMul (PSub (PConst 1) (PConst sel_4)) let26!p)))
(define-fun let87!p () (Poly Int) (PConst d_n1))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_5) let23!p) (PMul (PSub (PConst 1) (PConst sel_5)) let26!p)))
(define-fun let108!p () (Poly Int) (PConst a_n0))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_6) let23!p) (PMul (PSub (PConst 1) (PConst sel_6)) let26!p)))
(define-fun let31!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let127!p () (Poly Int) (PMul let75!p let31!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let23!p))
(define-fun let125!p () (Poly Int) (PMul let108!p let31!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let23!p))
(define-fun let129!p () (Poly Int) (PMul let128!p let126!p))
(define-fun let122!p () (Poly Int) (PConst mul_n7))
(define-fun let52!p () (Poly Int) (PMul let51!p let31!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let23!p))
(define-fun let123!p () (Poly Int) (PMul let122!p let53!p))
(define-fun let45!p () (Poly Int) (PConst mul_n8))
(define-fun let102!p () (Poly Int) (PConst 2))
(define-fun let107!p () (Poly Int) (PMul let64!p let102!p))
(define-fun let120!p () (Poly Int) (PMul let107!p let87!p))
(define-fun let88!p () (Poly Int) (PConst mul_n9))
(define-fun let117!p () (Poly Int) (PAdd (PAdd let45!p let75!p) let31!p))
(define-fun let118!p () (Poly Int) (PMul let103!p let117!p))
(define-fun let54!p () (Poly Int) (PConst mul_n10))
(define-fun let114!p () (Poly Int) (PConst is_zero_inv_n11))
(define-fun let109!p () (Poly Int) (PMul let108!p let102!p))
(define-fun let106!p () (Poly Int) (PMul let51!p let102!p))
(define-fun let105!p () (Poly Int) (PMul let87!p let102!p))
(define-fun let104!p () (Poly Int) (PMul let103!p let102!p))
(define-fun let110!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let109!p let75!p) let107!p) let106!p) let105!p) let104!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let110!p))
(define-fun let42!p () (Poly Int) (PConst is_zero_n12))
(define-fun let62!p () (Poly Int) (PMul let42!p let31!p))
(define-fun let113!p () (Poly Int) (PAdd let62!p let23!p))
(define-fun let111!p () (Poly Int) (PMul let42!p let110!p))
(define-fun let98!p () (Poly Int) (PMul let64!p let31!p))
(define-fun let97!p () (Poly Int) (PMul let87!p let31!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd (PAdd let88!p let98!p) let97!p) let23!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let31!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd let62!p let45!p) let55!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let96!p))
(define-fun let91!p () (Poly Int) (PConst mul_n13))
(define-fun let92!p () (Poly Int) (PMul let91!p let31!p))
(define-fun let93!p () (Poly Int) (PAdd (PAdd let45!p let92!p) let55!p))
(define-fun let89!p () (Poly Int) (PMul let88!p let31!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd let89!p let64!p) let87!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let90!p))
(define-fun let60!p () (Poly Int) (PConst mul_n14))
(define-fun let46!p () (Poly Int) (PMul let45!p let31!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd let46!p let54!p) let23!p))
(define-fun let83!p () (Poly Int) (PAdd let46!p let60!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let63!p () (Poly Int) (PConst mul_n15))
(define-fun let61!p () (Poly Int) (PMul let60!p let31!p))
(define-fun let80!p () (Poly Int) (PAdd (PAdd let61!p let63!p) let23!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let60!p))
(define-fun let65!p () (Poly Int) (PConst mul_n16))
(define-fun let66!p () (Poly Int) (PMul let65!p let31!p))
(define-fun let77!p () (Poly Int) (PAdd let66!p let23!p))
(define-fun let76!p () (Poly Int) (PAdd let46!p let75!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let76!p))
(define-fun let74!p () (Poly Int) (PConst mul_n17))
(define-fun let71!p () (Poly Int) (PConst is_zero_inv_n18))
(define-fun let59!p () (Poly Int) (PConst 3))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let66!p let64!p) let63!p) let62!p) let61!p) let59!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let67!p))
(define-fun let32!p () (Poly Int) (PConst is_zero_n19))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let70!p () (Poly Int) (PAdd let33!p let23!p))
(define-fun let68!p () (Poly Int) (PMul let32!p let67!p))
(define-fun let56!p () (Poly Int) (PAdd let45!p let55!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let48!p () (Poly Int) (PConst mul_n20))
(define-fun let47!p () (Poly Int) (PAdd let46!p let23!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let47!p))
(define-fun let37!p () (Poly Int) (PConst mul_n21))
(define-fun let38!p () (Poly Int) (PMul let37!p let31!p))
(define-fun let39!p () (Poly Int) (PAdd let38!p let23!p))
(define-fun let43!p () (Poly Int) (PMul let39!p let42!p))
(define-fun let34!p () (Poly Int) (PConst mul_n22))
(define-fun let35!p () (Poly Int) (PMul let34!p let31!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let35!p let33!p) let23!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let36!p))
(define-fun let30!p () (Poly Int) (PConst mul_n23))
; native part
(assert (>= return_n3 0)) ; native 0
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n23 0)) ; native 2
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= is_zero_n19 0)) ; native 4
(assert (< is_zero_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n22 0)) ; native 6
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n21 0)) ; native 8
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= is_zero_n12 0)) ; native 10
(assert (< is_zero_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n8 0)) ; native 12
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n20 0)) ; native 14
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_n4 0)) ; native 16
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n10 0)) ; native 18
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n14 0)) ; native 20
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n15 0)) ; native 22
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= c_n2 0)) ; native 24
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n16 0)) ; native 26
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= is_zero_inv_n18 0)) ; native 28
(assert (< is_zero_inv_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n17 0)) ; native 30
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= f_n5 0)) ; native 32
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= d_n1 0)) ; native 34
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n9 0)) ; native 36
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n13 0)) ; native 38
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= e_n6 0)) ; native 40
(assert (< e_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_n0 0)) ; native 42
(assert (< a_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= is_zero_inv_n11 0)) ; native 44
(assert (< is_zero_inv_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n7 0)) ; native 46
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let143) ; native 48
(assert let141) ; native 49
(assert let139) ; native 50
(assert let137) ; native 51
(assert let135) ; native 52
(assert let133) ; native 53
(assert let130) ; native 54
(assert let124) ; native 55
(assert let121) ; native 56
(assert let119) ; native 57
(assert let116) ; native 58
(assert let112) ; native 59
(assert let101) ; native 60
(assert let95) ; native 61
(assert let86) ; native 62
(assert let82) ; native 63
(assert let79) ; native 64
(assert let73) ; native 65
(assert let69) ; native 66
(assert let58) ; native 67
(assert let50) ; native 68
(assert let44) ; native 69
(assert let41) ; native 70
(assert (not let29)) ; native 71
; selector definitions
(assert (= sel_1 (ite let2 1 0))) ; def sel_1
(assert (= sel_2 (ite let8 1 0))) ; def sel_2
(assert (= sel_3 (ite let6 1 0))) ; def sel_3
(assert (= sel_4 (ite let0 1 0))) ; def sel_4
(assert (= sel_5 (ite let5 1 0))) ; def sel_5
(assert (= sel_6 (ite let1 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let75!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let103!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let64!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let51!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let87!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let108!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let129!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let123!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let120!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let118!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let115!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let111!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let100!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let94!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let85!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let81!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let78!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let72!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let68!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let57!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let49!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let43!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let40!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
