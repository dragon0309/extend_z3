; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-12v-008t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/0/1/0 other 42/0/42/0; selectors 12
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
(declare-fun b () Bool)
(declare-fun d () Bool)
(declare-fun g () Bool)
(declare-fun a () Bool)
(declare-fun j () Bool)
(declare-fun f () Bool)
(declare-fun l () Bool)
(declare-fun e () Bool)
(declare-fun h () Bool)
(declare-fun c () Bool)
(declare-fun k () Bool)
(declare-fun return_n10 () Int)
(declare-fun mul_n19 () Int)
(declare-fun h_n9 () Int)
(declare-fun l_n12 () Int)
(declare-fun mul_n18 () Int)
(declare-fun j_n5 () Int)
(declare-fun c_n8 () Int)
(declare-fun mul_n17 () Int)
(declare-fun e_n4 () Int)
(declare-fun mul_n16 () Int)
(declare-fun k_n3 () Int)
(declare-fun is_zero_inv_n20 () Int)
(declare-fun f_n2 () Int)
(declare-fun i_n7 () Int)
(declare-fun mul_n15 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n14 () Int)
(declare-fun a_n1 () Int)
(declare-fun g_n0 () Int)
(declare-fun b_n11 () Int)
(declare-fun d_n6 () Int)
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
(define-fun let1 () Bool b)
(define-fun let2 () Bool d)
(define-fun let3 () Bool (=> let2 let1))
(define-fun let4 () Bool g)
(define-fun let5 () Bool a)
(define-fun let6 () Bool (= let5 let4))
(define-fun let7 () Bool (and let6 let3 let0))
(define-fun let8 () Bool j)
(define-fun let9 () Bool (not let8))
(define-fun let10 () Bool f)
(define-fun let11 () Bool (=> let10 let10))
(define-fun let12 () Bool l)
(define-fun let13 () Bool e)
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Bool h)
(define-fun let16 () Bool c)
(define-fun let17 () Bool (= let16 let15))
(define-fun let18 () Bool k)
(define-fun let19 () Bool (and let18 let17 let14 let11 let9 let7))
(define-fun let20 () Int return_n10)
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
(define-fun let31 () Int 2)
(define-fun let32 () Int mul_n19)
(define-fun let33 () Int (* let32 let28))
(define-fun let34 () Int h_n9)
(define-fun let35 () Int l_n12)
(define-fun let36 () Int mul_n18)
(define-fun let37 () Int (* let36 let28))
(define-fun let38 () Int j_n5)
(define-fun let39 () Int c_n8)
(define-fun let40 () Int mul_n17)
(define-fun let41 () Int e_n4)
(define-fun let42 () Int mul_n16)
(define-fun let43 () Int (* let42 let28))
(define-fun let44 () Int k_n3)
(define-fun let45 () Int (* let44 let28))
(define-fun let46 () Int (+ let45 let43 let41 let40 let39 let38 let37 let35 let34 let33 let31))
(define-fun let47 () Int is_zero_inv_n20)
(define-fun let48 () Int (* let47 let46))
(define-fun let49 () Bool (= (mod (- let48 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let39 let31))
(define-fun let51 () Int (* let50 let34))
(define-fun let52 () Bool (= (mod (- let51 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let41 let31))
(define-fun let54 () Int (* let53 let35))
(define-fun let55 () Bool (= (mod (- let54 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int f_n2)
(define-fun let57 () Int (* let56 let28))
(define-fun let58 () Int (+ let57 let21))
(define-fun let59 () Int (* let56 let58))
(define-fun let60 () Bool (= (mod (- let59 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int i_n7)
(define-fun let62 () Int mul_n15)
(define-fun let63 () Int (* let62 let61))
(define-fun let64 () Bool (= (mod (- let63 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int mul_n13)
(define-fun let66 () Int (* let65 let28))
(define-fun let67 () Int (+ let66 let21))
(define-fun let68 () Int mul_n14)
(define-fun let69 () Int a_n1)
(define-fun let70 () Int (* let69 let28))
(define-fun let71 () Int g_n0)
(define-fun let72 () Int (* let71 let28))
(define-fun let73 () Int (+ let72 let70 let68 let21))
(define-fun let74 () Int (* let73 let67))
(define-fun let75 () Bool (= (mod (- let74 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let69 let31))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Bool (= (mod (- let77 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int b_n11)
(define-fun let80 () Int (* let79 let28))
(define-fun let81 () Int (+ let80 let21))
(define-fun let82 () Int d_n6)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Bool (= (mod (- let83 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let78 let75 let64 let60 let55 let52 let49))
(define-fun let86 () Int (ite let12 let21 let24))
(define-fun let87 () Bool (= (mod (- let35 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (ite let0 let21 let24))
(define-fun let89 () Bool (= (mod (- let61 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (ite let8 let21 let24))
(define-fun let91 () Bool (= (mod (- let38 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (ite let15 let21 let24))
(define-fun let93 () Bool (= (mod (- let34 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (ite let13 let21 let24))
(define-fun let95 () Bool (= (mod (- let41 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (ite let4 let21 let24))
(define-fun let97 () Bool (= (mod (- let71 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (ite let10 let21 let24))
(define-fun let99 () Bool (= (mod (- let56 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (ite let18 let21 let24))
(define-fun let101 () Bool (= (mod (- let44 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (ite let16 let21 let24))
(define-fun let103 () Bool (= (mod (- let39 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (ite let5 let21 let24))
(define-fun let105 () Bool (= (mod (- let69 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (ite let2 let21 let24))
(define-fun let107 () Bool (= (mod (- let82 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (ite let1 let21 let24))
(define-fun let109 () Bool (= (mod (- let79 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (and let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87))
(define-fun let111 () Bool (and let110 let85))
(define-fun let112 () Bool (=> let111 let27))
(define-fun let113 () Bool (not let112))
(define-fun let79!p () (Poly Int) (PConst b_n11))
(define-fun let21!p () (Poly Int) (PConst 1))
(define-fun let24!p () (Poly Int) (PConst 0))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_1) let21!p) (PMul (PSub (PConst 1) (PConst sel_1)) let24!p)))
(define-fun let82!p () (Poly Int) (PConst d_n6))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_2) let21!p) (PMul (PSub (PConst 1) (PConst sel_2)) let24!p)))
(define-fun let69!p () (Poly Int) (PConst a_n1))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_3) let21!p) (PMul (PSub (PConst 1) (PConst sel_3)) let24!p)))
(define-fun let39!p () (Poly Int) (PConst c_n8))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_4) let21!p) (PMul (PSub (PConst 1) (PConst sel_4)) let24!p)))
(define-fun let44!p () (Poly Int) (PConst k_n3))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_5) let21!p) (PMul (PSub (PConst 1) (PConst sel_5)) let24!p)))
(define-fun let56!p () (Poly Int) (PConst f_n2))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_6) let21!p) (PMul (PSub (PConst 1) (PConst sel_6)) let24!p)))
(define-fun let71!p () (Poly Int) (PConst g_n0))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_7) let21!p) (PMul (PSub (PConst 1) (PConst sel_7)) let24!p)))
(define-fun let41!p () (Poly Int) (PConst e_n4))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_8) let21!p) (PMul (PSub (PConst 1) (PConst sel_8)) let24!p)))
(define-fun let34!p () (Poly Int) (PConst h_n9))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_9) let21!p) (PMul (PSub (PConst 1) (PConst sel_9)) let24!p)))
(define-fun let38!p () (Poly Int) (PConst j_n5))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_10) let21!p) (PMul (PSub (PConst 1) (PConst sel_10)) let24!p)))
(define-fun let61!p () (Poly Int) (PConst i_n7))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_11) let21!p) (PMul (PSub (PConst 1) (PConst sel_11)) let24!p)))
(define-fun let35!p () (Poly Int) (PConst l_n12))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_12) let21!p) (PMul (PSub (PConst 1) (PConst sel_12)) let24!p)))
(define-fun let28!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let80!p () (Poly Int) (PMul let79!p let28!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let21!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let65!p () (Poly Int) (PConst mul_n13))
(define-fun let31!p () (Poly Int) (PConst 2))
(define-fun let76!p () (Poly Int) (PMul let69!p let31!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let71!p))
(define-fun let68!p () (Poly Int) (PConst mul_n14))
(define-fun let72!p () (Poly Int) (PMul let71!p let28!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let28!p))
(define-fun let73!p () (Poly Int) (PAdd (PAdd (PAdd let72!p let70!p) let68!p) let21!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let28!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let21!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let67!p))
(define-fun let62!p () (Poly Int) (PConst mul_n15))
(define-fun let63!p () (Poly Int) (PMul let62!p let61!p))
(define-fun let42!p () (Poly Int) (PConst mul_n16))
(define-fun let57!p () (Poly Int) (PMul let56!p let28!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let21!p))
(define-fun let59!p () (Poly Int) (PMul let56!p let58!p))
(define-fun let40!p () (Poly Int) (PConst mul_n17))
(define-fun let53!p () (Poly Int) (PMul let41!p let31!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let35!p))
(define-fun let36!p () (Poly Int) (PConst mul_n18))
(define-fun let50!p () (Poly Int) (PMul let39!p let31!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let34!p))
(define-fun let32!p () (Poly Int) (PConst mul_n19))
(define-fun let47!p () (Poly Int) (PConst is_zero_inv_n20))
(define-fun let45!p () (Poly Int) (PMul let44!p let28!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let28!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let28!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let28!p))
(define-fun let46!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let45!p let43!p) let41!p) let40!p) let39!p) let38!p) let37!p) let35!p) let34!p) let33!p) let31!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let46!p))
(define-fun let20!p () (Poly Int) (PConst return_n10))
(define-fun let29!p () (Poly Int) (PMul let20!p let28!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let21!p))
; native part
(assert (>= return_n10 0)) ; native 0
(assert (< return_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n19 0)) ; native 2
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= h_n9 0)) ; native 4
(assert (< h_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= l_n12 0)) ; native 6
(assert (< l_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n18 0)) ; native 8
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= j_n5 0)) ; native 10
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n8 0)) ; native 12
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n17 0)) ; native 14
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= e_n4 0)) ; native 16
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n16 0)) ; native 18
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= k_n3 0)) ; native 20
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= is_zero_inv_n20 0)) ; native 22
(assert (< is_zero_inv_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= f_n2 0)) ; native 24
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= i_n7 0)) ; native 26
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n15 0)) ; native 28
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n13 0)) ; native 30
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n14 0)) ; native 32
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_n1 0)) ; native 34
(assert (< a_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= g_n0 0)) ; native 36
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_n11 0)) ; native 38
(assert (< b_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= d_n6 0)) ; native 40
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert let109) ; native 42
(assert let107) ; native 43
(assert let105) ; native 44
(assert let103) ; native 45
(assert let101) ; native 46
(assert let99) ; native 47
(assert let97) ; native 48
(assert let95) ; native 49
(assert let93) ; native 50
(assert let91) ; native 51
(assert let89) ; native 52
(assert let87) ; native 53
(assert let84) ; native 54
(assert let78) ; native 55
(assert let75) ; native 56
(assert let64) ; native 57
(assert let60) ; native 58
(assert let55) ; native 59
(assert let52) ; native 60
(assert let49) ; native 61
(assert (not let27)) ; native 62
; selector definitions
(assert (= sel_1 (ite let1 1 0))) ; def sel_1
(assert (= sel_2 (ite let2 1 0))) ; def sel_2
(assert (= sel_3 (ite let5 1 0))) ; def sel_3
(assert (= sel_4 (ite let16 1 0))) ; def sel_4
(assert (= sel_5 (ite let18 1 0))) ; def sel_5
(assert (= sel_6 (ite let10 1 0))) ; def sel_6
(assert (= sel_7 (ite let4 1 0))) ; def sel_7
(assert (= sel_8 (ite let13 1 0))) ; def sel_8
(assert (= sel_9 (ite let15 1 0))) ; def sel_9
(assert (= sel_10 (ite let8 1 0))) ; def sel_10
(assert (= sel_11 (ite let0 1 0))) ; def sel_11
(assert (= sel_12 (ite let12 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let79!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let82!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let69!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let39!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let44!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let56!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let71!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let41!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let34!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let38!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let61!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let35!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let83!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let77!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let74!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let63!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let59!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let54!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let51!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let48!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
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
