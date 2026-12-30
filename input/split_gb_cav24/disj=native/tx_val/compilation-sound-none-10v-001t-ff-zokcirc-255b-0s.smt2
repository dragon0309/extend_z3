; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-10v-001t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 19/19/19/19 disj 0/0/0/0 neg 1/0/1/0 other 38/0/38/0; selectors 10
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
(declare-fun j () Bool)
(declare-fun i () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun return_n0 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n18 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n17 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n16 () Int)
(declare-fun g_n9 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n14 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n13 () Int)
(declare-fun d_n4 () Int)
(declare-fun mul_n12 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n11 () Int)
(declare-fun b_n8 () Int)
(declare-fun a_n10 () Int)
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
(define-fun let0 () Bool j)
(define-fun let1 () Bool i)
(define-fun let2 () Bool h)
(define-fun let3 () Bool g)
(define-fun let4 () Bool f)
(define-fun let5 () Bool e)
(define-fun let6 () Bool d)
(define-fun let7 () Bool c)
(define-fun let8 () Bool b)
(define-fun let9 () Bool a)
(define-fun let10 () Bool (or let9 let8 let7 let6 let5 let4 let3 let2 let1 let0))
(define-fun let11 () Int return_n0)
(define-fun let12 () Int 1)
(define-fun let13 () Bool (= (mod (- let12 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Bool (= let13 let10))
(define-fun let15 () Int 0)
(define-fun let16 () Bool (= (mod (- let15 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Bool (or let13 let16))
(define-fun let18 () Bool (and let17 let14))
(define-fun let19 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let20 () Int (* let11 let19))
(define-fun let21 () Int (+ let20 let12))
(define-fun let22 () Int j_n3)
(define-fun let23 () Int (* let22 let19))
(define-fun let24 () Int (+ let23 let12))
(define-fun let25 () Int mul_n18)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Bool (= (mod (- let26 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int i_n5)
(define-fun let29 () Int (* let28 let19))
(define-fun let30 () Int (+ let29 let12))
(define-fun let31 () Int mul_n17)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Bool (= (mod (- let32 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int h_n7)
(define-fun let35 () Int (* let34 let19))
(define-fun let36 () Int (+ let35 let12))
(define-fun let37 () Int mul_n16)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Bool (= (mod (- let38 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int g_n9)
(define-fun let41 () Int (* let40 let19))
(define-fun let42 () Int (+ let41 let12))
(define-fun let43 () Int mul_n15)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Bool (= (mod (- let44 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int f_n1)
(define-fun let47 () Int (* let46 let19))
(define-fun let48 () Int (+ let47 let12))
(define-fun let49 () Int mul_n14)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Bool (= (mod (- let50 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int e_n2)
(define-fun let53 () Int (* let52 let19))
(define-fun let54 () Int (+ let53 let12))
(define-fun let55 () Int mul_n13)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Bool (= (mod (- let56 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int d_n4)
(define-fun let59 () Int (* let58 let19))
(define-fun let60 () Int (+ let59 let12))
(define-fun let61 () Int mul_n12)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Bool (= (mod (- let62 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int c_n6)
(define-fun let65 () Int (* let64 let19))
(define-fun let66 () Int (+ let65 let12))
(define-fun let67 () Int mul_n11)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Bool (= (mod (- let68 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int b_n8)
(define-fun let71 () Int (* let70 let19))
(define-fun let72 () Int (+ let71 let12))
(define-fun let73 () Int a_n10)
(define-fun let74 () Int (* let73 let19))
(define-fun let75 () Int (+ let74 let12))
(define-fun let76 () Int (* let75 let72))
(define-fun let77 () Bool (= (mod (- let76 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (and let77 let69 let63 let57 let51 let45 let39 let33 let27))
(define-fun let79 () Int (ite let7 let12 let15))
(define-fun let80 () Bool (= (mod (- let64 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (ite let5 let12 let15))
(define-fun let82 () Bool (= (mod (- let52 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (ite let4 let12 let15))
(define-fun let84 () Bool (= (mod (- let46 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (ite let9 let12 let15))
(define-fun let86 () Bool (= (mod (- let73 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (ite let1 let12 let15))
(define-fun let88 () Bool (= (mod (- let28 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (ite let0 let12 let15))
(define-fun let90 () Bool (= (mod (- let22 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (ite let6 let12 let15))
(define-fun let92 () Bool (= (mod (- let58 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (ite let8 let12 let15))
(define-fun let94 () Bool (= (mod (- let70 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (ite let3 let12 let15))
(define-fun let96 () Bool (= (mod (- let40 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (ite let2 let12 let15))
(define-fun let98 () Bool (= (mod (- let34 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Bool (and let98 let96 let94 let92 let90 let88 let86 let84 let82 let80))
(define-fun let100 () Bool (and let99 let78))
(define-fun let101 () Bool (=> let100 let18))
(define-fun let102 () Bool (not let101))
(define-fun let34!p () (Poly Int) (PConst h_n7))
(define-fun let12!p () (Poly Int) (PConst 1))
(define-fun let15!p () (Poly Int) (PConst 0))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_1) let12!p) (PMul (PSub (PConst 1) (PConst sel_1)) let15!p)))
(define-fun let40!p () (Poly Int) (PConst g_n9))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_2) let12!p) (PMul (PSub (PConst 1) (PConst sel_2)) let15!p)))
(define-fun let70!p () (Poly Int) (PConst b_n8))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_3) let12!p) (PMul (PSub (PConst 1) (PConst sel_3)) let15!p)))
(define-fun let58!p () (Poly Int) (PConst d_n4))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_4) let12!p) (PMul (PSub (PConst 1) (PConst sel_4)) let15!p)))
(define-fun let22!p () (Poly Int) (PConst j_n3))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_5) let12!p) (PMul (PSub (PConst 1) (PConst sel_5)) let15!p)))
(define-fun let28!p () (Poly Int) (PConst i_n5))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_6) let12!p) (PMul (PSub (PConst 1) (PConst sel_6)) let15!p)))
(define-fun let73!p () (Poly Int) (PConst a_n10))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_7) let12!p) (PMul (PSub (PConst 1) (PConst sel_7)) let15!p)))
(define-fun let46!p () (Poly Int) (PConst f_n1))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_8) let12!p) (PMul (PSub (PConst 1) (PConst sel_8)) let15!p)))
(define-fun let52!p () (Poly Int) (PConst e_n2))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_9) let12!p) (PMul (PSub (PConst 1) (PConst sel_9)) let15!p)))
(define-fun let64!p () (Poly Int) (PConst c_n6))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_10) let12!p) (PMul (PSub (PConst 1) (PConst sel_10)) let15!p)))
(define-fun let19!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let74!p () (Poly Int) (PMul let73!p let19!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let12!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let19!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let12!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let72!p))
(define-fun let67!p () (Poly Int) (PConst mul_n11))
(define-fun let65!p () (Poly Int) (PMul let64!p let19!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let12!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let66!p))
(define-fun let61!p () (Poly Int) (PConst mul_n12))
(define-fun let59!p () (Poly Int) (PMul let58!p let19!p))
(define-fun let60!p () (Poly Int) (PAdd let59!p let12!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let55!p () (Poly Int) (PConst mul_n13))
(define-fun let53!p () (Poly Int) (PMul let52!p let19!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let12!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let49!p () (Poly Int) (PConst mul_n14))
(define-fun let47!p () (Poly Int) (PMul let46!p let19!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let12!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let43!p () (Poly Int) (PConst mul_n15))
(define-fun let41!p () (Poly Int) (PMul let40!p let19!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let12!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let37!p () (Poly Int) (PConst mul_n16))
(define-fun let35!p () (Poly Int) (PMul let34!p let19!p))
(define-fun let36!p () (Poly Int) (PAdd let35!p let12!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let31!p () (Poly Int) (PConst mul_n17))
(define-fun let29!p () (Poly Int) (PMul let28!p let19!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let12!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let25!p () (Poly Int) (PConst mul_n18))
(define-fun let23!p () (Poly Int) (PMul let22!p let19!p))
(define-fun let24!p () (Poly Int) (PAdd let23!p let12!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let11!p () (Poly Int) (PConst return_n0))
(define-fun let20!p () (Poly Int) (PMul let11!p let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let12!p))
; native part
(assert (>= return_n0 0)) ; native 0
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= j_n3 0)) ; native 2
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n18 0)) ; native 4
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= i_n5 0)) ; native 6
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n17 0)) ; native 8
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= h_n7 0)) ; native 10
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n16 0)) ; native 12
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= g_n9 0)) ; native 14
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n15 0)) ; native 16
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= f_n1 0)) ; native 18
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n14 0)) ; native 20
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= e_n2 0)) ; native 22
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n13 0)) ; native 24
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= d_n4 0)) ; native 26
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n12 0)) ; native 28
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n6 0)) ; native 30
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n11 0)) ; native 32
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_n8 0)) ; native 34
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_n10 0)) ; native 36
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert let98) ; native 38
(assert let96) ; native 39
(assert let94) ; native 40
(assert let92) ; native 41
(assert let90) ; native 42
(assert let88) ; native 43
(assert let86) ; native 44
(assert let84) ; native 45
(assert let82) ; native 46
(assert let80) ; native 47
(assert let77) ; native 48
(assert let69) ; native 49
(assert let63) ; native 50
(assert let57) ; native 51
(assert let51) ; native 52
(assert let45) ; native 53
(assert let39) ; native 54
(assert let33) ; native 55
(assert let27) ; native 56
(assert (not let18)) ; native 57
; selector definitions
(assert (= sel_1 (ite let2 1 0))) ; def sel_1
(assert (= sel_2 (ite let3 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
(assert (= sel_4 (ite let6 1 0))) ; def sel_4
(assert (= sel_5 (ite let0 1 0))) ; def sel_5
(assert (= sel_6 (ite let1 1 0))) ; def sel_6
(assert (= sel_7 (ite let9 1 0))) ; def sel_7
(assert (= sel_8 (ite let4 1 0))) ; def sel_8
(assert (= sel_9 (ite let5 1 0))) ; def sel_9
(assert (= sel_10 (ite let7 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let34!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let40!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let70!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let58!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let22!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let28!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let73!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let46!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let52!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let64!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let76!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let68!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let62!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let56!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let50!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let44!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let38!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let32!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let26!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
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
