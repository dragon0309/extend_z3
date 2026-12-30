; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-10v-002t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 36/0/36/0; selectors 10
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
(declare-fun c () Bool)
(declare-fun a () Bool)
(declare-fun d () Bool)
(declare-fun j () Bool)
(declare-fun i () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun b () Bool)
(declare-fun return_n0 () Int)
(declare-fun mul_n11 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n17 () Int)
(declare-fun j_n3 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n15 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n14 () Int)
(declare-fun g_n9 () Int)
(declare-fun mul_n13 () Int)
(declare-fun f_n1 () Int)
(declare-fun mul_n12 () Int)
(declare-fun e_n2 () Int)
(declare-fun b_n8 () Int)
(declare-fun a_n10 () Int)
(declare-fun d_n4 () Int)
(declare-fun i_n5 () Int)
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
(define-fun let0 () Bool c)
(define-fun let1 () Bool a)
(define-fun let2 () Bool d)
(define-fun let3 () Bool (ite let2 let1 let0))
(define-fun let4 () Bool j)
(define-fun let5 () Bool i)
(define-fun let6 () Bool h)
(define-fun let7 () Bool g)
(define-fun let8 () Bool f)
(define-fun let9 () Bool e)
(define-fun let10 () Bool b)
(define-fun let11 () Bool (and let10 let9 let8 let7 let6 let5 let4 let3))
(define-fun let12 () Int return_n0)
(define-fun let13 () Int 1)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (= let14 let11))
(define-fun let16 () Int 0)
(define-fun let17 () Bool (= (mod (- let16 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Bool (or let14 let17))
(define-fun let19 () Bool (and let18 let15))
(define-fun let20 () Int mul_n11)
(define-fun let21 () Int c_n6)
(define-fun let22 () Int (+ let21 let20))
(define-fun let23 () Int mul_n17)
(define-fun let24 () Int (* let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int j_n3)
(define-fun let27 () Int mul_n16)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Bool (= (mod (- let28 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int mul_n15)
(define-fun let31 () Int h_n7)
(define-fun let32 () Int mul_n14)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int g_n9)
(define-fun let36 () Int mul_n13)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Bool (= (mod (- let37 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int f_n1)
(define-fun let40 () Int mul_n12)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Bool (= (mod (- let41 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int e_n2)
(define-fun let44 () Int b_n8)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let48 () Int (* let21 let47))
(define-fun let49 () Int a_n10)
(define-fun let50 () Int (+ let49 let48))
(define-fun let51 () Int d_n4)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Bool (= (mod (- let52 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (and let53 let46 let42 let38 let34 let29 let25))
(define-fun let55 () Int (ite let10 let13 let16))
(define-fun let56 () Bool (= (mod (- let44 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (ite let2 let13 let16))
(define-fun let58 () Bool (= (mod (- let51 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (ite let8 let13 let16))
(define-fun let60 () Bool (= (mod (- let39 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (ite let7 let13 let16))
(define-fun let62 () Bool (= (mod (- let35 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (ite let5 let13 let16))
(define-fun let64 () Int i_n5)
(define-fun let65 () Bool (= (mod (- let64 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (ite let6 let13 let16))
(define-fun let67 () Bool (= (mod (- let31 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (ite let1 let13 let16))
(define-fun let69 () Bool (= (mod (- let49 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (ite let4 let13 let16))
(define-fun let71 () Bool (= (mod (- let26 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (ite let0 let13 let16))
(define-fun let73 () Bool (= (mod (- let21 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (ite let9 let13 let16))
(define-fun let75 () Bool (= (mod (- let43 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let73 let71 let69 let67 let65 let62 let60 let58 let56))
(define-fun let77 () Bool (and let76 let54))
(define-fun let78 () Bool (=> let77 let19))
(define-fun let79 () Bool (not let78))
(define-fun let43!p () (Poly Int) (PConst e_n2))
(define-fun let13!p () (Poly Int) (PConst 1))
(define-fun let16!p () (Poly Int) (PConst 0))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_1) let13!p) (PMul (PSub (PConst 1) (PConst sel_1)) let16!p)))
(define-fun let21!p () (Poly Int) (PConst c_n6))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_2) let13!p) (PMul (PSub (PConst 1) (PConst sel_2)) let16!p)))
(define-fun let26!p () (Poly Int) (PConst j_n3))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_3) let13!p) (PMul (PSub (PConst 1) (PConst sel_3)) let16!p)))
(define-fun let49!p () (Poly Int) (PConst a_n10))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_4) let13!p) (PMul (PSub (PConst 1) (PConst sel_4)) let16!p)))
(define-fun let31!p () (Poly Int) (PConst h_n7))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_5) let13!p) (PMul (PSub (PConst 1) (PConst sel_5)) let16!p)))
(define-fun let64!p () (Poly Int) (PConst i_n5))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_6) let13!p) (PMul (PSub (PConst 1) (PConst sel_6)) let16!p)))
(define-fun let35!p () (Poly Int) (PConst g_n9))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_7) let13!p) (PMul (PSub (PConst 1) (PConst sel_7)) let16!p)))
(define-fun let39!p () (Poly Int) (PConst f_n1))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_8) let13!p) (PMul (PSub (PConst 1) (PConst sel_8)) let16!p)))
(define-fun let51!p () (Poly Int) (PConst d_n4))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_9) let13!p) (PMul (PSub (PConst 1) (PConst sel_9)) let16!p)))
(define-fun let44!p () (Poly Int) (PConst b_n8))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_10) let13!p) (PMul (PSub (PConst 1) (PConst sel_10)) let16!p)))
(define-fun let47!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let48!p () (Poly Int) (PMul let21!p let47!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let48!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let50!p))
(define-fun let20!p () (Poly Int) (PConst mul_n11))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let40!p () (Poly Int) (PConst mul_n12))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let36!p () (Poly Int) (PConst mul_n13))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let32!p () (Poly Int) (PConst mul_n14))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let30!p () (Poly Int) (PConst mul_n15))
(define-fun let27!p () (Poly Int) (PConst mul_n16))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let23!p () (Poly Int) (PConst mul_n17))
(define-fun let22!p () (Poly Int) (PAdd let21!p let20!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let22!p))
(define-fun let12!p () (Poly Int) (PConst return_n0))
; native part
(assert (>= return_n0 0)) ; native 0
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n11 0)) ; native 2
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= c_n6 0)) ; native 4
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n17 0)) ; native 6
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= j_n3 0)) ; native 8
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n16 0)) ; native 10
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n15 0)) ; native 12
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= h_n7 0)) ; native 14
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n14 0)) ; native 16
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= g_n9 0)) ; native 18
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n13 0)) ; native 20
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= f_n1 0)) ; native 22
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n12 0)) ; native 24
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= e_n2 0)) ; native 26
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_n8 0)) ; native 28
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_n10 0)) ; native 30
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= d_n4 0)) ; native 32
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= i_n5 0)) ; native 34
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert let75) ; native 36
(assert let73) ; native 37
(assert let71) ; native 38
(assert let69) ; native 39
(assert let67) ; native 40
(assert let65) ; native 41
(assert let62) ; native 42
(assert let60) ; native 43
(assert let58) ; native 44
(assert let56) ; native 45
(assert let53) ; native 46
(assert let46) ; native 47
(assert let42) ; native 48
(assert let38) ; native 49
(assert let34) ; native 50
(assert let29) ; native 51
(assert let25) ; native 52
(assert (not let19)) ; native 53
; selector definitions
(assert (= sel_1 (ite let9 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
(assert (= sel_3 (ite let4 1 0))) ; def sel_3
(assert (= sel_4 (ite let1 1 0))) ; def sel_4
(assert (= sel_5 (ite let6 1 0))) ; def sel_5
(assert (= sel_6 (ite let5 1 0))) ; def sel_6
(assert (= sel_7 (ite let7 1 0))) ; def sel_7
(assert (= sel_8 (ite let8 1 0))) ; def sel_8
(assert (= sel_9 (ite let2 1 0))) ; def sel_9
(assert (= sel_10 (ite let10 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let43!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let21!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let26!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let49!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let31!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let64!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let35!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let39!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let51!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let44!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let52!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let45!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let41!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let37!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let33!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let28!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let24!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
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
