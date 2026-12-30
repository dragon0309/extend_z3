; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-12v-002t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 15/15/15/15 disj 0/0/0/0 neg 1/0/1/0 other 30/0/30/0; selectors 12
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
(declare-fun c () Bool)
(declare-fun l () Bool)
(declare-fun k () Bool)
(declare-fun i () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun return_n9 () Int)
(declare-fun k_n3 () Int)
(declare-fun d_n6 () Int)
(declare-fun a_n12 () Int)
(declare-fun f_n2 () Int)
(declare-fun j_n5 () Int)
(declare-fun c_n8 () Int)
(declare-fun h_n11 () Int)
(declare-fun l_n1 () Int)
(declare-fun e_n4 () Int)
(declare-fun i_n7 () Int)
(declare-fun b_n10 () Int)
(declare-fun mul_n13 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n14 () Int)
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
(define-fun let0 () Bool j)
(define-fun let1 () Bool c)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Bool l)
(define-fun let4 () Bool k)
(define-fun let5 () Bool i)
(define-fun let6 () Bool h)
(define-fun let7 () Bool g)
(define-fun let8 () Bool f)
(define-fun let9 () Bool e)
(define-fun let10 () Bool d)
(define-fun let11 () Bool b)
(define-fun let12 () Bool a)
(define-fun let13 () Bool (and let12 let11 let10 let9 let8 let7 let6 let5 let4 let3 let2))
(define-fun let14 () Int return_n9)
(define-fun let15 () Int 1)
(define-fun let16 () Bool (= (mod (- let15 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Bool (= let16 let13))
(define-fun let18 () Int 0)
(define-fun let19 () Bool (= (mod (- let18 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (or let16 let19))
(define-fun let21 () Bool (and let20 let17))
(define-fun let22 () Int 10)
(define-fun let23 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let24 () Int k_n3)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int d_n6)
(define-fun let27 () Int (* let26 let23))
(define-fun let28 () Int a_n12)
(define-fun let29 () Int (* let28 let23))
(define-fun let30 () Int f_n2)
(define-fun let31 () Int (* let30 let23))
(define-fun let32 () Int j_n5)
(define-fun let33 () Int c_n8)
(define-fun let34 () Int h_n11)
(define-fun let35 () Int (* let34 let23))
(define-fun let36 () Int l_n1)
(define-fun let37 () Int (* let36 let23))
(define-fun let38 () Int e_n4)
(define-fun let39 () Int (* let38 let23))
(define-fun let40 () Int i_n7)
(define-fun let41 () Int (* let40 let23))
(define-fun let42 () Int b_n10)
(define-fun let43 () Int (* let42 let23))
(define-fun let44 () Int mul_n13)
(define-fun let45 () Int (* let44 let23))
(define-fun let46 () Int g_n0)
(define-fun let47 () Int (* let46 let23))
(define-fun let48 () Int (+ let47 let45 let43 let41 let39 let37 let35 let33 let32 let31 let29 let27 let25 let22))
(define-fun let49 () Int (* let14 let48))
(define-fun let50 () Bool (= (mod (- let49 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let14 let23))
(define-fun let52 () Int (+ let51 let15))
(define-fun let53 () Int is_zero_inv_n14)
(define-fun let54 () Int (* let53 let48))
(define-fun let55 () Bool (= (mod (- let54 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int 2)
(define-fun let57 () Int (* let33 let56))
(define-fun let58 () Int (* let57 let32))
(define-fun let59 () Bool (= (mod (- let58 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (and let59 let55 let50))
(define-fun let61 () Int (ite let12 let15 let18))
(define-fun let62 () Bool (= (mod (- let28 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (ite let4 let15 let18))
(define-fun let64 () Bool (= (mod (- let24 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (ite let3 let15 let18))
(define-fun let66 () Bool (= (mod (- let36 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (ite let6 let15 let18))
(define-fun let68 () Bool (= (mod (- let34 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (ite let11 let15 let18))
(define-fun let70 () Bool (= (mod (- let42 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (ite let1 let15 let18))
(define-fun let72 () Bool (= (mod (- let33 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (ite let5 let15 let18))
(define-fun let74 () Bool (= (mod (- let40 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (ite let7 let15 let18))
(define-fun let76 () Bool (= (mod (- let46 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (ite let8 let15 let18))
(define-fun let78 () Bool (= (mod (- let30 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (ite let9 let15 let18))
(define-fun let80 () Bool (= (mod (- let38 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (ite let10 let15 let18))
(define-fun let82 () Bool (= (mod (- let26 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (ite let0 let15 let18))
(define-fun let84 () Bool (= (mod (- let32 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let82 let80 let78 let76 let74 let72 let70 let68 let66 let64 let62))
(define-fun let86 () Bool (and let85 let60))
(define-fun let87 () Bool (=> let86 let21))
(define-fun let88 () Bool (not let87))
(define-fun let32!p () (Poly Int) (PConst j_n5))
(define-fun let15!p () (Poly Int) (PConst 1))
(define-fun let18!p () (Poly Int) (PConst 0))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_1) let15!p) (PMul (PSub (PConst 1) (PConst sel_1)) let18!p)))
(define-fun let26!p () (Poly Int) (PConst d_n6))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_2) let15!p) (PMul (PSub (PConst 1) (PConst sel_2)) let18!p)))
(define-fun let38!p () (Poly Int) (PConst e_n4))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_3) let15!p) (PMul (PSub (PConst 1) (PConst sel_3)) let18!p)))
(define-fun let30!p () (Poly Int) (PConst f_n2))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_4) let15!p) (PMul (PSub (PConst 1) (PConst sel_4)) let18!p)))
(define-fun let46!p () (Poly Int) (PConst g_n0))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_5) let15!p) (PMul (PSub (PConst 1) (PConst sel_5)) let18!p)))
(define-fun let40!p () (Poly Int) (PConst i_n7))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_6) let15!p) (PMul (PSub (PConst 1) (PConst sel_6)) let18!p)))
(define-fun let33!p () (Poly Int) (PConst c_n8))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_7) let15!p) (PMul (PSub (PConst 1) (PConst sel_7)) let18!p)))
(define-fun let42!p () (Poly Int) (PConst b_n10))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_8) let15!p) (PMul (PSub (PConst 1) (PConst sel_8)) let18!p)))
(define-fun let34!p () (Poly Int) (PConst h_n11))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_9) let15!p) (PMul (PSub (PConst 1) (PConst sel_9)) let18!p)))
(define-fun let36!p () (Poly Int) (PConst l_n1))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_10) let15!p) (PMul (PSub (PConst 1) (PConst sel_10)) let18!p)))
(define-fun let24!p () (Poly Int) (PConst k_n3))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_11) let15!p) (PMul (PSub (PConst 1) (PConst sel_11)) let18!p)))
(define-fun let28!p () (Poly Int) (PConst a_n12))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_12) let15!p) (PMul (PSub (PConst 1) (PConst sel_12)) let18!p)))
(define-fun let56!p () (Poly Int) (PConst 2))
(define-fun let57!p () (Poly Int) (PMul let33!p let56!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let32!p))
(define-fun let44!p () (Poly Int) (PConst mul_n13))
(define-fun let53!p () (Poly Int) (PConst is_zero_inv_n14))
(define-fun let23!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let47!p () (Poly Int) (PMul let46!p let23!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let23!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let23!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let23!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let23!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let23!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let23!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let23!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let23!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let23!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PConst 10))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let47!p let45!p) let43!p) let41!p) let39!p) let37!p) let35!p) let33!p) let32!p) let31!p) let29!p) let27!p) let25!p) let22!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let48!p))
(define-fun let14!p () (Poly Int) (PConst return_n9))
(define-fun let51!p () (Poly Int) (PMul let14!p let23!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let15!p))
(define-fun let49!p () (Poly Int) (PMul let14!p let48!p))
; native part
(assert (>= return_n9 0)) ; native 0
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= k_n3 0)) ; native 2
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n6 0)) ; native 4
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_n12 0)) ; native 6
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= f_n2 0)) ; native 8
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= j_n5 0)) ; native 10
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n8 0)) ; native 12
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= h_n11 0)) ; native 14
(assert (< h_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= l_n1 0)) ; native 16
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= e_n4 0)) ; native 18
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= i_n7 0)) ; native 20
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_n10 0)) ; native 22
(assert (< b_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n13 0)) ; native 24
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= g_n0 0)) ; native 26
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= is_zero_inv_n14 0)) ; native 28
(assert (< is_zero_inv_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert let84) ; native 30
(assert let82) ; native 31
(assert let80) ; native 32
(assert let78) ; native 33
(assert let76) ; native 34
(assert let74) ; native 35
(assert let72) ; native 36
(assert let70) ; native 37
(assert let68) ; native 38
(assert let66) ; native 39
(assert let64) ; native 40
(assert let62) ; native 41
(assert let59) ; native 42
(assert let55) ; native 43
(assert let50) ; native 44
(assert (not let21)) ; native 45
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let10 1 0))) ; def sel_2
(assert (= sel_3 (ite let9 1 0))) ; def sel_3
(assert (= sel_4 (ite let8 1 0))) ; def sel_4
(assert (= sel_5 (ite let7 1 0))) ; def sel_5
(assert (= sel_6 (ite let5 1 0))) ; def sel_6
(assert (= sel_7 (ite let1 1 0))) ; def sel_7
(assert (= sel_8 (ite let11 1 0))) ; def sel_8
(assert (= sel_9 (ite let6 1 0))) ; def sel_9
(assert (= sel_10 (ite let3 1 0))) ; def sel_10
(assert (= sel_11 (ite let4 1 0))) ; def sel_11
(assert (= sel_12 (ite let12 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let32!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let26!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let38!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let30!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let46!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let40!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let33!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let42!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let34!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let36!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let24!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let28!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let58!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let54!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let49!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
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
