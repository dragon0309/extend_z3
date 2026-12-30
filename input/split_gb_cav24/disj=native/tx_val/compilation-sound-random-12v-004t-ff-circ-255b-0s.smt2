; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-12v-004t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 15/15/15/15 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 12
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
(declare-fun k () Bool)
(declare-fun a () Bool)
(declare-fun f () Bool)
(declare-fun i () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun e () Bool)
(declare-fun l () Bool)
(declare-fun j () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun b () Bool)
(declare-fun return_n9 () Int)
(declare-fun k_n3 () Int)
(declare-fun d_n6 () Int)
(declare-fun l_n12 () Int)
(declare-fun j_n5 () Int)
(declare-fun h_n11 () Int)
(declare-fun mul_n14 () Int)
(declare-fun a_n1 () Int)
(declare-fun b_n10 () Int)
(declare-fun mul_n13 () Int)
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n15 () Int)
(declare-fun f_n2 () Int)
(declare-fun i_n7 () Int)
(declare-fun c_n8 () Int)
(declare-fun e_n4 () Int)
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
(define-fun let0 () Bool k)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool a)
(define-fun let3 () Bool f)
(define-fun let4 () Bool i)
(define-fun let5 () Bool (ite let4 let3 let2))
(define-fun let6 () Bool d)
(define-fun let7 () Bool c)
(define-fun let8 () Bool e)
(define-fun let9 () Bool (ite let8 let7 let6))
(define-fun let10 () Bool l)
(define-fun let11 () Bool j)
(define-fun let12 () Bool h)
(define-fun let13 () Bool g)
(define-fun let14 () Bool b)
(define-fun let15 () Bool (and let14 let13 let12 let11 let10 let9 let5 let1))
(define-fun let16 () Int return_n9)
(define-fun let17 () Int 1)
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Bool (= let18 let15))
(define-fun let20 () Int 0)
(define-fun let21 () Bool (= (mod (- let20 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (or let18 let21))
(define-fun let23 () Bool (and let22 let19))
(define-fun let24 () Int 7)
(define-fun let25 () Int k_n3)
(define-fun let26 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let27 () Int d_n6)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int l_n12)
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int j_n5)
(define-fun let32 () Int (* let31 let26))
(define-fun let33 () Int h_n11)
(define-fun let34 () Int (* let33 let26))
(define-fun let35 () Int mul_n14)
(define-fun let36 () Int (* let35 let26))
(define-fun let37 () Int a_n1)
(define-fun let38 () Int (* let37 let26))
(define-fun let39 () Int b_n10)
(define-fun let40 () Int (* let39 let26))
(define-fun let41 () Int mul_n13)
(define-fun let42 () Int (* let41 let26))
(define-fun let43 () Int g_n0)
(define-fun let44 () Int (* let43 let26))
(define-fun let45 () Int (+ let44 let42 let40 let38 let36 let34 let32 let30 let28 let25 let24))
(define-fun let46 () Int (* let16 let45))
(define-fun let47 () Bool (= (mod (- let46 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let16 let26))
(define-fun let49 () Int (+ let48 let17))
(define-fun let50 () Int is_zero_inv_n15)
(define-fun let51 () Int (* let50 let45))
(define-fun let52 () Bool (= (mod (- let51 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int f_n2)
(define-fun let54 () Int (+ let38 let53))
(define-fun let55 () Int i_n7)
(define-fun let56 () Int (* let55 let54))
(define-fun let57 () Bool (= (mod (- let56 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Bool (and let57 let52 let47))
(define-fun let59 () Int (ite let2 let17 let20))
(define-fun let60 () Bool (= (mod (- let37 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (ite let14 let17 let20))
(define-fun let62 () Bool (= (mod (- let39 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (ite let12 let17 let20))
(define-fun let64 () Bool (= (mod (- let33 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (ite let10 let17 let20))
(define-fun let66 () Bool (= (mod (- let29 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (ite let7 let17 let20))
(define-fun let68 () Int c_n8)
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (ite let4 let17 let20))
(define-fun let71 () Bool (= (mod (- let55 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (ite let13 let17 let20))
(define-fun let73 () Bool (= (mod (- let43 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (ite let6 let17 let20))
(define-fun let75 () Bool (= (mod (- let27 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (ite let0 let17 let20))
(define-fun let77 () Bool (= (mod (- let25 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (ite let8 let17 let20))
(define-fun let79 () Int e_n4)
(define-fun let80 () Bool (= (mod (- let79 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (ite let3 let17 let20))
(define-fun let82 () Bool (= (mod (- let53 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (ite let11 let17 let20))
(define-fun let84 () Bool (= (mod (- let31 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let82 let80 let77 let75 let73 let71 let69 let66 let64 let62 let60))
(define-fun let86 () Bool (and let85 let58))
(define-fun let87 () Bool (=> let86 let23))
(define-fun let88 () Bool (not let87))
(define-fun let31!p () (Poly Int) (PConst j_n5))
(define-fun let17!p () (Poly Int) (PConst 1))
(define-fun let20!p () (Poly Int) (PConst 0))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_1) let17!p) (PMul (PSub (PConst 1) (PConst sel_1)) let20!p)))
(define-fun let53!p () (Poly Int) (PConst f_n2))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_2) let17!p) (PMul (PSub (PConst 1) (PConst sel_2)) let20!p)))
(define-fun let79!p () (Poly Int) (PConst e_n4))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_3) let17!p) (PMul (PSub (PConst 1) (PConst sel_3)) let20!p)))
(define-fun let25!p () (Poly Int) (PConst k_n3))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_4) let17!p) (PMul (PSub (PConst 1) (PConst sel_4)) let20!p)))
(define-fun let27!p () (Poly Int) (PConst d_n6))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_5) let17!p) (PMul (PSub (PConst 1) (PConst sel_5)) let20!p)))
(define-fun let43!p () (Poly Int) (PConst g_n0))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_6) let17!p) (PMul (PSub (PConst 1) (PConst sel_6)) let20!p)))
(define-fun let55!p () (Poly Int) (PConst i_n7))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_7) let17!p) (PMul (PSub (PConst 1) (PConst sel_7)) let20!p)))
(define-fun let68!p () (Poly Int) (PConst c_n8))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_8) let17!p) (PMul (PSub (PConst 1) (PConst sel_8)) let20!p)))
(define-fun let29!p () (Poly Int) (PConst l_n12))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_9) let17!p) (PMul (PSub (PConst 1) (PConst sel_9)) let20!p)))
(define-fun let33!p () (Poly Int) (PConst h_n11))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_10) let17!p) (PMul (PSub (PConst 1) (PConst sel_10)) let20!p)))
(define-fun let39!p () (Poly Int) (PConst b_n10))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_11) let17!p) (PMul (PSub (PConst 1) (PConst sel_11)) let20!p)))
(define-fun let37!p () (Poly Int) (PConst a_n1))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_12) let17!p) (PMul (PSub (PConst 1) (PConst sel_12)) let20!p)))
(define-fun let26!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let38!p () (Poly Int) (PMul let37!p let26!p))
(define-fun let54!p () (Poly Int) (PAdd let38!p let53!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let41!p () (Poly Int) (PConst mul_n13))
(define-fun let50!p () (Poly Int) (PConst is_zero_inv_n15))
(define-fun let44!p () (Poly Int) (PMul let43!p let26!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let26!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let26!p))
(define-fun let35!p () (Poly Int) (PConst mul_n14))
(define-fun let36!p () (Poly Int) (PMul let35!p let26!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let26!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let26!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let24!p () (Poly Int) (PConst 7))
(define-fun let45!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let44!p let42!p) let40!p) let38!p) let36!p) let34!p) let32!p) let30!p) let28!p) let25!p) let24!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let45!p))
(define-fun let16!p () (Poly Int) (PConst return_n9))
(define-fun let48!p () (Poly Int) (PMul let16!p let26!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let17!p))
(define-fun let46!p () (Poly Int) (PMul let16!p let45!p))
; native part
(assert (>= return_n9 0)) ; native 0
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= k_n3 0)) ; native 2
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n6 0)) ; native 4
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= l_n12 0)) ; native 6
(assert (< l_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= j_n5 0)) ; native 8
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= h_n11 0)) ; native 10
(assert (< h_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n14 0)) ; native 12
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_n1 0)) ; native 14
(assert (< a_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_n10 0)) ; native 16
(assert (< b_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n13 0)) ; native 18
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= g_n0 0)) ; native 20
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= is_zero_inv_n15 0)) ; native 22
(assert (< is_zero_inv_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= f_n2 0)) ; native 24
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= i_n7 0)) ; native 26
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= c_n8 0)) ; native 28
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= e_n4 0)) ; native 30
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let84) ; native 32
(assert let82) ; native 33
(assert let80) ; native 34
(assert let77) ; native 35
(assert let75) ; native 36
(assert let73) ; native 37
(assert let71) ; native 38
(assert let69) ; native 39
(assert let66) ; native 40
(assert let64) ; native 41
(assert let62) ; native 42
(assert let60) ; native 43
(assert let57) ; native 44
(assert let52) ; native 45
(assert let47) ; native 46
(assert (not let23)) ; native 47
; selector definitions
(assert (= sel_1 (ite let11 1 0))) ; def sel_1
(assert (= sel_2 (ite let3 1 0))) ; def sel_2
(assert (= sel_3 (ite let8 1 0))) ; def sel_3
(assert (= sel_4 (ite let0 1 0))) ; def sel_4
(assert (= sel_5 (ite let6 1 0))) ; def sel_5
(assert (= sel_6 (ite let13 1 0))) ; def sel_6
(assert (= sel_7 (ite let4 1 0))) ; def sel_7
(assert (= sel_8 (ite let7 1 0))) ; def sel_8
(assert (= sel_9 (ite let10 1 0))) ; def sel_9
(assert (= sel_10 (ite let12 1 0))) ; def sel_10
(assert (= sel_11 (ite let14 1 0))) ; def sel_11
(assert (= sel_12 (ite let2 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let31!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let53!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let79!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let25!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let27!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let43!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let55!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let29!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let33!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let39!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let37!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let56!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let51!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let46!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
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
