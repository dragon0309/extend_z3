; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-06v-008t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 13/13/13/13 disj 0/0/0/0 neg 1/0/1/0 other 28/0/28/0; selectors 6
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
(declare-fun c () Bool)
(declare-fun f () Bool)
(declare-fun a () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun return_n3 () Int)
(declare-fun mul_n9 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n12 () Int)
(declare-fun c_n2 () Int)
(declare-fun mul_n10 () Int)
(declare-fun f_n5 () Int)
(declare-fun d_n1 () Int)
(declare-fun a_n0 () Int)
(declare-fun e_n6 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n7 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool c)
(define-fun let2 () Bool f)
(define-fun let3 () Bool a)
(define-fun let4 () Bool (ite let3 let2 let1))
(define-fun let5 () Bool (=> let0 let4))
(define-fun let6 () Bool (not let5))
(define-fun let7 () Bool e)
(define-fun let8 () Bool (ite let7 let6 let0))
(define-fun let9 () Bool (or let7 let3))
(define-fun let10 () Bool (= let1 let9))
(define-fun let11 () Bool (= let10 let2))
(define-fun let12 () Bool d)
(define-fun let13 () Bool (and let12 let11 let8))
(define-fun let14 () Int return_n3)
(define-fun let15 () Int 1)
(define-fun let16 () Bool (= (mod (- let15 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Bool (= let16 let13))
(define-fun let18 () Int 0)
(define-fun let19 () Bool (= (mod (- let18 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Bool (or let16 let19))
(define-fun let21 () Bool (and let20 let17))
(define-fun let22 () Int mul_n9)
(define-fun let23 () Int b_n4)
(define-fun let24 () Int (+ let23 let22))
(define-fun let25 () Int mul_n13)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Bool (= (mod (- let26 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let29 () Int mul_n11)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Int mul_n12)
(define-fun let32 () Int c_n2)
(define-fun let33 () Int mul_n10)
(define-fun let34 () Int (* let33 let28))
(define-fun let35 () Int f_n5)
(define-fun let36 () Int (* let35 let28))
(define-fun let37 () Int (+ let36 let34 let32 let31 let30 let15))
(define-fun let38 () Int d_n1)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (+ let34 let15))
(define-fun let42 () Int 2)
(define-fun let43 () Int (* let32 let42))
(define-fun let44 () Int (* let43 let41))
(define-fun let45 () Bool (= (mod (- let44 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int a_n0)
(define-fun let47 () Int (* let46 let28))
(define-fun let48 () Int (+ let47 let15))
(define-fun let49 () Int e_n6)
(define-fun let50 () Int (* let49 let28))
(define-fun let51 () Int (+ let50 let15))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Bool (= (mod (- let52 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let23 let28))
(define-fun let55 () Int mul_n8)
(define-fun let56 () Int (+ let55 let54))
(define-fun let57 () Int (* let49 let56))
(define-fun let58 () Bool (= (mod (- let57 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int mul_n7)
(define-fun let60 () Int (* let59 let28))
(define-fun let61 () Int (* let32 let28))
(define-fun let62 () Int (+ let61 let60 let15))
(define-fun let63 () Int (* let23 let62))
(define-fun let64 () Bool (= (mod (- let63 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (+ let35 let61))
(define-fun let66 () Int (* let46 let65))
(define-fun let67 () Bool (= (mod (- let66 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let64 let58 let53 let45 let40 let27))
(define-fun let69 () Int (ite let7 let15 let18))
(define-fun let70 () Bool (= (mod (- let49 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (ite let2 let15 let18))
(define-fun let72 () Bool (= (mod (- let35 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (ite let3 let15 let18))
(define-fun let74 () Bool (= (mod (- let46 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (ite let0 let15 let18))
(define-fun let76 () Bool (= (mod (- let23 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (ite let1 let15 let18))
(define-fun let78 () Bool (= (mod (- let32 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (ite let12 let15 let18))
(define-fun let80 () Bool (= (mod (- let38 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (and let80 let78 let76 let74 let72 let70))
(define-fun let82 () Bool (and let81 let68))
(define-fun let83 () Bool (=> let82 let21))
(define-fun let84 () Bool (not let83))
(define-fun let38!p () (Poly Int) (PConst d_n1))
(define-fun let15!p () (Poly Int) (PConst 1))
(define-fun let18!p () (Poly Int) (PConst 0))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_1) let15!p) (PMul (PSub (PConst 1) (PConst sel_1)) let18!p)))
(define-fun let32!p () (Poly Int) (PConst c_n2))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_2) let15!p) (PMul (PSub (PConst 1) (PConst sel_2)) let18!p)))
(define-fun let23!p () (Poly Int) (PConst b_n4))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_3) let15!p) (PMul (PSub (PConst 1) (PConst sel_3)) let18!p)))
(define-fun let46!p () (Poly Int) (PConst a_n0))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_4) let15!p) (PMul (PSub (PConst 1) (PConst sel_4)) let18!p)))
(define-fun let35!p () (Poly Int) (PConst f_n5))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_5) let15!p) (PMul (PSub (PConst 1) (PConst sel_5)) let18!p)))
(define-fun let49!p () (Poly Int) (PConst e_n6))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_6) let15!p) (PMul (PSub (PConst 1) (PConst sel_6)) let18!p)))
(define-fun let28!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let61!p () (Poly Int) (PMul let32!p let28!p))
(define-fun let65!p () (Poly Int) (PAdd let35!p let61!p))
(define-fun let66!p () (Poly Int) (PMul let46!p let65!p))
(define-fun let59!p () (Poly Int) (PConst mul_n7))
(define-fun let60!p () (Poly Int) (PMul let59!p let28!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let61!p let60!p) let15!p))
(define-fun let63!p () (Poly Int) (PMul let23!p let62!p))
(define-fun let55!p () (Poly Int) (PConst mul_n8))
(define-fun let54!p () (Poly Int) (PMul let23!p let28!p))
(define-fun let56!p () (Poly Int) (PAdd let55!p let54!p))
(define-fun let57!p () (Poly Int) (PMul let49!p let56!p))
(define-fun let22!p () (Poly Int) (PConst mul_n9))
(define-fun let50!p () (Poly Int) (PMul let49!p let28!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let15!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let28!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let15!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let33!p () (Poly Int) (PConst mul_n10))
(define-fun let42!p () (Poly Int) (PConst 2))
(define-fun let43!p () (Poly Int) (PMul let32!p let42!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let28!p))
(define-fun let41!p () (Poly Int) (PAdd let34!p let15!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let41!p))
(define-fun let29!p () (Poly Int) (PConst mul_n11))
(define-fun let36!p () (Poly Int) (PMul let35!p let28!p))
(define-fun let31!p () (Poly Int) (PConst mul_n12))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let36!p let34!p) let32!p) let31!p) let30!p) let15!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let25!p () (Poly Int) (PConst mul_n13))
(define-fun let24!p () (Poly Int) (PAdd let23!p let22!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let14!p () (Poly Int) (PConst return_n3))
; native part
(assert (>= return_n3 0)) ; native 0
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n9 0)) ; native 2
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_n4 0)) ; native 4
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n13 0)) ; native 6
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n11 0)) ; native 8
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n12 0)) ; native 10
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n2 0)) ; native 12
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n10 0)) ; native 14
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= f_n5 0)) ; native 16
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= d_n1 0)) ; native 18
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_n0 0)) ; native 20
(assert (< a_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= e_n6 0)) ; native 22
(assert (< e_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n8 0)) ; native 24
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n7 0)) ; native 26
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let80) ; native 28
(assert let78) ; native 29
(assert let76) ; native 30
(assert let74) ; native 31
(assert let72) ; native 32
(assert let70) ; native 33
(assert let67) ; native 34
(assert let64) ; native 35
(assert let58) ; native 36
(assert let53) ; native 37
(assert let45) ; native 38
(assert let40) ; native 39
(assert let27) ; native 40
(assert (not let21)) ; native 41
; selector definitions
(assert (= sel_1 (ite let12 1 0))) ; def sel_1
(assert (= sel_2 (ite let1 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let3 1 0))) ; def sel_4
(assert (= sel_5 (ite let2 1 0))) ; def sel_5
(assert (= sel_6 (ite let7 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let38!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let32!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let23!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let46!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let35!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let49!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let66!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let63!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let57!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let52!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let44!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let39!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let26!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
