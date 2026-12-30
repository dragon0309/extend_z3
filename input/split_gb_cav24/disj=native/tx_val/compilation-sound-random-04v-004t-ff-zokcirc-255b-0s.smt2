; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-04v-004t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/0/1/0 other 30/0/30/0; selectors 4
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
(declare-fun b () Bool)
(declare-fun return_n2 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n14 () Int)
(declare-fun a_n4 () Int)
(declare-fun mul_n13 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n10 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n6 () Int)
(declare-fun mul_n5 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool c)
(define-fun let1 () Bool a)
(define-fun let2 () Bool d)
(define-fun let3 () Bool b)
(define-fun let4 () Bool (=> let1 let3))
(define-fun let5 () Bool (and let2 let4 let1 let3 let3))
(define-fun let6 () Bool (or let4 let5 let5 let2 let2 let1 let0))
(define-fun let7 () Int return_n2)
(define-fun let8 () Int 1)
(define-fun let9 () Bool (= (mod (- let8 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Bool (= let9 let6))
(define-fun let11 () Int 0)
(define-fun let12 () Bool (= (mod (- let11 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (or let9 let12))
(define-fun let14 () Bool (and let13 let10))
(define-fun let15 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let16 () Int (* let7 let15))
(define-fun let17 () Int (+ let16 let8))
(define-fun let18 () Int c_n1)
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (+ let19 let8))
(define-fun let21 () Int mul_n14)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Bool (= (mod (- let22 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int a_n4)
(define-fun let25 () Int (* let24 let15))
(define-fun let26 () Int (+ let25 let8))
(define-fun let27 () Int mul_n13)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Bool (= (mod (- let28 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int d_n0)
(define-fun let31 () Int (* let30 let15))
(define-fun let32 () Int (+ let31 let8))
(define-fun let33 () Int mul_n12)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Bool (= (mod (- let34 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int mul_n11)
(define-fun let37 () Int (* let36 let32))
(define-fun let38 () Bool (= (mod (- let37 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int mul_n9)
(define-fun let40 () Int (* let39 let15))
(define-fun let41 () Int (+ let40 let8))
(define-fun let42 () Int mul_n10)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Bool (= (mod (- let43 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_n3)
(define-fun let46 () Int mul_n8)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Bool (= (mod (- let47 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int mul_n7)
(define-fun let50 () Int (* let49 let45))
(define-fun let51 () Bool (= (mod (- let50 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int mul_n6)
(define-fun let53 () Int (* let52 let24))
(define-fun let54 () Bool (= (mod (- let53 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int mul_n5)
(define-fun let56 () Int (* let55 let15))
(define-fun let57 () Int (+ let56 let8))
(define-fun let58 () Int (* let30 let57))
(define-fun let59 () Bool (= (mod (- let58 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let45 let15))
(define-fun let61 () Int (+ let60 let8))
(define-fun let62 () Int (* let24 let61))
(define-fun let63 () Bool (= (mod (- let62 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (and let63 let59 let54 let51 let48 let44 let38 let35 let29 let23))
(define-fun let65 () Int (ite let2 let8 let11))
(define-fun let66 () Bool (= (mod (- let30 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (ite let0 let8 let11))
(define-fun let68 () Bool (= (mod (- let18 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (ite let1 let8 let11))
(define-fun let70 () Bool (= (mod (- let24 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (ite let3 let8 let11))
(define-fun let72 () Bool (= (mod (- let45 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Bool (and let72 let70 let68 let66))
(define-fun let74 () Bool (and let73 let64))
(define-fun let75 () Bool (=> let74 let14))
(define-fun let76 () Bool (not let75))
(define-fun let45!p () (Poly Int) (PConst b_n3))
(define-fun let8!p () (Poly Int) (PConst 1))
(define-fun let11!p () (Poly Int) (PConst 0))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_1) let8!p) (PMul (PSub (PConst 1) (PConst sel_1)) let11!p)))
(define-fun let24!p () (Poly Int) (PConst a_n4))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_2) let8!p) (PMul (PSub (PConst 1) (PConst sel_2)) let11!p)))
(define-fun let18!p () (Poly Int) (PConst c_n1))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_3) let8!p) (PMul (PSub (PConst 1) (PConst sel_3)) let11!p)))
(define-fun let30!p () (Poly Int) (PConst d_n0))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_4) let8!p) (PMul (PSub (PConst 1) (PConst sel_4)) let11!p)))
(define-fun let15!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let60!p () (Poly Int) (PMul let45!p let15!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let8!p))
(define-fun let62!p () (Poly Int) (PMul let24!p let61!p))
(define-fun let55!p () (Poly Int) (PConst mul_n5))
(define-fun let56!p () (Poly Int) (PMul let55!p let15!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let8!p))
(define-fun let58!p () (Poly Int) (PMul let30!p let57!p))
(define-fun let52!p () (Poly Int) (PConst mul_n6))
(define-fun let53!p () (Poly Int) (PMul let52!p let24!p))
(define-fun let49!p () (Poly Int) (PConst mul_n7))
(define-fun let50!p () (Poly Int) (PMul let49!p let45!p))
(define-fun let46!p () (Poly Int) (PConst mul_n8))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let39!p () (Poly Int) (PConst mul_n9))
(define-fun let42!p () (Poly Int) (PConst mul_n10))
(define-fun let40!p () (Poly Int) (PMul let39!p let15!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let8!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let36!p () (Poly Int) (PConst mul_n11))
(define-fun let31!p () (Poly Int) (PMul let30!p let15!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let8!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let32!p))
(define-fun let33!p () (Poly Int) (PConst mul_n12))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let27!p () (Poly Int) (PConst mul_n13))
(define-fun let25!p () (Poly Int) (PMul let24!p let15!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let8!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let21!p () (Poly Int) (PConst mul_n14))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PAdd let19!p let8!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let7!p () (Poly Int) (PConst return_n2))
(define-fun let16!p () (Poly Int) (PMul let7!p let15!p))
(define-fun let17!p () (Poly Int) (PAdd let16!p let8!p))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= c_n1 0)) ; native 2
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n14 0)) ; native 4
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_n4 0)) ; native 6
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n13 0)) ; native 8
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= d_n0 0)) ; native 10
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n12 0)) ; native 12
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n11 0)) ; native 14
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n9 0)) ; native 16
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n10 0)) ; native 18
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_n3 0)) ; native 20
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n8 0)) ; native 22
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n7 0)) ; native 24
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n6 0)) ; native 26
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n5 0)) ; native 28
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert let72) ; native 30
(assert let70) ; native 31
(assert let68) ; native 32
(assert let66) ; native 33
(assert let63) ; native 34
(assert let59) ; native 35
(assert let54) ; native 36
(assert let51) ; native 37
(assert let48) ; native 38
(assert let44) ; native 39
(assert let38) ; native 40
(assert let35) ; native 41
(assert let29) ; native 42
(assert let23) ; native 43
(assert (not let14)) ; native 44
; selector definitions
(assert (= sel_1 (ite let3 1 0))) ; def sel_1
(assert (= sel_2 (ite let1 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let2 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let45!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let24!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let18!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let30!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let62!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let58!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let53!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let50!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let47!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let43!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let37!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let34!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let28!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let22!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
