; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-04v-004t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 44/0/44/0; selectors 0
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
(declare-fun return_n2_alt () Int)
(declare-fun d_n0_alt () Int)
(declare-fun mul_n10_alt () Int)
(declare-fun b_n3_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun mul_n5_alt () Int)
(declare-fun mul_n6_alt () Int)
(declare-fun c_n1_alt () Int)
(declare-fun a_n4_alt () Int)
(declare-fun return_n2 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n10 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n5 () Int)
(declare-fun mul_n6 () Int)
(declare-fun c_n1 () Int)
(declare-fun a_n4 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n2_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int d_n0_alt)
(define-fun let6 () Int mul_n10_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_n3_alt)
(define-fun let10 () Int mul_n9_alt)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Bool (= (mod (- let11 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int mul_n8_alt)
(define-fun let14 () Int (* let13 let5))
(define-fun let15 () Bool (= (mod (- let14 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int mul_n7_alt)
(define-fun let17 () Int mul_n5_alt)
(define-fun let18 () Int (* let17 let1))
(define-fun let19 () Int (+ let18 let0))
(define-fun let20 () Int mul_n6_alt)
(define-fun let21 () Int (* let20 let19))
(define-fun let22 () Bool (= (mod (- let21 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int c_n1_alt)
(define-fun let24 () Int (* let9 let23))
(define-fun let25 () Bool (= (mod (- let24 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int a_n4_alt)
(define-fun let27 () Int (* let26 let1))
(define-fun let28 () Int (+ let27 let0))
(define-fun let29 () Int (* let23 let28))
(define-fun let30 () Bool (= (mod (- let29 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25 let22 let15 let12 let8))
(define-fun let32 () Int return_n2)
(define-fun let33 () Int (* let32 let1))
(define-fun let34 () Int (+ let33 let0))
(define-fun let35 () Int d_n0)
(define-fun let36 () Int mul_n10)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Bool (= (mod (- let37 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int b_n3)
(define-fun let40 () Int mul_n9)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Bool (= (mod (- let41 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int mul_n8)
(define-fun let44 () Int (* let43 let35))
(define-fun let45 () Bool (= (mod (- let44 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int mul_n7)
(define-fun let47 () Int mul_n5)
(define-fun let48 () Int (* let47 let1))
(define-fun let49 () Int (+ let48 let0))
(define-fun let50 () Int mul_n6)
(define-fun let51 () Int (* let50 let49))
(define-fun let52 () Bool (= (mod (- let51 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int c_n1)
(define-fun let54 () Int (* let39 let53))
(define-fun let55 () Bool (= (mod (- let54 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int a_n4)
(define-fun let57 () Int (* let56 let1))
(define-fun let58 () Int (+ let57 let0))
(define-fun let59 () Int (* let53 let58))
(define-fun let60 () Bool (= (mod (- let59 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let55 let52 let45 let42 let38))
(define-fun let62 () Bool (= (mod (- let32 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Bool (not let62))
(define-fun let64 () Bool (= (mod (- let35 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (= (mod (- let39 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (= (mod (- let56 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (= (mod (- let53 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let66 let65 let64))
(define-fun let69 () Bool (and let68 let63 let61 let31))
(define-fun let53!p () (Poly Int) (PConst c_n1))
(define-fun let23!p () (Poly Int) (PConst c_n1_alt))
(define-fun let56!p () (Poly Int) (PConst a_n4))
(define-fun let26!p () (Poly Int) (PConst a_n4_alt))
(define-fun let39!p () (Poly Int) (PConst b_n3))
(define-fun let9!p () (Poly Int) (PConst b_n3_alt))
(define-fun let35!p () (Poly Int) (PConst d_n0))
(define-fun let5!p () (Poly Int) (PConst d_n0_alt))
(define-fun let32!p () (Poly Int) (PConst return_n2))
(define-fun let2!p () (Poly Int) (PConst return_n2_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let57!p () (Poly Int) (PMul let56!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let58!p () (Poly Int) (PAdd let57!p let0!p))
(define-fun let59!p () (Poly Int) (PMul let53!p let58!p))
(define-fun let47!p () (Poly Int) (PConst mul_n5))
(define-fun let54!p () (Poly Int) (PMul let39!p let53!p))
(define-fun let50!p () (Poly Int) (PConst mul_n6))
(define-fun let48!p () (Poly Int) (PMul let47!p let1!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let0!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let49!p))
(define-fun let46!p () (Poly Int) (PConst mul_n7))
(define-fun let43!p () (Poly Int) (PConst mul_n8))
(define-fun let44!p () (Poly Int) (PMul let43!p let35!p))
(define-fun let40!p () (Poly Int) (PConst mul_n9))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let36!p () (Poly Int) (PConst mul_n10))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let1!p))
(define-fun let34!p () (Poly Int) (PAdd let33!p let0!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let1!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let0!p))
(define-fun let29!p () (Poly Int) (PMul let23!p let28!p))
(define-fun let17!p () (Poly Int) (PConst mul_n5_alt))
(define-fun let24!p () (Poly Int) (PMul let9!p let23!p))
(define-fun let20!p () (Poly Int) (PConst mul_n6_alt))
(define-fun let18!p () (Poly Int) (PMul let17!p let1!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let0!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let19!p))
(define-fun let16!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let13!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let14!p () (Poly Int) (PMul let13!p let5!p))
(define-fun let10!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let6!p () (Poly Int) (PConst mul_n10_alt))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n2_alt 0)) ; native 0
(assert (< return_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= d_n0_alt 0)) ; native 2
(assert (< d_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n10_alt 0)) ; native 4
(assert (< mul_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_n3_alt 0)) ; native 6
(assert (< b_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n9_alt 0)) ; native 8
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n8_alt 0)) ; native 10
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n7_alt 0)) ; native 12
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n5_alt 0)) ; native 14
(assert (< mul_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n6_alt 0)) ; native 16
(assert (< mul_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= c_n1_alt 0)) ; native 18
(assert (< c_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_n4_alt 0)) ; native 20
(assert (< a_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= return_n2 0)) ; native 22
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= d_n0 0)) ; native 24
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n10 0)) ; native 26
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_n3 0)) ; native 28
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n9 0)) ; native 30
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n8 0)) ; native 32
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n7 0)) ; native 34
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n5 0)) ; native 36
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n6 0)) ; native 38
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= c_n1 0)) ; native 40
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_n4 0)) ; native 42
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert let67) ; native 44
(assert let66) ; native 45
(assert let65) ; native 46
(assert let64) ; native 47
(assert let63) ; native 48
(assert let60) ; native 49
(assert let55) ; native 50
(assert let52) ; native 51
(assert let45) ; native 52
(assert let42) ; native 53
(assert let38) ; native 54
(assert let30) ; native 55
(assert let25) ; native 56
(assert let22) ; native 57
(assert let15) ; native 58
(assert let12) ; native 59
(assert let8) ; native 60
; algebraic part
(assert (eqmodP1 let53!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let56!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let39!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let35!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let32!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(assert (eqmodP1 let59!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let54!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let51!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let44!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let41!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let37!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let29!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let24!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let21!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let14!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let11!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let7!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(check-sat)
(exit)
