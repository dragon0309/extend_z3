; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-04v-002t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/1/1/1 other 28/0/28/0; selectors 0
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
(declare-fun mul_n6_alt () Int)
(declare-fun c_n1_alt () Int)
(declare-fun mul_n5_alt () Int)
(declare-fun b_n3_alt () Int)
(declare-fun a_n4_alt () Int)
(declare-fun return_n2 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n6 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n5 () Int)
(declare-fun b_n3 () Int)
(declare-fun a_n4 () Int)
(define-fun let0 () Int 1)
(define-fun let1 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let2 () Int return_n2_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Int (+ let3 let0))
(define-fun let5 () Int d_n0_alt)
(define-fun let6 () Int (* let5 let1))
(define-fun let7 () Int (+ let6 let0))
(define-fun let8 () Int mul_n6_alt)
(define-fun let9 () Int (* let8 let7))
(define-fun let10 () Bool (= (mod (- let9 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int c_n1_alt)
(define-fun let12 () Int (* let11 let1))
(define-fun let13 () Int (+ let12 let0))
(define-fun let14 () Int mul_n5_alt)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int b_n3_alt)
(define-fun let18 () Int (* let17 let1))
(define-fun let19 () Int (+ let18 let0))
(define-fun let20 () Int a_n4_alt)
(define-fun let21 () Int (* let20 let1))
(define-fun let22 () Int (+ let21 let0))
(define-fun let23 () Int (* let22 let19))
(define-fun let24 () Bool (= (mod (- let23 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Bool (and let24 let16 let10))
(define-fun let26 () Int return_n2)
(define-fun let27 () Int (* let26 let1))
(define-fun let28 () Int (+ let27 let0))
(define-fun let29 () Int d_n0)
(define-fun let30 () Int (* let29 let1))
(define-fun let31 () Int (+ let30 let0))
(define-fun let32 () Int mul_n6)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int c_n1)
(define-fun let36 () Int (* let35 let1))
(define-fun let37 () Int (+ let36 let0))
(define-fun let38 () Int mul_n5)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int b_n3)
(define-fun let42 () Int (* let41 let1))
(define-fun let43 () Int (+ let42 let0))
(define-fun let44 () Int a_n4)
(define-fun let45 () Int (* let44 let1))
(define-fun let46 () Int (+ let45 let0))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Bool (= (mod (- let47 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Bool (and let48 let40 let34))
(define-fun let50 () Bool (= (mod (- let26 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (not let50))
(define-fun let52 () Bool (= (mod (- let29 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Bool (= (mod (- let44 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (= (mod (- let35 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Bool (= (mod (- let41 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let54 let53 let52))
(define-fun let57 () Bool (and let56 let51 let49 let25))
(define-fun let41!p () (Poly Int) (PConst b_n3))
(define-fun let17!p () (Poly Int) (PConst b_n3_alt))
(define-fun let35!p () (Poly Int) (PConst c_n1))
(define-fun let11!p () (Poly Int) (PConst c_n1_alt))
(define-fun let44!p () (Poly Int) (PConst a_n4))
(define-fun let20!p () (Poly Int) (PConst a_n4_alt))
(define-fun let29!p () (Poly Int) (PConst d_n0))
(define-fun let5!p () (Poly Int) (PConst d_n0_alt))
(define-fun let26!p () (Poly Int) (PConst return_n2))
(define-fun let2!p () (Poly Int) (PConst return_n2_alt))
(define-fun let1!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let45!p () (Poly Int) (PMul let44!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 1))
(define-fun let46!p () (Poly Int) (PAdd let45!p let0!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let1!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let0!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let38!p () (Poly Int) (PConst mul_n5))
(define-fun let36!p () (Poly Int) (PMul let35!p let1!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let0!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let32!p () (Poly Int) (PConst mul_n6))
(define-fun let30!p () (Poly Int) (PMul let29!p let1!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let0!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let27!p () (Poly Int) (PMul let26!p let1!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let0!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let1!p))
(define-fun let22!p () (Poly Int) (PAdd let21!p let0!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let1!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let0!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let19!p))
(define-fun let14!p () (Poly Int) (PConst mul_n5_alt))
(define-fun let12!p () (Poly Int) (PMul let11!p let1!p))
(define-fun let13!p () (Poly Int) (PAdd let12!p let0!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
(define-fun let8!p () (Poly Int) (PConst mul_n6_alt))
(define-fun let6!p () (Poly Int) (PMul let5!p let1!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let0!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let7!p))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let0!p))
; native part
(assert (>= return_n2_alt 0)) ; native 0
(assert (< return_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= d_n0_alt 0)) ; native 2
(assert (< d_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n6_alt 0)) ; native 4
(assert (< mul_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= c_n1_alt 0)) ; native 6
(assert (< c_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n5_alt 0)) ; native 8
(assert (< mul_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_n3_alt 0)) ; native 10
(assert (< b_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_n4_alt 0)) ; native 12
(assert (< a_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= return_n2 0)) ; native 14
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= d_n0 0)) ; native 16
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n6 0)) ; native 18
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= c_n1 0)) ; native 20
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n5 0)) ; native 22
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_n3 0)) ; native 24
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_n4 0)) ; native 26
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let55) ; native 28
(assert let54) ; native 29
(assert let53) ; native 30
(assert let52) ; native 31
(assert let51) ; native 32
(assert let48) ; native 33
(assert let40) ; native 34
(assert let34) ; native 35
(assert let24) ; native 36
(assert let16) ; native 37
(assert let10) ; native 38
; algebraic part
(assert (eqmodP1 let41!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let35!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let44!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let29!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (not (eqmodP1 let26!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 32
(assert (eqmodP1 let47!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let39!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let33!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let23!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let15!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let9!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(check-sat)
(exit)
