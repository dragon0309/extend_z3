; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-06v-004t-ff-circ-255b-0s.smt2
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
(declare-fun return_n3_alt () Int)
(declare-fun mul_n10_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun f_n5_alt () Int)
(declare-fun c_n2_alt () Int)
(declare-fun e_n6_alt () Int)
(declare-fun a_n0_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun b_n4_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun d_n1_alt () Int)
(declare-fun return_n3 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n9 () Int)
(declare-fun f_n5 () Int)
(declare-fun c_n2 () Int)
(declare-fun e_n6 () Int)
(declare-fun a_n0 () Int)
(declare-fun mul_n8 () Int)
(declare-fun b_n4 () Int)
(declare-fun mul_n7 () Int)
(declare-fun d_n1 () Int)
(define-fun let0 () Int return_n3_alt)
(define-fun let1 () Int mul_n10_alt)
(define-fun let2 () Int mul_n9_alt)
(define-fun let3 () Int (+ let2 let1))
(define-fun let4 () Int f_n5_alt)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Bool (= (mod (- let5 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let7 () Int c_n2_alt)
(define-fun let8 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let9 () Int (* let2 let8))
(define-fun let10 () Int (+ let9 let7))
(define-fun let11 () Int e_n6_alt)
(define-fun let12 () Int (* let11 let10))
(define-fun let13 () Bool (= (mod (- let12 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Int a_n0_alt)
(define-fun let15 () Int mul_n8_alt)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Bool (= (mod (- let16 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_n4_alt)
(define-fun let19 () Int 1)
(define-fun let20 () Int mul_n7_alt)
(define-fun let21 () Int (* let7 let8))
(define-fun let22 () Int d_n1_alt)
(define-fun let23 () Int (* let22 let8))
(define-fun let24 () Int (+ let23 let21 let20 let19))
(define-fun let25 () Int (* let24 let18))
(define-fun let26 () Bool (= (mod (- let25 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int 2)
(define-fun let28 () Int (* let7 let27))
(define-fun let29 () Int (* let28 let22))
(define-fun let30 () Bool (= (mod (- let29 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let26 let17 let13 let6))
(define-fun let32 () Int return_n3)
(define-fun let33 () Int mul_n10)
(define-fun let34 () Int mul_n9)
(define-fun let35 () Int (+ let34 let33))
(define-fun let36 () Int f_n5)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Bool (= (mod (- let37 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int c_n2)
(define-fun let40 () Int (* let34 let8))
(define-fun let41 () Int (+ let40 let39))
(define-fun let42 () Int e_n6)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Bool (= (mod (- let43 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int a_n0)
(define-fun let46 () Int mul_n8)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Bool (= (mod (- let47 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int b_n4)
(define-fun let50 () Int mul_n7)
(define-fun let51 () Int (* let39 let8))
(define-fun let52 () Int d_n1)
(define-fun let53 () Int (* let52 let8))
(define-fun let54 () Int (+ let53 let51 let50 let19))
(define-fun let55 () Int (* let54 let49))
(define-fun let56 () Bool (= (mod (- let55 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let39 let27))
(define-fun let58 () Int (* let57 let52))
(define-fun let59 () Bool (= (mod (- let58 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (and let59 let56 let48 let44 let38))
(define-fun let61 () Bool (= (mod (- let32 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Bool (not let61))
(define-fun let63 () Bool (= (mod (- let49 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Bool (= (mod (- let42 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (= (mod (- let45 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (= (mod (- let36 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (= (mod (- let52 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (= (mod (- let39 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Bool (and let68 let67 let66 let65 let64 let63))
(define-fun let70 () Bool (and let69 let62 let60 let31))
(define-fun let39!p () (Poly Int) (PConst c_n2))
(define-fun let7!p () (Poly Int) (PConst c_n2_alt))
(define-fun let52!p () (Poly Int) (PConst d_n1))
(define-fun let22!p () (Poly Int) (PConst d_n1_alt))
(define-fun let36!p () (Poly Int) (PConst f_n5))
(define-fun let4!p () (Poly Int) (PConst f_n5_alt))
(define-fun let45!p () (Poly Int) (PConst a_n0))
(define-fun let14!p () (Poly Int) (PConst a_n0_alt))
(define-fun let42!p () (Poly Int) (PConst e_n6))
(define-fun let11!p () (Poly Int) (PConst e_n6_alt))
(define-fun let49!p () (Poly Int) (PConst b_n4))
(define-fun let18!p () (Poly Int) (PConst b_n4_alt))
(define-fun let32!p () (Poly Int) (PConst return_n3))
(define-fun let0!p () (Poly Int) (PConst return_n3_alt))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let57!p () (Poly Int) (PMul let39!p let27!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let52!p))
(define-fun let50!p () (Poly Int) (PConst mul_n7))
(define-fun let8!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let53!p () (Poly Int) (PMul let52!p let8!p))
(define-fun let51!p () (Poly Int) (PMul let39!p let8!p))
(define-fun let19!p () (Poly Int) (PConst 1))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd let53!p let51!p) let50!p) let19!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let49!p))
(define-fun let46!p () (Poly Int) (PConst mul_n8))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let34!p () (Poly Int) (PConst mul_n9))
(define-fun let40!p () (Poly Int) (PMul let34!p let8!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let39!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let33!p () (Poly Int) (PConst mul_n10))
(define-fun let35!p () (Poly Int) (PAdd let34!p let33!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let28!p () (Poly Int) (PMul let7!p let27!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let22!p))
(define-fun let20!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let23!p () (Poly Int) (PMul let22!p let8!p))
(define-fun let21!p () (Poly Int) (PMul let7!p let8!p))
(define-fun let24!p () (Poly Int) (PAdd (PAdd (PAdd let23!p let21!p) let20!p) let19!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let18!p))
(define-fun let15!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let2!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let9!p () (Poly Int) (PMul let2!p let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let7!p))
(define-fun let12!p () (Poly Int) (PMul let11!p let10!p))
(define-fun let1!p () (Poly Int) (PConst mul_n10_alt))
(define-fun let3!p () (Poly Int) (PAdd let2!p let1!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
; native part
(assert (>= return_n3_alt 0)) ; native 0
(assert (< return_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n10_alt 0)) ; native 2
(assert (< mul_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n9_alt 0)) ; native 4
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= f_n5_alt 0)) ; native 6
(assert (< f_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= c_n2_alt 0)) ; native 8
(assert (< c_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= e_n6_alt 0)) ; native 10
(assert (< e_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_n0_alt 0)) ; native 12
(assert (< a_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n8_alt 0)) ; native 14
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_n4_alt 0)) ; native 16
(assert (< b_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n7_alt 0)) ; native 18
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= d_n1_alt 0)) ; native 20
(assert (< d_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= return_n3 0)) ; native 22
(assert (< return_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n10 0)) ; native 24
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= mul_n9 0)) ; native 26
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= f_n5 0)) ; native 28
(assert (< f_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= c_n2 0)) ; native 30
(assert (< c_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= e_n6 0)) ; native 32
(assert (< e_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_n0 0)) ; native 34
(assert (< a_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n8 0)) ; native 36
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_n4 0)) ; native 38
(assert (< b_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n7 0)) ; native 40
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= d_n1 0)) ; native 42
(assert (< d_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert let68) ; native 44
(assert let67) ; native 45
(assert let66) ; native 46
(assert let65) ; native 47
(assert let64) ; native 48
(assert let63) ; native 49
(assert let62) ; native 50
(assert let59) ; native 51
(assert let56) ; native 52
(assert let48) ; native 53
(assert let44) ; native 54
(assert let38) ; native 55
(assert let30) ; native 56
(assert let26) ; native 57
(assert let17) ; native 58
(assert let13) ; native 59
(assert let6) ; native 60
; algebraic part
(assert (eqmodP1 let39!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let52!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let36!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let45!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let42!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let49!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (not (eqmodP1 let32!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 50
(assert (eqmodP1 let58!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let55!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let47!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let43!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let37!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let29!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let25!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let16!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let12!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let5!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(check-sat)
(exit)
