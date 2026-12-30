; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-12v-001t-ff-circ-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/1/1/1 other 56/0/56/0; selectors 0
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
(declare-fun return_n9_alt () Int)
(declare-fun k_n3_alt () Int)
(declare-fun d_n6_alt () Int)
(declare-fun a_n12_alt () Int)
(declare-fun f_n2_alt () Int)
(declare-fun j_n5_alt () Int)
(declare-fun c_n8_alt () Int)
(declare-fun h_n11_alt () Int)
(declare-fun l_n1_alt () Int)
(declare-fun e_n4_alt () Int)
(declare-fun i_n7_alt () Int)
(declare-fun b_n10_alt () Int)
(declare-fun g_n0_alt () Int)
(declare-fun is_zero_inv_n13_alt () Int)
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
(declare-fun g_n0 () Int)
(declare-fun is_zero_inv_n13 () Int)
(define-fun let0 () Int return_n9_alt)
(define-fun let1 () Int k_n3_alt)
(define-fun let2 () Int d_n6_alt)
(define-fun let3 () Int a_n12_alt)
(define-fun let4 () Int f_n2_alt)
(define-fun let5 () Int j_n5_alt)
(define-fun let6 () Int c_n8_alt)
(define-fun let7 () Int h_n11_alt)
(define-fun let8 () Int l_n1_alt)
(define-fun let9 () Int e_n4_alt)
(define-fun let10 () Int i_n7_alt)
(define-fun let11 () Int b_n10_alt)
(define-fun let12 () Int g_n0_alt)
(define-fun let13 () Int (+ let12 let11 let10 let9 let8 let7 let6 let5 let4 let3 let2 let1))
(define-fun let14 () Int is_zero_inv_n13_alt)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int return_n9)
(define-fun let18 () Int k_n3)
(define-fun let19 () Int d_n6)
(define-fun let20 () Int a_n12)
(define-fun let21 () Int f_n2)
(define-fun let22 () Int j_n5)
(define-fun let23 () Int c_n8)
(define-fun let24 () Int h_n11)
(define-fun let25 () Int l_n1)
(define-fun let26 () Int e_n4)
(define-fun let27 () Int i_n7)
(define-fun let28 () Int b_n10)
(define-fun let29 () Int g_n0)
(define-fun let30 () Int (+ let29 let28 let27 let26 let25 let24 let23 let22 let21 let20 let19 let18))
(define-fun let31 () Int is_zero_inv_n13)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Bool (= (mod (- let32 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (= (mod (- let17 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Bool (not let34))
(define-fun let36 () Bool (= (mod (- let21 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Bool (= (mod (- let18 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Bool (= (mod (- let22 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Bool (= (mod (- let25 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (= (mod (- let20 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (= (mod (- let23 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (= (mod (- let29 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (= (mod (- let26 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (= (mod (- let27 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (= (mod (- let24 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (= (mod (- let28 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Bool (= (mod (- let19 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (and let47 let46 let45 let44 let43 let42 let41 let40 let39 let38 let37 let36))
(define-fun let49 () Bool (and let48 let35 let33 let16))
(define-fun let19!p () (Poly Int) (PConst d_n6))
(define-fun let2!p () (Poly Int) (PConst d_n6_alt))
(define-fun let28!p () (Poly Int) (PConst b_n10))
(define-fun let11!p () (Poly Int) (PConst b_n10_alt))
(define-fun let24!p () (Poly Int) (PConst h_n11))
(define-fun let7!p () (Poly Int) (PConst h_n11_alt))
(define-fun let27!p () (Poly Int) (PConst i_n7))
(define-fun let10!p () (Poly Int) (PConst i_n7_alt))
(define-fun let26!p () (Poly Int) (PConst e_n4))
(define-fun let9!p () (Poly Int) (PConst e_n4_alt))
(define-fun let29!p () (Poly Int) (PConst g_n0))
(define-fun let12!p () (Poly Int) (PConst g_n0_alt))
(define-fun let23!p () (Poly Int) (PConst c_n8))
(define-fun let6!p () (Poly Int) (PConst c_n8_alt))
(define-fun let20!p () (Poly Int) (PConst a_n12))
(define-fun let3!p () (Poly Int) (PConst a_n12_alt))
(define-fun let25!p () (Poly Int) (PConst l_n1))
(define-fun let8!p () (Poly Int) (PConst l_n1_alt))
(define-fun let22!p () (Poly Int) (PConst j_n5))
(define-fun let5!p () (Poly Int) (PConst j_n5_alt))
(define-fun let18!p () (Poly Int) (PConst k_n3))
(define-fun let1!p () (Poly Int) (PConst k_n3_alt))
(define-fun let21!p () (Poly Int) (PConst f_n2))
(define-fun let4!p () (Poly Int) (PConst f_n2_alt))
(define-fun let17!p () (Poly Int) (PConst return_n9))
(define-fun let0!p () (Poly Int) (PConst return_n9_alt))
(define-fun let31!p () (Poly Int) (PConst is_zero_inv_n13))
(define-fun let30!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let29!p let28!p) let27!p) let26!p) let25!p) let24!p) let23!p) let22!p) let21!p) let20!p) let19!p) let18!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let14!p () (Poly Int) (PConst is_zero_inv_n13_alt))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let10!p) let9!p) let8!p) let7!p) let6!p) let5!p) let4!p) let3!p) let2!p) let1!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
; native part
(assert (>= return_n9_alt 0)) ; native 0
(assert (< return_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= k_n3_alt 0)) ; native 2
(assert (< k_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n6_alt 0)) ; native 4
(assert (< d_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_n12_alt 0)) ; native 6
(assert (< a_n12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= f_n2_alt 0)) ; native 8
(assert (< f_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= j_n5_alt 0)) ; native 10
(assert (< j_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n8_alt 0)) ; native 12
(assert (< c_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= h_n11_alt 0)) ; native 14
(assert (< h_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= l_n1_alt 0)) ; native 16
(assert (< l_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= e_n4_alt 0)) ; native 18
(assert (< e_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= i_n7_alt 0)) ; native 20
(assert (< i_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_n10_alt 0)) ; native 22
(assert (< b_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= g_n0_alt 0)) ; native 24
(assert (< g_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= is_zero_inv_n13_alt 0)) ; native 26
(assert (< is_zero_inv_n13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= return_n9 0)) ; native 28
(assert (< return_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= k_n3 0)) ; native 30
(assert (< k_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= d_n6 0)) ; native 32
(assert (< d_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_n12 0)) ; native 34
(assert (< a_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= f_n2 0)) ; native 36
(assert (< f_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= j_n5 0)) ; native 38
(assert (< j_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= c_n8 0)) ; native 40
(assert (< c_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= h_n11 0)) ; native 42
(assert (< h_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= l_n1 0)) ; native 44
(assert (< l_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= e_n4 0)) ; native 46
(assert (< e_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= i_n7 0)) ; native 48
(assert (< i_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_n10 0)) ; native 50
(assert (< b_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= g_n0 0)) ; native 52
(assert (< g_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= is_zero_inv_n13 0)) ; native 54
(assert (< is_zero_inv_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let47) ; native 56
(assert let46) ; native 57
(assert let45) ; native 58
(assert let44) ; native 59
(assert let43) ; native 60
(assert let42) ; native 61
(assert let41) ; native 62
(assert let40) ; native 63
(assert let39) ; native 64
(assert let38) ; native 65
(assert let37) ; native 66
(assert let36) ; native 67
(assert let35) ; native 68
(assert let33) ; native 69
(assert let16) ; native 70
; algebraic part
(assert (eqmodP1 let19!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let28!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let24!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let27!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let26!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let29!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let23!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let20!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let25!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let22!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let18!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let21!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (not (eqmodP1 let17!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 68
(assert (eqmodP1 let32!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let15!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(check-sat)
(exit)
