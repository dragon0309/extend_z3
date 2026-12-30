; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-04v-008t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun mul_n11_alt () Int)
(declare-fun a_n4_alt () Int)
(declare-fun d_n0_alt () Int)
(declare-fun mul_n10_alt () Int)
(declare-fun b_n3_alt () Int)
(declare-fun mul_n6_alt () Int)
(declare-fun mul_n5_alt () Int)
(declare-fun mul_n8_alt () Int)
(declare-fun c_n1_alt () Int)
(declare-fun mul_n7_alt () Int)
(declare-fun mul_n9_alt () Int)
(declare-fun mul_n11 () Int)
(declare-fun a_n4 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n10 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n6 () Int)
(declare-fun mul_n5 () Int)
(declare-fun mul_n8 () Int)
(declare-fun c_n1 () Int)
(declare-fun mul_n7 () Int)
(declare-fun mul_n9 () Int)
(declare-fun return_n2_alt () Int)
(declare-fun return_n2 () Int)
(define-fun let0 () Int mul_n11_alt)
(define-fun let1 () Int a_n4_alt)
(define-fun let2 () Int 2)
(define-fun let3 () Int d_n0_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int (* let4 let1))
(define-fun let6 () Bool (= (mod (- let5 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let7 () Int mul_n10_alt)
(define-fun let8 () Int 1)
(define-fun let9 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let10 () Int b_n3_alt)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int mul_n6_alt)
(define-fun let13 () Int (* let12 let9))
(define-fun let14 () Int mul_n5_alt)
(define-fun let15 () Int mul_n8_alt)
(define-fun let16 () Int c_n1_alt)
(define-fun let17 () Int (* let16 let9))
(define-fun let18 () Int (* let1 let9))
(define-fun let19 () Int mul_n7_alt)
(define-fun let20 () Int (* let19 let9))
(define-fun let21 () Int (+ let3 let20 let18 let17 let15 let14 let13 let11 let8))
(define-fun let22 () Int mul_n9_alt)
(define-fun let23 () Int (* let14 let9))
(define-fun let24 () Int (+ let23 let1 let22))
(define-fun let25 () Int (* let24 let21))
(define-fun let26 () Bool (= (mod (- let25 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int (+ let18 let14 let11 let8))
(define-fun let28 () Int (* let10 let2))
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Bool (= (mod (- let29 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int (* let19 let2))
(define-fun let32 () Int (* let31 let16))
(define-fun let33 () Bool (= (mod (- let32 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let3 let9))
(define-fun let35 () Int (+ let34 let23 let1 let12 let10))
(define-fun let36 () Int (* let16 let35))
(define-fun let37 () Bool (= (mod (- let36 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let4 let27))
(define-fun let39 () Bool (= (mod (- let38 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let1 let2))
(define-fun let41 () Int (* let40 let10))
(define-fun let42 () Bool (= (mod (- let41 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Bool (and let42 let39 let37 let33 let30 let26 let6))
(define-fun let44 () Int mul_n11)
(define-fun let45 () Int a_n4)
(define-fun let46 () Int d_n0)
(define-fun let47 () Int (* let46 let2))
(define-fun let48 () Int (* let47 let45))
(define-fun let49 () Bool (= (mod (- let48 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int mul_n10)
(define-fun let51 () Int b_n3)
(define-fun let52 () Int (* let51 let9))
(define-fun let53 () Int mul_n6)
(define-fun let54 () Int (* let53 let9))
(define-fun let55 () Int mul_n5)
(define-fun let56 () Int mul_n8)
(define-fun let57 () Int c_n1)
(define-fun let58 () Int (* let57 let9))
(define-fun let59 () Int (* let45 let9))
(define-fun let60 () Int mul_n7)
(define-fun let61 () Int (* let60 let9))
(define-fun let62 () Int (+ let46 let61 let59 let58 let56 let55 let54 let52 let8))
(define-fun let63 () Int mul_n9)
(define-fun let64 () Int (* let55 let9))
(define-fun let65 () Int (+ let64 let45 let63))
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Bool (= (mod (- let66 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (+ let59 let55 let52 let8))
(define-fun let69 () Int (* let51 let2))
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Bool (= (mod (- let70 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let60 let2))
(define-fun let73 () Int (* let72 let57))
(define-fun let74 () Bool (= (mod (- let73 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let46 let9))
(define-fun let76 () Int (+ let75 let64 let45 let53 let51))
(define-fun let77 () Int (* let57 let76))
(define-fun let78 () Bool (= (mod (- let77 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let47 let68))
(define-fun let80 () Bool (= (mod (- let79 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let45 let2))
(define-fun let82 () Int (* let81 let51))
(define-fun let83 () Bool (= (mod (- let82 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Bool (and let83 let80 let78 let74 let71 let67 let49))
(define-fun let85 () Int return_n2_alt)
(define-fun let86 () Int return_n2)
(define-fun let87 () Bool (= (mod (- let86 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (not let87))
(define-fun let89 () Bool (= (mod (- let46 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Bool (= (mod (- let45 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (= (mod (- let51 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (= (mod (- let57 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (and let92 let91 let90 let89))
(define-fun let94 () Bool (and let93 let88 let84 let43))
(define-fun let57!p () (Poly Int) (PConst c_n1))
(define-fun let16!p () (Poly Int) (PConst c_n1_alt))
(define-fun let51!p () (Poly Int) (PConst b_n3))
(define-fun let10!p () (Poly Int) (PConst b_n3_alt))
(define-fun let45!p () (Poly Int) (PConst a_n4))
(define-fun let1!p () (Poly Int) (PConst a_n4_alt))
(define-fun let46!p () (Poly Int) (PConst d_n0))
(define-fun let3!p () (Poly Int) (PConst d_n0_alt))
(define-fun let86!p () (Poly Int) (PConst return_n2))
(define-fun let85!p () (Poly Int) (PConst return_n2_alt))
(define-fun let2!p () (Poly Int) (PConst 2))
(define-fun let81!p () (Poly Int) (PMul let45!p let2!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let51!p))
(define-fun let55!p () (Poly Int) (PConst mul_n5))
(define-fun let47!p () (Poly Int) (PMul let46!p let2!p))
(define-fun let9!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let59!p () (Poly Int) (PMul let45!p let9!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let9!p))
(define-fun let8!p () (Poly Int) (PConst 1))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd let59!p let55!p) let52!p) let8!p))
(define-fun let79!p () (Poly Int) (PMul let47!p let68!p))
(define-fun let53!p () (Poly Int) (PConst mul_n6))
(define-fun let75!p () (Poly Int) (PMul let46!p let9!p))
(define-fun let64!p () (Poly Int) (PMul let55!p let9!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let75!p let64!p) let45!p) let53!p) let51!p))
(define-fun let77!p () (Poly Int) (PMul let57!p let76!p))
(define-fun let60!p () (Poly Int) (PConst mul_n7))
(define-fun let72!p () (Poly Int) (PMul let60!p let2!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let57!p))
(define-fun let56!p () (Poly Int) (PConst mul_n8))
(define-fun let69!p () (Poly Int) (PMul let51!p let2!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let63!p () (Poly Int) (PConst mul_n9))
(define-fun let65!p () (Poly Int) (PAdd (PAdd let64!p let45!p) let63!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let9!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let9!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let9!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let46!p let61!p) let59!p) let58!p) let56!p) let55!p) let54!p) let52!p) let8!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
(define-fun let50!p () (Poly Int) (PConst mul_n10))
(define-fun let48!p () (Poly Int) (PMul let47!p let45!p))
(define-fun let44!p () (Poly Int) (PConst mul_n11))
(define-fun let40!p () (Poly Int) (PMul let1!p let2!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let10!p))
(define-fun let14!p () (Poly Int) (PConst mul_n5_alt))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let18!p () (Poly Int) (PMul let1!p let9!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd (PAdd let18!p let14!p) let11!p) let8!p))
(define-fun let38!p () (Poly Int) (PMul let4!p let27!p))
(define-fun let12!p () (Poly Int) (PConst mul_n6_alt))
(define-fun let34!p () (Poly Int) (PMul let3!p let9!p))
(define-fun let23!p () (Poly Int) (PMul let14!p let9!p))
(define-fun let35!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let34!p let23!p) let1!p) let12!p) let10!p))
(define-fun let36!p () (Poly Int) (PMul let16!p let35!p))
(define-fun let19!p () (Poly Int) (PConst mul_n7_alt))
(define-fun let31!p () (Poly Int) (PMul let19!p let2!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let16!p))
(define-fun let15!p () (Poly Int) (PConst mul_n8_alt))
(define-fun let28!p () (Poly Int) (PMul let10!p let2!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let22!p () (Poly Int) (PConst mul_n9_alt))
(define-fun let24!p () (Poly Int) (PAdd (PAdd let23!p let1!p) let22!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let9!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let9!p))
(define-fun let13!p () (Poly Int) (PMul let12!p let9!p))
(define-fun let21!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let3!p let20!p) let18!p) let17!p) let15!p) let14!p) let13!p) let11!p) let8!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let21!p))
(define-fun let7!p () (Poly Int) (PConst mul_n10_alt))
(define-fun let5!p () (Poly Int) (PMul let4!p let1!p))
(define-fun let0!p () (Poly Int) (PConst mul_n11_alt))
; native part
(assert (>= mul_n11_alt 0)) ; native 0
(assert (< mul_n11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_n4_alt 0)) ; native 2
(assert (< a_n4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= d_n0_alt 0)) ; native 4
(assert (< d_n0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n10_alt 0)) ; native 6
(assert (< mul_n10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_n3_alt 0)) ; native 8
(assert (< b_n3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n6_alt 0)) ; native 10
(assert (< mul_n6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= mul_n5_alt 0)) ; native 12
(assert (< mul_n5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n8_alt 0)) ; native 14
(assert (< mul_n8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= c_n1_alt 0)) ; native 16
(assert (< c_n1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n7_alt 0)) ; native 18
(assert (< mul_n7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n9_alt 0)) ; native 20
(assert (< mul_n9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n11 0)) ; native 22
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_n4 0)) ; native 24
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= d_n0 0)) ; native 26
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n10 0)) ; native 28
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_n3 0)) ; native 30
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n6 0)) ; native 32
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n5 0)) ; native 34
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n8 0)) ; native 36
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= c_n1 0)) ; native 38
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n7 0)) ; native 40
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n9 0)) ; native 42
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= return_n2_alt 0)) ; native 44
(assert (< return_n2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= return_n2 0)) ; native 46
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let92) ; native 48
(assert let91) ; native 49
(assert let90) ; native 50
(assert let89) ; native 51
(assert let88) ; native 52
(assert let83) ; native 53
(assert let80) ; native 54
(assert let78) ; native 55
(assert let74) ; native 56
(assert let71) ; native 57
(assert let67) ; native 58
(assert let49) ; native 59
(assert let42) ; native 60
(assert let39) ; native 61
(assert let37) ; native 62
(assert let33) ; native 63
(assert let30) ; native 64
(assert let26) ; native 65
(assert let6) ; native 66
; algebraic part
(assert (eqmodP1 let57!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let51!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let45!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let46!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (not (eqmodP1 let86!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 52
(assert (eqmodP1 let82!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let79!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let77!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let73!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let70!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let66!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let48!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let41!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let38!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let36!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let32!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let29!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let25!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let5!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(check-sat)
(exit)
