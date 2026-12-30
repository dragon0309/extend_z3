; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsge_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun fresh_pf7_cmp_bit3 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf6_cmp_bit2 () Int)
(declare-fun fresh_pf5_cmp_bit1 () Int)
(declare-fun fresh_pf4_cmp_bit0 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf7_cmp_bit3)
(define-fun let1 () Int fresh_pf3_cmp_bit3)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit2)
(define-fun let4 () Int b_def_1_bit2)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit1)
(define-fun let7 () Int b_def_1_bit1)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit0)
(define-fun let10 () Int b_def_1_bit0)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (and let11 let8 let5))
(define-fun let13 () Int a_def_2_bit2)
(define-fun let14 () Int a_def_1_bit2)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int a_def_2_bit1)
(define-fun let17 () Int a_def_1_bit1)
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int a_def_2_bit0)
(define-fun let20 () Int a_def_1_bit0)
(define-fun let21 () Bool (= (mod (- let20 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (and let21 let18 let15))
(define-fun let23 () Bool (and let22 let12))
(define-fun let24 () Int 8)
(define-fun let25 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184509)
(define-fun let26 () Int (* let3 let25))
(define-fun let27 () Int 2)
(define-fun let28 () Int (* let6 let27))
(define-fun let29 () Int (+ let9 let28 let26))
(define-fun let30 () Int (- let29))
(define-fun let31 () Int (* let13 let25))
(define-fun let32 () Int (* let16 let27))
(define-fun let33 () Int (+ let19 let32 let31))
(define-fun let34 () Int (+ let33 let30 let24))
(define-fun let35 () Int (* let0 let24))
(define-fun let36 () Int 4)
(define-fun let37 () Int fresh_pf6_cmp_bit2)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Int fresh_pf5_cmp_bit1)
(define-fun let40 () Int (* let39 let27))
(define-fun let41 () Int fresh_pf4_cmp_bit0)
(define-fun let42 () Int (+ let41 let40 let38 let35))
(define-fun let43 () Bool (= (mod (- let42 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let0 let0))
(define-fun let45 () Bool (= (mod (- let44 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let37 let37))
(define-fun let47 () Bool (= (mod (- let46 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let39 let39))
(define-fun let49 () Bool (= (mod (- let48 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let41 let41))
(define-fun let51 () Bool (= (mod (- let50 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (and let51 let49 let47 let45 let43))
(define-fun let53 () Int (* let4 let25))
(define-fun let54 () Int (* let7 let27))
(define-fun let55 () Int (+ let10 let54 let53))
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (* let14 let25))
(define-fun let58 () Int (* let17 let27))
(define-fun let59 () Int (+ let20 let58 let57))
(define-fun let60 () Int (+ let59 let56 let24))
(define-fun let61 () Int (* let1 let24))
(define-fun let62 () Int fresh_pf2_cmp_bit2)
(define-fun let63 () Int (* let62 let36))
(define-fun let64 () Int fresh_pf1_cmp_bit1)
(define-fun let65 () Int (* let64 let27))
(define-fun let66 () Int fresh_pf0_cmp_bit0)
(define-fun let67 () Int (+ let66 let65 let63 let61))
(define-fun let68 () Bool (= (mod (- let67 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let1 let1))
(define-fun let70 () Bool (= (mod (- let69 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let62 let62))
(define-fun let72 () Bool (= (mod (- let71 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let64 let64))
(define-fun let74 () Bool (= (mod (- let73 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let66 let66))
(define-fun let76 () Bool (= (mod (- let75 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Bool (and let76 let74 let72 let70 let68))
(define-fun let78 () Bool (and let77 let52 let23))
(define-fun let79 () Bool (=> let78 let2))
(define-fun let80 () Bool (not let79))
(define-fun let66!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let75!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let73!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let71!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let69!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let65!p () (Poly Int) (PMul let64!p let27!p))
(define-fun let36!p () (Poly Int) (PConst 4))
(define-fun let63!p () (Poly Int) (PMul let62!p let36!p))
(define-fun let24!p () (Poly Int) (PConst 8))
(define-fun let61!p () (Poly Int) (PMul let1!p let24!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd let66!p let65!p) let63!p) let61!p))
(define-fun let20!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let17!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let58!p () (Poly Int) (PMul let17!p let27!p))
(define-fun let14!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let25!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184509))
(define-fun let57!p () (Poly Int) (PMul let14!p let25!p))
(define-fun let59!p () (Poly Int) (PAdd (PAdd let20!p let58!p) let57!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let54!p () (Poly Int) (PMul let7!p let27!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let53!p () (Poly Int) (PMul let4!p let25!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd let10!p let54!p) let53!p))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let60!p () (Poly Int) (PAdd (PAdd let59!p let56!p) let24!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf4_cmp_bit0))
(define-fun let50!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf5_cmp_bit1))
(define-fun let48!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf6_cmp_bit2))
(define-fun let46!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf7_cmp_bit3))
(define-fun let44!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let27!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let35!p () (Poly Int) (PMul let0!p let24!p))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let41!p let40!p) let38!p) let35!p))
(define-fun let19!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let32!p () (Poly Int) (PMul let16!p let27!p))
(define-fun let13!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let31!p () (Poly Int) (PMul let13!p let25!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let19!p let32!p) let31!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let28!p () (Poly Int) (PMul let6!p let27!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let26!p () (Poly Int) (PMul let3!p let25!p))
(define-fun let29!p () (Poly Int) (PAdd (PAdd let9!p let28!p) let26!p))
(define-fun let30!p () (Poly Int) (PNeg let29!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let30!p) let24!p))
; native part
(assert (>= fresh_pf7_cmp_bit3 0)) ; native 0
(assert (< fresh_pf7_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 2
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit2 0)) ; native 4
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit2 0)) ; native 6
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit1 0)) ; native 8
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit1 0)) ; native 10
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit0 0)) ; native 12
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit0 0)) ; native 14
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit2 0)) ; native 16
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_bit2 0)) ; native 18
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit1 0)) ; native 20
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit1 0)) ; native 22
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit0 0)) ; native 24
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit0 0)) ; native 26
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf6_cmp_bit2 0)) ; native 28
(assert (< fresh_pf6_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf5_cmp_bit1 0)) ; native 30
(assert (< fresh_pf5_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf4_cmp_bit0 0)) ; native 32
(assert (< fresh_pf4_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 34
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 36
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 38
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let76) ; native 40
(assert let74) ; native 41
(assert let72) ; native 42
(assert let70) ; native 43
(assert let68) ; native 44
(assert let51) ; native 45
(assert let49) ; native 46
(assert let47) ; native 47
(assert let45) ; native 48
(assert let43) ; native 49
(assert let21) ; native 50
(assert let18) ; native 51
(assert let15) ; native 52
(assert let11) ; native 53
(assert let8) ; native 54
(assert let5) ; native 55
(assert (not let2)) ; native 56
; algebraic part
(assert (eqmodP1 let75!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let73!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let71!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let69!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let67!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let50!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let48!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let46!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let44!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let42!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let20!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let17!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 56
(check-sat)
(exit)
