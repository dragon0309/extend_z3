; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvugt_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 32/0/32/0; selectors 0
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
(declare-fun fresh_pf11_cmp_bit5 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf10_cmp_bit4 () Int)
(declare-fun fresh_pf9_cmp_bit3 () Int)
(declare-fun fresh_pf8_cmp_bit2 () Int)
(declare-fun fresh_pf7_cmp_bit1 () Int)
(declare-fun fresh_pf6_cmp_bit0 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf11_cmp_bit5)
(define-fun let1 () Int fresh_pf5_cmp_bit5)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 31)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int 32)
(define-fun let14 () Int (* let0 let13))
(define-fun let15 () Int 16)
(define-fun let16 () Int fresh_pf10_cmp_bit4)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 8)
(define-fun let19 () Int fresh_pf9_cmp_bit3)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 4)
(define-fun let22 () Int fresh_pf8_cmp_bit2)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 2)
(define-fun let25 () Int fresh_pf7_cmp_bit1)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int fresh_pf6_cmp_bit0)
(define-fun let28 () Int (+ let27 let26 let23 let20 let17 let14))
(define-fun let29 () Bool (= (mod (- let28 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let0 let0))
(define-fun let31 () Bool (= (mod (- let30 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (* let16 let16))
(define-fun let33 () Bool (= (mod (- let32 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let19 let19))
(define-fun let35 () Bool (= (mod (- let34 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int (* let22 let22))
(define-fun let37 () Bool (= (mod (- let36 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let25 let25))
(define-fun let39 () Bool (= (mod (- let38 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let27 let27))
(define-fun let41 () Bool (= (mod (- let40 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Bool (and let41 let39 let37 let35 let33 let31 let29))
(define-fun let43 () Int (- let4))
(define-fun let44 () Int (+ let7 let43 let10))
(define-fun let45 () Int (* let1 let13))
(define-fun let46 () Int fresh_pf4_cmp_bit4)
(define-fun let47 () Int (* let46 let15))
(define-fun let48 () Int fresh_pf3_cmp_bit3)
(define-fun let49 () Int (* let48 let18))
(define-fun let50 () Int fresh_pf2_cmp_bit2)
(define-fun let51 () Int (* let50 let21))
(define-fun let52 () Int fresh_pf1_cmp_bit1)
(define-fun let53 () Int (* let52 let24))
(define-fun let54 () Int fresh_pf0_cmp_bit0)
(define-fun let55 () Int (+ let54 let53 let51 let49 let47 let45))
(define-fun let56 () Bool (= (mod (- let55 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let1 let1))
(define-fun let58 () Bool (= (mod (- let57 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let46 let46))
(define-fun let60 () Bool (= (mod (- let59 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let48 let48))
(define-fun let62 () Bool (= (mod (- let61 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let50 let50))
(define-fun let64 () Bool (= (mod (- let63 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let52 let52))
(define-fun let66 () Bool (= (mod (- let65 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let54 let54))
(define-fun let68 () Bool (= (mod (- let67 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Bool (and let68 let66 let64 let62 let60 let58 let56))
(define-fun let70 () Bool (and let69 let42 let9))
(define-fun let71 () Bool (=> let70 let2))
(define-fun let72 () Bool (not let71))
(define-fun let54!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let67!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let65!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let63!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let61!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let59!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let57!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let24!p () (Poly Int) (PConst 2))
(define-fun let53!p () (Poly Int) (PMul let52!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 4))
(define-fun let51!p () (Poly Int) (PMul let50!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 8))
(define-fun let49!p () (Poly Int) (PMul let48!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 16))
(define-fun let47!p () (Poly Int) (PMul let46!p let15!p))
(define-fun let13!p () (Poly Int) (PConst 32))
(define-fun let45!p () (Poly Int) (PMul let1!p let13!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let54!p let53!p) let51!p) let49!p) let47!p) let45!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let43!p () (Poly Int) (PNeg let4!p))
(define-fun let10!p () (Poly Int) (PConst 31))
(define-fun let44!p () (Poly Int) (PAdd (PAdd let7!p let43!p) let10!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf6_cmp_bit0))
(define-fun let40!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf7_cmp_bit1))
(define-fun let38!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf8_cmp_bit2))
(define-fun let36!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf9_cmp_bit3))
(define-fun let34!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf10_cmp_bit4))
(define-fun let32!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_cmp_bit5))
(define-fun let30!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let0!p let13!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let23!p) let20!p) let17!p) let14!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf11_cmp_bit5 0)) ; native 0
(assert (< fresh_pf11_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 2
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_cmp_bit4 0)) ; native 12
(assert (< fresh_pf10_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_cmp_bit3 0)) ; native 14
(assert (< fresh_pf9_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_cmp_bit2 0)) ; native 16
(assert (< fresh_pf8_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf7_cmp_bit1 0)) ; native 18
(assert (< fresh_pf7_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_cmp_bit0 0)) ; native 20
(assert (< fresh_pf6_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 22
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 24
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 26
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 28
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 30
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let68) ; native 32
(assert let66) ; native 33
(assert let64) ; native 34
(assert let62) ; native 35
(assert let60) ; native 36
(assert let58) ; native 37
(assert let56) ; native 38
(assert let41) ; native 39
(assert let39) ; native 40
(assert let37) ; native 41
(assert let35) ; native 42
(assert let33) ; native 43
(assert let31) ; native 44
(assert let29) ; native 45
(assert let8) ; native 46
(assert let5) ; native 47
(assert (not let2)) ; native 48
; algebraic part
(assert (eqmodP1 let67!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let65!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let63!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let61!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let59!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let57!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let55!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let40!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let38!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let36!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let34!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let32!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let30!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let28!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 48
(check-sat)
(exit)
