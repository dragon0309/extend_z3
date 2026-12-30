; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun fresh_pf11_sum_bit3 () Int)
(declare-fun fresh_pf10_sum_bit2 () Int)
(declare-fun fresh_pf9_sum_bit1 () Int)
(declare-fun fresh_pf8_sum_bit0 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf15_sum_bit7 () Int)
(declare-fun fresh_pf14_sum_bit6 () Int)
(declare-fun fresh_pf13_sum_bit5 () Int)
(declare-fun fresh_pf12_sum_bit4 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int fresh_pf11_sum_bit3)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4)
(define-fun let4 () Int fresh_pf10_sum_bit2)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2)
(define-fun let7 () Int fresh_pf9_sum_bit1)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int fresh_pf8_sum_bit0)
(define-fun let10 () Int (+ let9 let8 let5 let2))
(define-fun let11 () Int fresh_pf3_sum_bit3)
(define-fun let12 () Int (* let11 let0))
(define-fun let13 () Int fresh_pf2_sum_bit2)
(define-fun let14 () Int (* let13 let3))
(define-fun let15 () Int fresh_pf1_sum_bit1)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int fresh_pf0_sum_bit0)
(define-fun let18 () Int (+ let17 let16 let14 let12))
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int b_def_2_uint)
(define-fun let21 () Int b_def_1_uint)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int a_def_2_uint)
(define-fun let24 () Int a_def_1_uint)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let22))
(define-fun let27 () Int (* let23 let20))
(define-fun let28 () Int 128)
(define-fun let29 () Int fresh_pf15_sum_bit7)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Int 64)
(define-fun let32 () Int fresh_pf14_sum_bit6)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Int 32)
(define-fun let35 () Int fresh_pf13_sum_bit5)
(define-fun let36 () Int (* let35 let34))
(define-fun let37 () Int 16)
(define-fun let38 () Int fresh_pf12_sum_bit4)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Int (+ let9 let8 let5 let2 let39 let36 let33 let30))
(define-fun let41 () Bool (= (mod (- let40 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let29 let29))
(define-fun let43 () Bool (= (mod (- let42 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let32 let32))
(define-fun let45 () Bool (= (mod (- let44 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let35 let35))
(define-fun let47 () Bool (= (mod (- let46 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let38 let38))
(define-fun let49 () Bool (= (mod (- let48 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let1 let1))
(define-fun let51 () Bool (= (mod (- let50 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let4 let4))
(define-fun let53 () Bool (= (mod (- let52 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let7 let7))
(define-fun let55 () Bool (= (mod (- let54 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let9 let9))
(define-fun let57 () Bool (= (mod (- let56 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Bool (and let57 let55 let53 let51 let49 let47 let45 let43 let41))
(define-fun let59 () Int (* let24 let21))
(define-fun let60 () Int fresh_pf7_sum_bit7)
(define-fun let61 () Int (* let60 let28))
(define-fun let62 () Int fresh_pf6_sum_bit6)
(define-fun let63 () Int (* let62 let31))
(define-fun let64 () Int fresh_pf5_sum_bit5)
(define-fun let65 () Int (* let64 let34))
(define-fun let66 () Int fresh_pf4_sum_bit4)
(define-fun let67 () Int (* let66 let37))
(define-fun let68 () Int (+ let17 let16 let14 let12 let67 let65 let63 let61))
(define-fun let69 () Bool (= (mod (- let68 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let60 let60))
(define-fun let71 () Bool (= (mod (- let70 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let62 let62))
(define-fun let73 () Bool (= (mod (- let72 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let64 let64))
(define-fun let75 () Bool (= (mod (- let74 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let66 let66))
(define-fun let77 () Bool (= (mod (- let76 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let11 let11))
(define-fun let79 () Bool (= (mod (- let78 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let13 let13))
(define-fun let81 () Bool (= (mod (- let80 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let15 let15))
(define-fun let83 () Bool (= (mod (- let82 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let17 let17))
(define-fun let85 () Bool (= (mod (- let84 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (and let85 let83 let81 let79 let77 let75 let73 let71 let69))
(define-fun let87 () Bool (and let86 let58 let26))
(define-fun let88 () Bool (=> let87 let19))
(define-fun let89 () Bool (not let88))
(define-fun let17!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let84!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let82!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let80!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let78!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let76!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let74!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let72!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let70!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let14!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let12!p () (Poly Int) (PMul let11!p let0!p))
(define-fun let37!p () (Poly Int) (PConst 16))
(define-fun let67!p () (Poly Int) (PMul let66!p let37!p))
(define-fun let34!p () (Poly Int) (PConst 32))
(define-fun let65!p () (Poly Int) (PMul let64!p let34!p))
(define-fun let31!p () (Poly Int) (PConst 64))
(define-fun let63!p () (Poly Int) (PMul let62!p let31!p))
(define-fun let28!p () (Poly Int) (PConst 128))
(define-fun let61!p () (Poly Int) (PMul let60!p let28!p))
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p) let67!p) let65!p) let63!p) let61!p))
(define-fun let24!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let21!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let59!p () (Poly Int) (PMul let24!p let21!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf8_sum_bit0))
(define-fun let56!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf9_sum_bit1))
(define-fun let54!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf10_sum_bit2))
(define-fun let52!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf11_sum_bit3))
(define-fun let50!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf12_sum_bit4))
(define-fun let48!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf13_sum_bit5))
(define-fun let46!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf14_sum_bit6))
(define-fun let44!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let29!p () (Poly Int) (PConst fresh_pf15_sum_bit7))
(define-fun let42!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let34!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p) let39!p) let36!p) let33!p) let30!p))
(define-fun let23!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let20!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let27!p () (Poly Int) (PMul let23!p let20!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf11_sum_bit3 0)) ; native 0
(assert (< fresh_pf11_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_sum_bit2 0)) ; native 2
(assert (< fresh_pf10_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_sum_bit1 0)) ; native 4
(assert (< fresh_pf9_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf8_sum_bit0 0)) ; native 6
(assert (< fresh_pf8_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_sum_bit3 0)) ; native 8
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_sum_bit2 0)) ; native 10
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_sum_bit1 0)) ; native 12
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_sum_bit0 0)) ; native 14
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_uint 0)) ; native 16
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_uint 0)) ; native 18
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_uint 0)) ; native 20
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_uint 0)) ; native 22
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf15_sum_bit7 0)) ; native 24
(assert (< fresh_pf15_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf14_sum_bit6 0)) ; native 26
(assert (< fresh_pf14_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf13_sum_bit5 0)) ; native 28
(assert (< fresh_pf13_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf12_sum_bit4 0)) ; native 30
(assert (< fresh_pf12_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf7_sum_bit7 0)) ; native 32
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_sum_bit6 0)) ; native 34
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf5_sum_bit5 0)) ; native 36
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf4_sum_bit4 0)) ; native 38
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let85) ; native 40
(assert let83) ; native 41
(assert let81) ; native 42
(assert let79) ; native 43
(assert let77) ; native 44
(assert let75) ; native 45
(assert let73) ; native 46
(assert let71) ; native 47
(assert let69) ; native 48
(assert let57) ; native 49
(assert let55) ; native 50
(assert let53) ; native 51
(assert let51) ; native 52
(assert let49) ; native 53
(assert let47) ; native 54
(assert let45) ; native 55
(assert let43) ; native 56
(assert let41) ; native 57
(assert let25) ; native 58
(assert let22) ; native 59
(assert (not let19)) ; native 60
; algebraic part
(assert (eqmodP1 let84!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let82!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let80!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let78!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let76!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let74!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let72!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let70!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let68!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let56!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let54!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let52!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let50!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let48!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let46!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let44!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let42!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let40!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (not (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 60
(check-sat)
(exit)
