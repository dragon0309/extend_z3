; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun fresh_pf8_shift_bit2 () Int)
(declare-fun fresh_pf7_shift_bit1 () Int)
(declare-fun fresh_pf6_shift_bit0 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf11_shift_bit5 () Int)
(declare-fun fresh_pf10_shift_bit4 () Int)
(declare-fun fresh_pf9_shift_bit3 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf8_shift_bit2)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf7_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf6_shift_bit0)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf2_shift_bit2)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf1_shift_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf0_shift_bit0)
(define-fun let13 () Int (+ let12 let11 let9))
(define-fun let14 () Bool (= (mod (- let13 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit2)
(define-fun let16 () Int b_def_1_bit2)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit1)
(define-fun let19 () Int b_def_1_bit1)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit0)
(define-fun let22 () Int b_def_1_bit0)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (and let23 let20 let17))
(define-fun let25 () Int a_def_2_uint)
(define-fun let26 () Int a_def_1_uint)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let24))
(define-fun let29 () Int (- let25))
(define-fun let30 () Int (* let25 let3))
(define-fun let31 () Int (+ let30 let29))
(define-fun let32 () Int (* let21 let31))
(define-fun let33 () Int (+ let32 let25))
(define-fun let34 () Int (- let33))
(define-fun let35 () Int (* let33 let0))
(define-fun let36 () Int (+ let35 let34))
(define-fun let37 () Int (* let18 let36))
(define-fun let38 () Int (+ let37 let33))
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (* let15 let39))
(define-fun let41 () Int (+ let40 let38))
(define-fun let42 () Int 32)
(define-fun let43 () Int fresh_pf11_shift_bit5)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Int 16)
(define-fun let46 () Int fresh_pf10_shift_bit4)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int 8)
(define-fun let49 () Int fresh_pf9_shift_bit3)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int (+ let6 let5 let2 let50 let47 let44))
(define-fun let52 () Bool (= (mod (- let51 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let43 let43))
(define-fun let54 () Bool (= (mod (- let53 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let46 let46))
(define-fun let56 () Bool (= (mod (- let55 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let49 let49))
(define-fun let58 () Bool (= (mod (- let57 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let1 let1))
(define-fun let60 () Bool (= (mod (- let59 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let4 let4))
(define-fun let62 () Bool (= (mod (- let61 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let6 let6))
(define-fun let64 () Bool (= (mod (- let63 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (and let64 let62 let60 let58 let56 let54 let52))
(define-fun let66 () Int (- let26))
(define-fun let67 () Int (* let26 let3))
(define-fun let68 () Int (+ let67 let66))
(define-fun let69 () Int (* let22 let68))
(define-fun let70 () Int (+ let69 let26))
(define-fun let71 () Int (- let70))
(define-fun let72 () Int (* let70 let0))
(define-fun let73 () Int (+ let72 let71))
(define-fun let74 () Int (* let19 let73))
(define-fun let75 () Int (+ let74 let70))
(define-fun let76 () Int (- let75))
(define-fun let77 () Int (* let16 let76))
(define-fun let78 () Int (+ let77 let75))
(define-fun let79 () Int fresh_pf5_shift_bit5)
(define-fun let80 () Int (* let79 let42))
(define-fun let81 () Int fresh_pf4_shift_bit4)
(define-fun let82 () Int (* let81 let45))
(define-fun let83 () Int fresh_pf3_shift_bit3)
(define-fun let84 () Int (* let83 let48))
(define-fun let85 () Int (+ let12 let11 let9 let84 let82 let80))
(define-fun let86 () Bool (= (mod (- let85 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let79 let79))
(define-fun let88 () Bool (= (mod (- let87 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let81 let81))
(define-fun let90 () Bool (= (mod (- let89 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let83 let83))
(define-fun let92 () Bool (= (mod (- let91 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let8 let8))
(define-fun let94 () Bool (= (mod (- let93 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let10 let10))
(define-fun let96 () Bool (= (mod (- let95 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let12 let12))
(define-fun let98 () Bool (= (mod (- let97 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Bool (and let98 let96 let94 let92 let90 let88 let86))
(define-fun let100 () Bool (and let99 let65 let28))
(define-fun let101 () Bool (=> let100 let14))
(define-fun let102 () Bool (not let101))
(define-fun let12!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let97!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let95!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let8!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let93!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let91!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let89!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let87!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let48!p () (Poly Int) (PConst 8))
(define-fun let84!p () (Poly Int) (PMul let83!p let48!p))
(define-fun let45!p () (Poly Int) (PConst 16))
(define-fun let82!p () (Poly Int) (PMul let81!p let45!p))
(define-fun let42!p () (Poly Int) (PConst 32))
(define-fun let80!p () (Poly Int) (PMul let79!p let42!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let9!p) let84!p) let82!p) let80!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let26!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let67!p () (Poly Int) (PMul let26!p let3!p))
(define-fun let66!p () (Poly Int) (PNeg let26!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let66!p))
(define-fun let69!p () (Poly Int) (PMul let22!p let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let26!p))
(define-fun let72!p () (Poly Int) (PMul let70!p let0!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let71!p))
(define-fun let74!p () (Poly Int) (PMul let19!p let73!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let70!p))
(define-fun let76!p () (Poly Int) (PNeg let75!p))
(define-fun let77!p () (Poly Int) (PMul let16!p let76!p))
(define-fun let78!p () (Poly Int) (PAdd let77!p let75!p))
(define-fun let6!p () (Poly Int) (PConst fresh_pf6_shift_bit0))
(define-fun let63!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf7_shift_bit1))
(define-fun let61!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf8_shift_bit2))
(define-fun let59!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf9_shift_bit3))
(define-fun let57!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf10_shift_bit4))
(define-fun let55!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf11_shift_bit5))
(define-fun let53!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let6!p let5!p) let2!p) let50!p) let47!p) let44!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let25!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let30!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let29!p () (Poly Int) (PNeg let25!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let29!p))
(define-fun let32!p () (Poly Int) (PMul let21!p let31!p))
(define-fun let33!p () (Poly Int) (PAdd let32!p let25!p))
(define-fun let35!p () (Poly Int) (PMul let33!p let0!p))
(define-fun let34!p () (Poly Int) (PNeg let33!p))
(define-fun let36!p () (Poly Int) (PAdd let35!p let34!p))
(define-fun let37!p () (Poly Int) (PMul let18!p let36!p))
(define-fun let38!p () (Poly Int) (PAdd let37!p let33!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PMul let15!p let39!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let38!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
; native part
(assert (>= fresh_pf8_shift_bit2 0)) ; native 0
(assert (< fresh_pf8_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_shift_bit1 0)) ; native 2
(assert (< fresh_pf7_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf6_shift_bit0 0)) ; native 4
(assert (< fresh_pf6_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_shift_bit2 0)) ; native 6
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_shift_bit1 0)) ; native 8
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_shift_bit0 0)) ; native 10
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit2 0)) ; native 12
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit2 0)) ; native 14
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit1 0)) ; native 16
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit1 0)) ; native 18
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit0 0)) ; native 20
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit0 0)) ; native 22
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_uint 0)) ; native 24
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_uint 0)) ; native 26
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf11_shift_bit5 0)) ; native 28
(assert (< fresh_pf11_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf10_shift_bit4 0)) ; native 30
(assert (< fresh_pf10_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf9_shift_bit3 0)) ; native 32
(assert (< fresh_pf9_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf5_shift_bit5 0)) ; native 34
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf4_shift_bit4 0)) ; native 36
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf3_shift_bit3 0)) ; native 38
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let98) ; native 40
(assert let96) ; native 41
(assert let94) ; native 42
(assert let92) ; native 43
(assert let90) ; native 44
(assert let88) ; native 45
(assert let86) ; native 46
(assert let64) ; native 47
(assert let62) ; native 48
(assert let60) ; native 49
(assert let58) ; native 50
(assert let56) ; native 51
(assert let54) ; native 52
(assert let52) ; native 53
(assert let27) ; native 54
(assert let23) ; native 55
(assert let20) ; native 56
(assert let17) ; native 57
(assert (not let14)) ; native 58
; algebraic part
(assert (eqmodP1 let97!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let95!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let93!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let91!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let89!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let87!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let85!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let63!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let61!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let59!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let57!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let55!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let53!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let51!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 58
(check-sat)
(exit)
