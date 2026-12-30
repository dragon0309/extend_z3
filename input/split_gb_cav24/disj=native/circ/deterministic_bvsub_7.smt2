; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsub_7.smt2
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
(declare-fun fresh_pf14_sub_bit6 () Int)
(declare-fun fresh_pf13_sub_bit5 () Int)
(declare-fun fresh_pf12_sub_bit4 () Int)
(declare-fun fresh_pf11_sub_bit3 () Int)
(declare-fun fresh_pf10_sub_bit2 () Int)
(declare-fun fresh_pf9_sub_bit1 () Int)
(declare-fun fresh_pf8_sub_bit0 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf15_sub_bit7 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
(define-fun let0 () Int 64)
(define-fun let1 () Int fresh_pf14_sub_bit6)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 32)
(define-fun let4 () Int fresh_pf13_sub_bit5)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 16)
(define-fun let7 () Int fresh_pf12_sub_bit4)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 8)
(define-fun let10 () Int fresh_pf11_sub_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 4)
(define-fun let13 () Int fresh_pf10_sub_bit2)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 2)
(define-fun let16 () Int fresh_pf9_sub_bit1)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int fresh_pf8_sub_bit0)
(define-fun let19 () Int (+ let18 let17 let14 let11 let8 let5 let2))
(define-fun let20 () Int fresh_pf6_sub_bit6)
(define-fun let21 () Int (* let20 let0))
(define-fun let22 () Int fresh_pf5_sub_bit5)
(define-fun let23 () Int (* let22 let3))
(define-fun let24 () Int fresh_pf4_sub_bit4)
(define-fun let25 () Int (* let24 let6))
(define-fun let26 () Int fresh_pf3_sub_bit3)
(define-fun let27 () Int (* let26 let9))
(define-fun let28 () Int fresh_pf2_sub_bit2)
(define-fun let29 () Int (* let28 let12))
(define-fun let30 () Int fresh_pf1_sub_bit1)
(define-fun let31 () Int (* let30 let15))
(define-fun let32 () Int fresh_pf0_sub_bit0)
(define-fun let33 () Int (+ let32 let31 let29 let27 let25 let23 let21))
(define-fun let34 () Bool (= (mod (- let33 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int b_def_2_uint)
(define-fun let36 () Int b_def_1_uint)
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int a_def_2_uint)
(define-fun let39 () Int a_def_1_uint)
(define-fun let40 () Bool (= (mod (- let39 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let37))
(define-fun let42 () Int 128)
(define-fun let43 () Int (- let35))
(define-fun let44 () Int (+ let38 let43 let42))
(define-fun let45 () Int fresh_pf15_sub_bit7)
(define-fun let46 () Int (* let45 let42))
(define-fun let47 () Int (+ let18 let17 let14 let11 let8 let5 let2 let46))
(define-fun let48 () Bool (= (mod (- let47 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let45 let45))
(define-fun let50 () Bool (= (mod (- let49 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let1 let1))
(define-fun let52 () Bool (= (mod (- let51 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let4 let4))
(define-fun let54 () Bool (= (mod (- let53 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let7 let7))
(define-fun let56 () Bool (= (mod (- let55 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let10 let10))
(define-fun let58 () Bool (= (mod (- let57 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let13 let13))
(define-fun let60 () Bool (= (mod (- let59 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let16 let16))
(define-fun let62 () Bool (= (mod (- let61 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let18 let18))
(define-fun let64 () Bool (= (mod (- let63 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (and let64 let62 let60 let58 let56 let54 let52 let50 let48))
(define-fun let66 () Int (- let36))
(define-fun let67 () Int (+ let39 let66 let42))
(define-fun let68 () Int fresh_pf7_sub_bit7)
(define-fun let69 () Int (* let68 let42))
(define-fun let70 () Int (+ let32 let31 let29 let27 let25 let23 let21 let69))
(define-fun let71 () Bool (= (mod (- let70 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let68 let68))
(define-fun let73 () Bool (= (mod (- let72 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let20 let20))
(define-fun let75 () Bool (= (mod (- let74 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let22 let22))
(define-fun let77 () Bool (= (mod (- let76 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let24 let24))
(define-fun let79 () Bool (= (mod (- let78 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let26 let26))
(define-fun let81 () Bool (= (mod (- let80 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let28 let28))
(define-fun let83 () Bool (= (mod (- let82 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let30 let30))
(define-fun let85 () Bool (= (mod (- let84 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let32 let32))
(define-fun let87 () Bool (= (mod (- let86 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (and let87 let85 let83 let81 let79 let77 let75 let73 let71))
(define-fun let89 () Bool (and let88 let65 let41))
(define-fun let90 () Bool (=> let89 let34))
(define-fun let91 () Bool (not let90))
(define-fun let32!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let86!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let84!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let82!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let80!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let78!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let76!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let74!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let72!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let15!p () (Poly Int) (PConst 2))
(define-fun let31!p () (Poly Int) (PMul let30!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 4))
(define-fun let29!p () (Poly Int) (PMul let28!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 8))
(define-fun let27!p () (Poly Int) (PMul let26!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 16))
(define-fun let25!p () (Poly Int) (PMul let24!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 32))
(define-fun let23!p () (Poly Int) (PMul let22!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 64))
(define-fun let21!p () (Poly Int) (PMul let20!p let0!p))
(define-fun let42!p () (Poly Int) (PConst 128))
(define-fun let69!p () (Poly Int) (PMul let68!p let42!p))
(define-fun let70!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p) let69!p))
(define-fun let39!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let36!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let66!p () (Poly Int) (PNeg let36!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd let39!p let66!p) let42!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf8_sub_bit0))
(define-fun let63!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf9_sub_bit1))
(define-fun let61!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf10_sub_bit2))
(define-fun let59!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf11_sub_bit3))
(define-fun let57!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf12_sub_bit4))
(define-fun let55!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf13_sub_bit5))
(define-fun let53!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf14_sub_bit6))
(define-fun let51!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf15_sub_bit7))
(define-fun let49!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let42!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let46!p))
(define-fun let38!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let35!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let43!p () (Poly Int) (PNeg let35!p))
(define-fun let44!p () (Poly Int) (PAdd (PAdd let38!p let43!p) let42!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let32!p let31!p) let29!p) let27!p) let25!p) let23!p) let21!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let18!p let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf14_sub_bit6 0)) ; native 0
(assert (< fresh_pf14_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_sub_bit5 0)) ; native 2
(assert (< fresh_pf13_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf12_sub_bit4 0)) ; native 4
(assert (< fresh_pf12_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf11_sub_bit3 0)) ; native 6
(assert (< fresh_pf11_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf10_sub_bit2 0)) ; native 8
(assert (< fresh_pf10_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf9_sub_bit1 0)) ; native 10
(assert (< fresh_pf9_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_sub_bit0 0)) ; native 12
(assert (< fresh_pf8_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf6_sub_bit6 0)) ; native 14
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_sub_bit5 0)) ; native 16
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_sub_bit4 0)) ; native 18
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf3_sub_bit3 0)) ; native 20
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_sub_bit2 0)) ; native 22
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf1_sub_bit1 0)) ; native 24
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf0_sub_bit0 0)) ; native 26
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_uint 0)) ; native 28
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_uint 0)) ; native 30
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_uint 0)) ; native 32
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_uint 0)) ; native 34
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf15_sub_bit7 0)) ; native 36
(assert (< fresh_pf15_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf7_sub_bit7 0)) ; native 38
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let87) ; native 40
(assert let85) ; native 41
(assert let83) ; native 42
(assert let81) ; native 43
(assert let79) ; native 44
(assert let77) ; native 45
(assert let75) ; native 46
(assert let73) ; native 47
(assert let71) ; native 48
(assert let64) ; native 49
(assert let62) ; native 50
(assert let60) ; native 51
(assert let58) ; native 52
(assert let56) ; native 53
(assert let54) ; native 54
(assert let52) ; native 55
(assert let50) ; native 56
(assert let48) ; native 57
(assert let40) ; native 58
(assert let37) ; native 59
(assert (not let34)) ; native 60
; algebraic part
(assert (eqmodP1 let86!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let84!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let82!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let80!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let78!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let76!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let74!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let72!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let70!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let63!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let61!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let59!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let57!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let55!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let53!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let51!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let49!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let47!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let39!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let36!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (not (eqmodP1 let33!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 60
(check-sat)
(exit)
