; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsle_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 52/0/52/0; selectors 0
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
(declare-fun fresh_pf9_cmp_bit4 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun fresh_pf8_cmp_bit3 () Int)
(declare-fun fresh_pf7_cmp_bit2 () Int)
(declare-fun fresh_pf6_cmp_bit1 () Int)
(declare-fun fresh_pf5_cmp_bit0 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf9_cmp_bit4)
(define-fun let1 () Int fresh_pf4_cmp_bit4)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit3)
(define-fun let4 () Int b_def_1_bit3)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit2)
(define-fun let7 () Int b_def_1_bit2)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit1)
(define-fun let10 () Int b_def_1_bit1)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit0)
(define-fun let13 () Int b_def_1_bit0)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (and let14 let11 let8 let5))
(define-fun let16 () Int a_def_2_bit3)
(define-fun let17 () Int a_def_1_bit3)
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int a_def_2_bit2)
(define-fun let20 () Int a_def_1_bit2)
(define-fun let21 () Bool (= (mod (- let20 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int a_def_2_bit1)
(define-fun let23 () Int a_def_1_bit1)
(define-fun let24 () Bool (= (mod (- let23 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int a_def_2_bit0)
(define-fun let26 () Int a_def_1_bit0)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Bool (and let27 let24 let21 let18))
(define-fun let29 () Bool (and let28 let15))
(define-fun let30 () Int 16)
(define-fun let31 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184505)
(define-fun let32 () Int (* let16 let31))
(define-fun let33 () Int 4)
(define-fun let34 () Int (* let19 let33))
(define-fun let35 () Int 2)
(define-fun let36 () Int (* let22 let35))
(define-fun let37 () Int (+ let25 let36 let34 let32))
(define-fun let38 () Int (- let37))
(define-fun let39 () Int (* let3 let31))
(define-fun let40 () Int (* let6 let33))
(define-fun let41 () Int (* let9 let35))
(define-fun let42 () Int (+ let12 let41 let40 let39))
(define-fun let43 () Int (+ let42 let38 let30))
(define-fun let44 () Int (* let0 let30))
(define-fun let45 () Int 8)
(define-fun let46 () Int fresh_pf8_cmp_bit3)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int fresh_pf7_cmp_bit2)
(define-fun let49 () Int (* let48 let33))
(define-fun let50 () Int fresh_pf6_cmp_bit1)
(define-fun let51 () Int (* let50 let35))
(define-fun let52 () Int fresh_pf5_cmp_bit0)
(define-fun let53 () Int (+ let52 let51 let49 let47 let44))
(define-fun let54 () Bool (= (mod (- let53 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let0 let0))
(define-fun let56 () Bool (= (mod (- let55 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let46 let46))
(define-fun let58 () Bool (= (mod (- let57 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let48 let48))
(define-fun let60 () Bool (= (mod (- let59 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let50 let50))
(define-fun let62 () Bool (= (mod (- let61 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let52 let52))
(define-fun let64 () Bool (= (mod (- let63 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Bool (and let64 let62 let60 let58 let56 let54))
(define-fun let66 () Int (* let17 let31))
(define-fun let67 () Int (* let20 let33))
(define-fun let68 () Int (* let23 let35))
(define-fun let69 () Int (+ let26 let68 let67 let66))
(define-fun let70 () Int (- let69))
(define-fun let71 () Int (* let4 let31))
(define-fun let72 () Int (* let7 let33))
(define-fun let73 () Int (* let10 let35))
(define-fun let74 () Int (+ let13 let73 let72 let71))
(define-fun let75 () Int (+ let74 let70 let30))
(define-fun let76 () Int (* let1 let30))
(define-fun let77 () Int fresh_pf3_cmp_bit3)
(define-fun let78 () Int (* let77 let45))
(define-fun let79 () Int fresh_pf2_cmp_bit2)
(define-fun let80 () Int (* let79 let33))
(define-fun let81 () Int fresh_pf1_cmp_bit1)
(define-fun let82 () Int (* let81 let35))
(define-fun let83 () Int fresh_pf0_cmp_bit0)
(define-fun let84 () Int (+ let83 let82 let80 let78 let76))
(define-fun let85 () Bool (= (mod (- let84 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let1 let1))
(define-fun let87 () Bool (= (mod (- let86 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let77 let77))
(define-fun let89 () Bool (= (mod (- let88 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let79 let79))
(define-fun let91 () Bool (= (mod (- let90 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let81 let81))
(define-fun let93 () Bool (= (mod (- let92 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let83 let83))
(define-fun let95 () Bool (= (mod (- let94 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Bool (and let95 let93 let91 let89 let87 let85))
(define-fun let97 () Bool (and let96 let65 let29))
(define-fun let98 () Bool (=> let97 let2))
(define-fun let99 () Bool (not let98))
(define-fun let83!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let94!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let92!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let90!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let77!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let88!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let86!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let35!p () (Poly Int) (PConst 2))
(define-fun let82!p () (Poly Int) (PMul let81!p let35!p))
(define-fun let33!p () (Poly Int) (PConst 4))
(define-fun let80!p () (Poly Int) (PMul let79!p let33!p))
(define-fun let45!p () (Poly Int) (PConst 8))
(define-fun let78!p () (Poly Int) (PMul let77!p let45!p))
(define-fun let30!p () (Poly Int) (PConst 16))
(define-fun let76!p () (Poly Int) (PMul let1!p let30!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let83!p let82!p) let80!p) let78!p) let76!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let73!p () (Poly Int) (PMul let10!p let35!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let72!p () (Poly Int) (PMul let7!p let33!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let31!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184505))
(define-fun let71!p () (Poly Int) (PMul let4!p let31!p))
(define-fun let74!p () (Poly Int) (PAdd (PAdd (PAdd let13!p let73!p) let72!p) let71!p))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let23!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let68!p () (Poly Int) (PMul let23!p let35!p))
(define-fun let20!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let67!p () (Poly Int) (PMul let20!p let33!p))
(define-fun let17!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let66!p () (Poly Int) (PMul let17!p let31!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd (PAdd let26!p let68!p) let67!p) let66!p))
(define-fun let70!p () (Poly Int) (PNeg let69!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd let74!p let70!p) let30!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf5_cmp_bit0))
(define-fun let63!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let50!p () (Poly Int) (PConst fresh_pf6_cmp_bit1))
(define-fun let61!p () (Poly Int) (PMul let50!p let50!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf7_cmp_bit2))
(define-fun let59!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf8_cmp_bit3))
(define-fun let57!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf9_cmp_bit4))
(define-fun let55!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let35!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let33!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let44!p () (Poly Int) (PMul let0!p let30!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let52!p let51!p) let49!p) let47!p) let44!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let41!p () (Poly Int) (PMul let9!p let35!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let40!p () (Poly Int) (PMul let6!p let33!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let39!p () (Poly Int) (PMul let3!p let31!p))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let12!p let41!p) let40!p) let39!p))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let22!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let36!p () (Poly Int) (PMul let22!p let35!p))
(define-fun let19!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let34!p () (Poly Int) (PMul let19!p let33!p))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let32!p () (Poly Int) (PMul let16!p let31!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd (PAdd let25!p let36!p) let34!p) let32!p))
(define-fun let38!p () (Poly Int) (PNeg let37!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let38!p) let30!p))
; native part
(assert (>= fresh_pf9_cmp_bit4 0)) ; native 0
(assert (< fresh_pf9_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 2
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit3 0)) ; native 4
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit3 0)) ; native 6
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit2 0)) ; native 8
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit2 0)) ; native 10
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit1 0)) ; native 12
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit1 0)) ; native 14
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit0 0)) ; native 16
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit0 0)) ; native 18
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit3 0)) ; native 20
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit3 0)) ; native 22
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit2 0)) ; native 24
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit2 0)) ; native 26
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit1 0)) ; native 28
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit1 0)) ; native 30
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit0 0)) ; native 32
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit0 0)) ; native 34
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf8_cmp_bit3 0)) ; native 36
(assert (< fresh_pf8_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf7_cmp_bit2 0)) ; native 38
(assert (< fresh_pf7_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf6_cmp_bit1 0)) ; native 40
(assert (< fresh_pf6_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf5_cmp_bit0 0)) ; native 42
(assert (< fresh_pf5_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 44
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 46
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 48
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 50
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert let95) ; native 52
(assert let93) ; native 53
(assert let91) ; native 54
(assert let89) ; native 55
(assert let87) ; native 56
(assert let85) ; native 57
(assert let64) ; native 58
(assert let62) ; native 59
(assert let60) ; native 60
(assert let58) ; native 61
(assert let56) ; native 62
(assert let54) ; native 63
(assert let27) ; native 64
(assert let24) ; native 65
(assert let21) ; native 66
(assert let18) ; native 67
(assert let14) ; native 68
(assert let11) ; native 69
(assert let8) ; native 70
(assert let5) ; native 71
(assert (not let2)) ; native 72
; algebraic part
(assert (eqmodP1 let94!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let92!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let90!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let88!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let86!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let84!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let63!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let61!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let59!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let57!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let55!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let53!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let23!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let20!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let17!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 72
(check-sat)
(exit)
