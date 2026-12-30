; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun fresh_pf6_shift_bit0 () Int)
(declare-fun fresh_pf7_shift_bit1 () Int)
(declare-fun fresh_pf8_shift_bit2 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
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
(declare-fun fresh_pf11_shift_bit5 () Int)
(declare-fun fresh_pf10_shift_bit4 () Int)
(declare-fun fresh_pf9_shift_bit3 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf6_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf7_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf8_shift_bit2)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf0_shift_bit0)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf1_shift_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf2_shift_bit2)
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
(define-fun let25 () Int a_def_2_bit2)
(define-fun let26 () Int a_def_1_bit2)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_bit1)
(define-fun let29 () Int a_def_1_bit1)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit0)
(define-fun let32 () Int a_def_1_bit0)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (and let33 let30 let27))
(define-fun let35 () Bool (and let34 let24))
(define-fun let36 () Int (* let31 let0))
(define-fun let37 () Int (* let28 let3))
(define-fun let38 () Int (+ let25 let37 let36))
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (* let38 let3))
(define-fun let41 () Int (+ let40 let39))
(define-fun let42 () Int (* let21 let41))
(define-fun let43 () Int (+ let42 let38))
(define-fun let44 () Int (- let43))
(define-fun let45 () Int (* let43 let0))
(define-fun let46 () Int (+ let45 let44))
(define-fun let47 () Int (* let18 let46))
(define-fun let48 () Int (+ let47 let43))
(define-fun let49 () Int (- let48))
(define-fun let50 () Int (* let15 let49))
(define-fun let51 () Int (+ let50 let48))
(define-fun let52 () Int 32)
(define-fun let53 () Int fresh_pf11_shift_bit5)
(define-fun let54 () Int (* let53 let52))
(define-fun let55 () Int 16)
(define-fun let56 () Int fresh_pf10_shift_bit4)
(define-fun let57 () Int (* let56 let55))
(define-fun let58 () Int 8)
(define-fun let59 () Int fresh_pf9_shift_bit3)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Int (* let6 let0))
(define-fun let62 () Int (+ let1 let5 let61 let60 let57 let54))
(define-fun let63 () Bool (= (mod (- let62 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let53 let53))
(define-fun let65 () Bool (= (mod (- let64 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let56 let56))
(define-fun let67 () Bool (= (mod (- let66 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let59 let59))
(define-fun let69 () Bool (= (mod (- let68 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let6 let6))
(define-fun let71 () Bool (= (mod (- let70 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let4 let4))
(define-fun let73 () Bool (= (mod (- let72 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let1 let1))
(define-fun let75 () Bool (= (mod (- let74 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let73 let71 let69 let67 let65 let63))
(define-fun let77 () Int (* let32 let0))
(define-fun let78 () Int (* let29 let3))
(define-fun let79 () Int (+ let26 let78 let77))
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (* let79 let3))
(define-fun let82 () Int (+ let81 let80))
(define-fun let83 () Int (* let22 let82))
(define-fun let84 () Int (+ let83 let79))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (* let84 let0))
(define-fun let87 () Int (+ let86 let85))
(define-fun let88 () Int (* let19 let87))
(define-fun let89 () Int (+ let88 let84))
(define-fun let90 () Int (- let89))
(define-fun let91 () Int (* let16 let90))
(define-fun let92 () Int (+ let91 let89))
(define-fun let93 () Int fresh_pf5_shift_bit5)
(define-fun let94 () Int (* let93 let52))
(define-fun let95 () Int fresh_pf4_shift_bit4)
(define-fun let96 () Int (* let95 let55))
(define-fun let97 () Int fresh_pf3_shift_bit3)
(define-fun let98 () Int (* let97 let58))
(define-fun let99 () Int (* let12 let0))
(define-fun let100 () Int (+ let8 let11 let99 let98 let96 let94))
(define-fun let101 () Bool (= (mod (- let100 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let93 let93))
(define-fun let103 () Bool (= (mod (- let102 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let95 let95))
(define-fun let105 () Bool (= (mod (- let104 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let97 let97))
(define-fun let107 () Bool (= (mod (- let106 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let12 let12))
(define-fun let109 () Bool (= (mod (- let108 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let10 let10))
(define-fun let111 () Bool (= (mod (- let110 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let8 let8))
(define-fun let113 () Bool (= (mod (- let112 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let111 let109 let107 let105 let103 let101))
(define-fun let115 () Bool (and let114 let76 let35))
(define-fun let116 () Bool (=> let115 let14))
(define-fun let117 () Bool (not let116))
(define-fun let8!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let112!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let110!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let108!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let106!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let104!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let102!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let99!p () (Poly Int) (PMul let12!p let0!p))
(define-fun let58!p () (Poly Int) (PConst 8))
(define-fun let98!p () (Poly Int) (PMul let97!p let58!p))
(define-fun let55!p () (Poly Int) (PConst 16))
(define-fun let96!p () (Poly Int) (PMul let95!p let55!p))
(define-fun let52!p () (Poly Int) (PConst 32))
(define-fun let94!p () (Poly Int) (PMul let93!p let52!p))
(define-fun let100!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let8!p let11!p) let99!p) let98!p) let96!p) let94!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let78!p () (Poly Int) (PMul let29!p let3!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let77!p () (Poly Int) (PMul let32!p let0!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let26!p let78!p) let77!p))
(define-fun let81!p () (Poly Int) (PMul let79!p let3!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let80!p))
(define-fun let83!p () (Poly Int) (PMul let22!p let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let79!p))
(define-fun let86!p () (Poly Int) (PMul let84!p let0!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let85!p))
(define-fun let88!p () (Poly Int) (PMul let19!p let87!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let84!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let91!p () (Poly Int) (PMul let16!p let90!p))
(define-fun let92!p () (Poly Int) (PAdd let91!p let89!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf6_shift_bit0))
(define-fun let74!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf7_shift_bit1))
(define-fun let72!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let6!p () (Poly Int) (PConst fresh_pf8_shift_bit2))
(define-fun let70!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf9_shift_bit3))
(define-fun let68!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf10_shift_bit4))
(define-fun let66!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf11_shift_bit5))
(define-fun let64!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let61!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let55!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let52!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let5!p) let61!p) let60!p) let57!p) let54!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let37!p () (Poly Int) (PMul let28!p let3!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let36!p () (Poly Int) (PMul let31!p let0!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let25!p let37!p) let36!p))
(define-fun let40!p () (Poly Int) (PMul let38!p let3!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let39!p))
(define-fun let42!p () (Poly Int) (PMul let21!p let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let38!p))
(define-fun let45!p () (Poly Int) (PMul let43!p let0!p))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let44!p))
(define-fun let47!p () (Poly Int) (PMul let18!p let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let43!p))
(define-fun let49!p () (Poly Int) (PNeg let48!p))
(define-fun let50!p () (Poly Int) (PMul let15!p let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let48!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
; native part
(assert (>= fresh_pf6_shift_bit0 0)) ; native 0
(assert (< fresh_pf6_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf7_shift_bit1 0)) ; native 2
(assert (< fresh_pf7_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_shift_bit2 0)) ; native 4
(assert (< fresh_pf8_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_shift_bit0 0)) ; native 6
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_shift_bit1 0)) ; native 8
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_shift_bit2 0)) ; native 10
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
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
(assert (>= fresh_pf11_shift_bit5 0)) ; native 36
(assert (< fresh_pf11_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf10_shift_bit4 0)) ; native 38
(assert (< fresh_pf10_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf9_shift_bit3 0)) ; native 40
(assert (< fresh_pf9_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf5_shift_bit5 0)) ; native 42
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf4_shift_bit4 0)) ; native 44
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf3_shift_bit3 0)) ; native 46
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let113) ; native 48
(assert let111) ; native 49
(assert let109) ; native 50
(assert let107) ; native 51
(assert let105) ; native 52
(assert let103) ; native 53
(assert let101) ; native 54
(assert let75) ; native 55
(assert let73) ; native 56
(assert let71) ; native 57
(assert let69) ; native 58
(assert let67) ; native 59
(assert let65) ; native 60
(assert let63) ; native 61
(assert let33) ; native 62
(assert let30) ; native 63
(assert let27) ; native 64
(assert let23) ; native 65
(assert let20) ; native 66
(assert let17) ; native 67
(assert (not let14)) ; native 68
; algebraic part
(assert (eqmodP1 let112!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let110!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let108!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let106!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let104!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let102!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let100!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let74!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let72!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let70!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let68!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let66!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let64!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let62!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 68
(check-sat)
(exit)
