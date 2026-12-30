; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvudiv_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/1/1/1 other 52/0/52/0; selectors 0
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
(declare-fun fresh_pf14_div_q_bit1 () Int)
(declare-fun fresh_pf13_div_q_bit0 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf21_cmp_bit2 () Int)
(declare-fun fresh_pf18_is_zero () Int)
(declare-fun fresh_pf12_div_r () Int)
(declare-fun fresh_pf20_cmp_bit1 () Int)
(declare-fun fresh_pf19_cmp_bit0 () Int)
(declare-fun fresh_pf11_div_q () Int)
(declare-fun fresh_pf17_is_zero_inv () Int)
(declare-fun fresh_pf16_div_r_bit1 () Int)
(declare-fun fresh_pf15_div_r_bit0 () Int)
(declare-fun fresh_pf10_cmp_bit2 () Int)
(declare-fun fresh_pf7_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf9_cmp_bit1 () Int)
(declare-fun fresh_pf8_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf6_is_zero_inv () Int)
(declare-fun fresh_pf5_div_r_bit1 () Int)
(declare-fun fresh_pf4_div_r_bit0 () Int)
(define-fun let0 () Int 2)
(define-fun let1 () Int fresh_pf14_div_q_bit1)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int fresh_pf13_div_q_bit0)
(define-fun let4 () Int (+ let3 let2))
(define-fun let5 () Int fresh_pf3_div_q_bit1)
(define-fun let6 () Int (* let5 let0))
(define-fun let7 () Int fresh_pf2_div_q_bit0)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Bool (= (mod (- let8 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int b_def_2_uint)
(define-fun let11 () Int b_def_1_uint)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int a_def_2_uint)
(define-fun let14 () Int a_def_1_uint)
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int 0)
(define-fun let18 () Int fresh_pf21_cmp_bit2)
(define-fun let19 () Int 1)
(define-fun let20 () Int fresh_pf18_is_zero)
(define-fun let21 () Int (- let20))
(define-fun let22 () Int (+ let21 let19))
(define-fun let23 () Int (* let22 let18))
(define-fun let24 () Bool (= (mod (- let23 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int 4)
(define-fun let26 () Int (- let10))
(define-fun let27 () Int fresh_pf12_div_r)
(define-fun let28 () Int (+ let27 let26 let25))
(define-fun let29 () Int (* let18 let25))
(define-fun let30 () Int fresh_pf20_cmp_bit1)
(define-fun let31 () Int (* let30 let0))
(define-fun let32 () Int fresh_pf19_cmp_bit0)
(define-fun let33 () Int (+ let32 let31 let29))
(define-fun let34 () Bool (= (mod (- let33 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let18 let18))
(define-fun let36 () Bool (= (mod (- let35 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let30 let30))
(define-fun let38 () Bool (= (mod (- let37 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let32 let32))
(define-fun let40 () Bool (= (mod (- let39 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184510)
(define-fun let42 () Int fresh_pf11_div_q)
(define-fun let43 () Int (+ let42 let41))
(define-fun let44 () Int (* let20 let43))
(define-fun let45 () Bool (= (mod (- let44 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf17_is_zero_inv)
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Bool (= (mod (- let47 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (- let27))
(define-fun let50 () Int (+ let13 let49))
(define-fun let51 () Int (* let42 let10))
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int fresh_pf16_div_r_bit1)
(define-fun let54 () Int (* let53 let0))
(define-fun let55 () Int fresh_pf15_div_r_bit0)
(define-fun let56 () Int (+ let55 let54))
(define-fun let57 () Bool (= (mod (- let56 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let53 let53))
(define-fun let59 () Bool (= (mod (- let58 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let55 let55))
(define-fun let61 () Bool (= (mod (- let60 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Bool (= (mod (- let4 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let1 let1))
(define-fun let64 () Bool (= (mod (- let63 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let3 let3))
(define-fun let66 () Bool (= (mod (- let65 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (and let66 let64 let62 let61 let59 let57 let52 let48 let45 let40 let38 let36 let34 let24))
(define-fun let68 () Int fresh_pf10_cmp_bit2)
(define-fun let69 () Int fresh_pf7_is_zero)
(define-fun let70 () Int (- let69))
(define-fun let71 () Int (+ let70 let19))
(define-fun let72 () Int (* let71 let68))
(define-fun let73 () Bool (= (mod (- let72 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (- let11))
(define-fun let75 () Int fresh_pf1_div_r)
(define-fun let76 () Int (+ let75 let74 let25))
(define-fun let77 () Int (* let68 let25))
(define-fun let78 () Int fresh_pf9_cmp_bit1)
(define-fun let79 () Int (* let78 let0))
(define-fun let80 () Int fresh_pf8_cmp_bit0)
(define-fun let81 () Int (+ let80 let79 let77))
(define-fun let82 () Bool (= (mod (- let81 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let68 let68))
(define-fun let84 () Bool (= (mod (- let83 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let78 let78))
(define-fun let86 () Bool (= (mod (- let85 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let80 let80))
(define-fun let88 () Bool (= (mod (- let87 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int fresh_pf0_div_q)
(define-fun let90 () Int (+ let89 let41))
(define-fun let91 () Int (* let69 let90))
(define-fun let92 () Bool (= (mod (- let91 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int fresh_pf6_is_zero_inv)
(define-fun let94 () Int (* let93 let90))
(define-fun let95 () Bool (= (mod (- let94 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (- let75))
(define-fun let97 () Int (+ let14 let96))
(define-fun let98 () Int (* let89 let11))
(define-fun let99 () Bool (= (mod (- let98 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int fresh_pf5_div_r_bit1)
(define-fun let101 () Int (* let100 let0))
(define-fun let102 () Int fresh_pf4_div_r_bit0)
(define-fun let103 () Int (+ let102 let101))
(define-fun let104 () Bool (= (mod (- let103 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let100 let100))
(define-fun let106 () Bool (= (mod (- let105 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let102 let102))
(define-fun let108 () Bool (= (mod (- let107 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let8 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let5 let5))
(define-fun let111 () Bool (= (mod (- let110 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let7 let7))
(define-fun let113 () Bool (= (mod (- let112 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let111 let109 let108 let106 let104 let99 let95 let92 let88 let86 let84 let82 let73))
(define-fun let115 () Bool (and let114 let67 let16))
(define-fun let116 () Bool (=> let115 let9))
(define-fun let117 () Bool (not let116))
(define-fun let7!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let112!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let5!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let110!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let0!p () (Poly Int) (PConst 2))
(define-fun let6!p () (Poly Int) (PMul let5!p let0!p))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let102!p () (Poly Int) (PConst fresh_pf4_div_r_bit0))
(define-fun let107!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf5_div_r_bit1))
(define-fun let105!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let0!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let101!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let11!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let98!p () (Poly Int) (PMul let89!p let11!p))
(define-fun let14!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let96!p () (Poly Int) (PNeg let75!p))
(define-fun let97!p () (Poly Int) (PAdd let14!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf6_is_zero_inv))
(define-fun let41!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184510))
(define-fun let90!p () (Poly Int) (PAdd let89!p let41!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let90!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf7_is_zero))
(define-fun let70!p () (Poly Int) (PNeg let69!p))
(define-fun let19!p () (Poly Int) (PConst 1))
(define-fun let71!p () (Poly Int) (PAdd let70!p let19!p))
(define-fun let91!p () (Poly Int) (PMul let69!p let90!p))
(define-fun let17!p () (Poly Int) (PConst 0))
(define-fun let80!p () (Poly Int) (PConst fresh_pf8_cmp_bit0))
(define-fun let87!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf9_cmp_bit1))
(define-fun let85!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let68!p () (Poly Int) (PConst fresh_pf10_cmp_bit2))
(define-fun let83!p () (Poly Int) (PMul let68!p let68!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let0!p))
(define-fun let25!p () (Poly Int) (PConst 4))
(define-fun let77!p () (Poly Int) (PMul let68!p let25!p))
(define-fun let81!p () (Poly Int) (PAdd (PAdd let80!p let79!p) let77!p))
(define-fun let74!p () (Poly Int) (PNeg let11!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd let75!p let74!p) let25!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let68!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf13_div_q_bit0))
(define-fun let65!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf14_div_q_bit1))
(define-fun let63!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let2!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf11_div_q))
(define-fun let55!p () (Poly Int) (PConst fresh_pf15_div_r_bit0))
(define-fun let60!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf16_div_r_bit1))
(define-fun let58!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let0!p))
(define-fun let56!p () (Poly Int) (PAdd let55!p let54!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf12_div_r))
(define-fun let10!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let51!p () (Poly Int) (PMul let42!p let10!p))
(define-fun let13!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let49!p () (Poly Int) (PNeg let27!p))
(define-fun let50!p () (Poly Int) (PAdd let13!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf17_is_zero_inv))
(define-fun let43!p () (Poly Int) (PAdd let42!p let41!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf18_is_zero))
(define-fun let21!p () (Poly Int) (PNeg let20!p))
(define-fun let22!p () (Poly Int) (PAdd let21!p let19!p))
(define-fun let44!p () (Poly Int) (PMul let20!p let43!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf19_cmp_bit0))
(define-fun let39!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf20_cmp_bit1))
(define-fun let37!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf21_cmp_bit2))
(define-fun let35!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let0!p))
(define-fun let29!p () (Poly Int) (PMul let18!p let25!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let32!p let31!p) let29!p))
(define-fun let26!p () (Poly Int) (PNeg let10!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd let27!p let26!p) let25!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let18!p))
; native part
(assert (>= fresh_pf14_div_q_bit1 0)) ; native 0
(assert (< fresh_pf14_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_div_q_bit0 0)) ; native 2
(assert (< fresh_pf13_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 4
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 6
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_uint 0)) ; native 8
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_uint 0)) ; native 10
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_uint 0)) ; native 12
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_1_uint 0)) ; native 14
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf21_cmp_bit2 0)) ; native 16
(assert (< fresh_pf21_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf18_is_zero 0)) ; native 18
(assert (< fresh_pf18_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_div_r 0)) ; native 20
(assert (< fresh_pf12_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf20_cmp_bit1 0)) ; native 22
(assert (< fresh_pf20_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf19_cmp_bit0 0)) ; native 24
(assert (< fresh_pf19_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf11_div_q 0)) ; native 26
(assert (< fresh_pf11_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf17_is_zero_inv 0)) ; native 28
(assert (< fresh_pf17_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf16_div_r_bit1 0)) ; native 30
(assert (< fresh_pf16_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf15_div_r_bit0 0)) ; native 32
(assert (< fresh_pf15_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf10_cmp_bit2 0)) ; native 34
(assert (< fresh_pf10_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf7_is_zero 0)) ; native 36
(assert (< fresh_pf7_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf1_div_r 0)) ; native 38
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf9_cmp_bit1 0)) ; native 40
(assert (< fresh_pf9_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf8_cmp_bit0 0)) ; native 42
(assert (< fresh_pf8_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf0_div_q 0)) ; native 44
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf6_is_zero_inv 0)) ; native 46
(assert (< fresh_pf6_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf5_div_r_bit1 0)) ; native 48
(assert (< fresh_pf5_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf4_div_r_bit0 0)) ; native 50
(assert (< fresh_pf4_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert let113) ; native 52
(assert let111) ; native 53
(assert let109) ; native 54
(assert let108) ; native 55
(assert let106) ; native 56
(assert let104) ; native 57
(assert let99) ; native 58
(assert let95) ; native 59
(assert let92) ; native 60
(assert let88) ; native 61
(assert let86) ; native 62
(assert let84) ; native 63
(assert let82) ; native 64
(assert let73) ; native 65
(assert let66) ; native 66
(assert let64) ; native 67
(assert let62) ; native 68
(assert let61) ; native 69
(assert let59) ; native 70
(assert let57) ; native 71
(assert let52) ; native 72
(assert let48) ; native 73
(assert let45) ; native 74
(assert let40) ; native 75
(assert let38) ; native 76
(assert let36) ; native 77
(assert let34) ; native 78
(assert let24) ; native 79
(assert let15) ; native 80
(assert let12) ; native 81
(assert (not let9)) ; native 82
; algebraic part
(assert (eqmodP1 let112!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let110!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let8!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let107!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let105!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let103!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let98!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let94!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let91!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let87!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let85!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let83!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let81!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let72!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let65!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let63!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let4!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let60!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let58!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let56!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let47!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let44!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let39!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let37!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let35!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let33!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let23!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let11!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (not (eqmodP1 let8!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 82
(check-sat)
(exit)
