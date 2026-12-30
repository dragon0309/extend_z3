; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvslt_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun b_def_2_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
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
(define-fun let3 () Int b_def_2_bit4)
(define-fun let4 () Int b_def_1_bit4)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit3)
(define-fun let7 () Int b_def_1_bit3)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit2)
(define-fun let10 () Int b_def_1_bit2)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit1)
(define-fun let13 () Int b_def_1_bit1)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit0)
(define-fun let16 () Int b_def_1_bit0)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Bool (and let17 let14 let11 let8 let5))
(define-fun let19 () Int a_def_2_bit4)
(define-fun let20 () Int a_def_1_bit4)
(define-fun let21 () Bool (= (mod (- let20 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int a_def_2_bit3)
(define-fun let23 () Int a_def_1_bit3)
(define-fun let24 () Bool (= (mod (- let23 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int a_def_2_bit2)
(define-fun let26 () Int a_def_1_bit2)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int a_def_2_bit1)
(define-fun let29 () Int a_def_1_bit1)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int a_def_2_bit0)
(define-fun let32 () Int a_def_1_bit0)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Bool (and let33 let30 let27 let24 let21))
(define-fun let35 () Bool (and let34 let18))
(define-fun let36 () Int 31)
(define-fun let37 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184497)
(define-fun let38 () Int (* let19 let37))
(define-fun let39 () Int 8)
(define-fun let40 () Int (* let22 let39))
(define-fun let41 () Int 4)
(define-fun let42 () Int (* let25 let41))
(define-fun let43 () Int 2)
(define-fun let44 () Int (* let28 let43))
(define-fun let45 () Int (+ let31 let44 let42 let40 let38))
(define-fun let46 () Int (- let45))
(define-fun let47 () Int (* let3 let37))
(define-fun let48 () Int (* let6 let39))
(define-fun let49 () Int (* let9 let41))
(define-fun let50 () Int (* let12 let43))
(define-fun let51 () Int (+ let15 let50 let49 let48 let47))
(define-fun let52 () Int (+ let51 let46 let36))
(define-fun let53 () Int 32)
(define-fun let54 () Int (* let0 let53))
(define-fun let55 () Int 16)
(define-fun let56 () Int fresh_pf10_cmp_bit4)
(define-fun let57 () Int (* let56 let55))
(define-fun let58 () Int fresh_pf9_cmp_bit3)
(define-fun let59 () Int (* let58 let39))
(define-fun let60 () Int fresh_pf8_cmp_bit2)
(define-fun let61 () Int (* let60 let41))
(define-fun let62 () Int fresh_pf7_cmp_bit1)
(define-fun let63 () Int (* let62 let43))
(define-fun let64 () Int fresh_pf6_cmp_bit0)
(define-fun let65 () Int (+ let64 let63 let61 let59 let57 let54))
(define-fun let66 () Bool (= (mod (- let65 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let0 let0))
(define-fun let68 () Bool (= (mod (- let67 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let56 let56))
(define-fun let70 () Bool (= (mod (- let69 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let58 let58))
(define-fun let72 () Bool (= (mod (- let71 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let60 let60))
(define-fun let74 () Bool (= (mod (- let73 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let62 let62))
(define-fun let76 () Bool (= (mod (- let75 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let64 let64))
(define-fun let78 () Bool (= (mod (- let77 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Bool (and let78 let76 let74 let72 let70 let68 let66))
(define-fun let80 () Int (* let20 let37))
(define-fun let81 () Int (* let23 let39))
(define-fun let82 () Int (* let26 let41))
(define-fun let83 () Int (* let29 let43))
(define-fun let84 () Int (+ let32 let83 let82 let81 let80))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (* let4 let37))
(define-fun let87 () Int (* let7 let39))
(define-fun let88 () Int (* let10 let41))
(define-fun let89 () Int (* let13 let43))
(define-fun let90 () Int (+ let16 let89 let88 let87 let86))
(define-fun let91 () Int (+ let90 let85 let36))
(define-fun let92 () Int (* let1 let53))
(define-fun let93 () Int fresh_pf4_cmp_bit4)
(define-fun let94 () Int (* let93 let55))
(define-fun let95 () Int fresh_pf3_cmp_bit3)
(define-fun let96 () Int (* let95 let39))
(define-fun let97 () Int fresh_pf2_cmp_bit2)
(define-fun let98 () Int (* let97 let41))
(define-fun let99 () Int fresh_pf1_cmp_bit1)
(define-fun let100 () Int (* let99 let43))
(define-fun let101 () Int fresh_pf0_cmp_bit0)
(define-fun let102 () Int (+ let101 let100 let98 let96 let94 let92))
(define-fun let103 () Bool (= (mod (- let102 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let1 let1))
(define-fun let105 () Bool (= (mod (- let104 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let93 let93))
(define-fun let107 () Bool (= (mod (- let106 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let95 let95))
(define-fun let109 () Bool (= (mod (- let108 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let97 let97))
(define-fun let111 () Bool (= (mod (- let110 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let99 let99))
(define-fun let113 () Bool (= (mod (- let112 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let101 let101))
(define-fun let115 () Bool (= (mod (- let114 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Bool (and let115 let113 let111 let109 let107 let105 let103))
(define-fun let117 () Bool (and let116 let79 let35))
(define-fun let118 () Bool (=> let117 let2))
(define-fun let119 () Bool (not let118))
(define-fun let101!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let114!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let112!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let110!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let108!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let106!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let104!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let43!p () (Poly Int) (PConst 2))
(define-fun let100!p () (Poly Int) (PMul let99!p let43!p))
(define-fun let41!p () (Poly Int) (PConst 4))
(define-fun let98!p () (Poly Int) (PMul let97!p let41!p))
(define-fun let39!p () (Poly Int) (PConst 8))
(define-fun let96!p () (Poly Int) (PMul let95!p let39!p))
(define-fun let55!p () (Poly Int) (PConst 16))
(define-fun let94!p () (Poly Int) (PMul let93!p let55!p))
(define-fun let53!p () (Poly Int) (PConst 32))
(define-fun let92!p () (Poly Int) (PMul let1!p let53!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let101!p let100!p) let98!p) let96!p) let94!p) let92!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let89!p () (Poly Int) (PMul let13!p let43!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let88!p () (Poly Int) (PMul let10!p let41!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let87!p () (Poly Int) (PMul let7!p let39!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let37!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184497))
(define-fun let86!p () (Poly Int) (PMul let4!p let37!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let16!p let89!p) let88!p) let87!p) let86!p))
(define-fun let32!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let29!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let83!p () (Poly Int) (PMul let29!p let43!p))
(define-fun let26!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let82!p () (Poly Int) (PMul let26!p let41!p))
(define-fun let23!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let81!p () (Poly Int) (PMul let23!p let39!p))
(define-fun let20!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let80!p () (Poly Int) (PMul let20!p let37!p))
(define-fun let84!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let32!p let83!p) let82!p) let81!p) let80!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let36!p () (Poly Int) (PConst 31))
(define-fun let91!p () (Poly Int) (PAdd (PAdd let90!p let85!p) let36!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf6_cmp_bit0))
(define-fun let77!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf7_cmp_bit1))
(define-fun let75!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf8_cmp_bit2))
(define-fun let73!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf9_cmp_bit3))
(define-fun let71!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf10_cmp_bit4))
(define-fun let69!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_cmp_bit5))
(define-fun let67!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let43!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let41!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let39!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let55!p))
(define-fun let54!p () (Poly Int) (PMul let0!p let53!p))
(define-fun let65!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let64!p let63!p) let61!p) let59!p) let57!p) let54!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let50!p () (Poly Int) (PMul let12!p let43!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let49!p () (Poly Int) (PMul let9!p let41!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let48!p () (Poly Int) (PMul let6!p let39!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let47!p () (Poly Int) (PMul let3!p let37!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let15!p let50!p) let49!p) let48!p) let47!p))
(define-fun let31!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let28!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let44!p () (Poly Int) (PMul let28!p let43!p))
(define-fun let25!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let42!p () (Poly Int) (PMul let25!p let41!p))
(define-fun let22!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let40!p () (Poly Int) (PMul let22!p let39!p))
(define-fun let19!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let38!p () (Poly Int) (PMul let19!p let37!p))
(define-fun let45!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let31!p let44!p) let42!p) let40!p) let38!p))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let52!p () (Poly Int) (PAdd (PAdd let51!p let46!p) let36!p))
; native part
(assert (>= fresh_pf11_cmp_bit5 0)) ; native 0
(assert (< fresh_pf11_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 2
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit4 0)) ; native 4
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit4 0)) ; native 6
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit3 0)) ; native 8
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit3 0)) ; native 10
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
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
(assert (>= a_def_2_bit4 0)) ; native 24
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit4 0)) ; native 26
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit3 0)) ; native 28
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit3 0)) ; native 30
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit2 0)) ; native 32
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit2 0)) ; native 34
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit1 0)) ; native 36
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit1 0)) ; native 38
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit0 0)) ; native 40
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit0 0)) ; native 42
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf10_cmp_bit4 0)) ; native 44
(assert (< fresh_pf10_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf9_cmp_bit3 0)) ; native 46
(assert (< fresh_pf9_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf8_cmp_bit2 0)) ; native 48
(assert (< fresh_pf8_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf7_cmp_bit1 0)) ; native 50
(assert (< fresh_pf7_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf6_cmp_bit0 0)) ; native 52
(assert (< fresh_pf6_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 54
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 56
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 58
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 60
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 62
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let115) ; native 64
(assert let113) ; native 65
(assert let111) ; native 66
(assert let109) ; native 67
(assert let107) ; native 68
(assert let105) ; native 69
(assert let103) ; native 70
(assert let78) ; native 71
(assert let76) ; native 72
(assert let74) ; native 73
(assert let72) ; native 74
(assert let70) ; native 75
(assert let68) ; native 76
(assert let66) ; native 77
(assert let33) ; native 78
(assert let30) ; native 79
(assert let27) ; native 80
(assert let24) ; native 81
(assert let21) ; native 82
(assert let17) ; native 83
(assert let14) ; native 84
(assert let11) ; native 85
(assert let8) ; native 86
(assert let5) ; native 87
(assert (not let2)) ; native 88
; algebraic part
(assert (eqmodP1 let114!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let112!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let110!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let108!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let106!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let104!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let102!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let77!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let75!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let73!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let71!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let69!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let67!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let65!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let23!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let20!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 88
(check-sat)
(exit)
