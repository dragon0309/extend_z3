; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/1/1/1 other 60/0/60/0; selectors 0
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
(declare-fun fresh_pf25_cmp_bit12 () Int)
(declare-fun fresh_pf12_cmp_bit12 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf24_cmp_bit11 () Int)
(declare-fun fresh_pf23_cmp_bit10 () Int)
(declare-fun fresh_pf22_cmp_bit9 () Int)
(declare-fun fresh_pf21_cmp_bit8 () Int)
(declare-fun fresh_pf20_cmp_bit7 () Int)
(declare-fun fresh_pf19_cmp_bit6 () Int)
(declare-fun fresh_pf18_cmp_bit5 () Int)
(declare-fun fresh_pf17_cmp_bit4 () Int)
(declare-fun fresh_pf16_cmp_bit3 () Int)
(declare-fun fresh_pf15_cmp_bit2 () Int)
(declare-fun fresh_pf14_cmp_bit1 () Int)
(declare-fun fresh_pf13_cmp_bit0 () Int)
(declare-fun fresh_pf11_cmp_bit11 () Int)
(declare-fun fresh_pf10_cmp_bit10 () Int)
(declare-fun fresh_pf9_cmp_bit9 () Int)
(declare-fun fresh_pf8_cmp_bit8 () Int)
(declare-fun fresh_pf7_cmp_bit7 () Int)
(declare-fun fresh_pf6_cmp_bit6 () Int)
(declare-fun fresh_pf5_cmp_bit5 () Int)
(declare-fun fresh_pf4_cmp_bit4 () Int)
(declare-fun fresh_pf3_cmp_bit3 () Int)
(declare-fun fresh_pf2_cmp_bit2 () Int)
(declare-fun fresh_pf1_cmp_bit1 () Int)
(declare-fun fresh_pf0_cmp_bit0 () Int)
(define-fun let0 () Int fresh_pf25_cmp_bit12)
(define-fun let1 () Int fresh_pf12_cmp_bit12)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 4096)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 2048)
(define-fun let15 () Int fresh_pf24_cmp_bit11)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 1024)
(define-fun let18 () Int fresh_pf23_cmp_bit10)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 512)
(define-fun let21 () Int fresh_pf22_cmp_bit9)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 256)
(define-fun let24 () Int fresh_pf21_cmp_bit8)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 128)
(define-fun let27 () Int fresh_pf20_cmp_bit7)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 64)
(define-fun let30 () Int fresh_pf19_cmp_bit6)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 32)
(define-fun let33 () Int fresh_pf18_cmp_bit5)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 16)
(define-fun let36 () Int fresh_pf17_cmp_bit4)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 8)
(define-fun let39 () Int fresh_pf16_cmp_bit3)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 4)
(define-fun let42 () Int fresh_pf15_cmp_bit2)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 2)
(define-fun let45 () Int fresh_pf14_cmp_bit1)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int fresh_pf13_cmp_bit0)
(define-fun let48 () Int (+ let47 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let49 () Bool (= (mod (- let48 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let0 let0))
(define-fun let51 () Bool (= (mod (- let50 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let15 let15))
(define-fun let53 () Bool (= (mod (- let52 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let18 let18))
(define-fun let55 () Bool (= (mod (- let54 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let21 let21))
(define-fun let57 () Bool (= (mod (- let56 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let24 let24))
(define-fun let59 () Bool (= (mod (- let58 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let27 let27))
(define-fun let61 () Bool (= (mod (- let60 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let30 let30))
(define-fun let63 () Bool (= (mod (- let62 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let33 let33))
(define-fun let65 () Bool (= (mod (- let64 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let36 let36))
(define-fun let67 () Bool (= (mod (- let66 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let39 let39))
(define-fun let69 () Bool (= (mod (- let68 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let42 let42))
(define-fun let71 () Bool (= (mod (- let70 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let45 let45))
(define-fun let73 () Bool (= (mod (- let72 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let47 let47))
(define-fun let75 () Bool (= (mod (- let74 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let73 let71 let69 let67 let65 let63 let61 let59 let57 let55 let53 let51 let49))
(define-fun let77 () Int (- let4))
(define-fun let78 () Int (+ let7 let77 let10))
(define-fun let79 () Int (* let1 let10))
(define-fun let80 () Int fresh_pf11_cmp_bit11)
(define-fun let81 () Int (* let80 let14))
(define-fun let82 () Int fresh_pf10_cmp_bit10)
(define-fun let83 () Int (* let82 let17))
(define-fun let84 () Int fresh_pf9_cmp_bit9)
(define-fun let85 () Int (* let84 let20))
(define-fun let86 () Int fresh_pf8_cmp_bit8)
(define-fun let87 () Int (* let86 let23))
(define-fun let88 () Int fresh_pf7_cmp_bit7)
(define-fun let89 () Int (* let88 let26))
(define-fun let90 () Int fresh_pf6_cmp_bit6)
(define-fun let91 () Int (* let90 let29))
(define-fun let92 () Int fresh_pf5_cmp_bit5)
(define-fun let93 () Int (* let92 let32))
(define-fun let94 () Int fresh_pf4_cmp_bit4)
(define-fun let95 () Int (* let94 let35))
(define-fun let96 () Int fresh_pf3_cmp_bit3)
(define-fun let97 () Int (* let96 let38))
(define-fun let98 () Int fresh_pf2_cmp_bit2)
(define-fun let99 () Int (* let98 let41))
(define-fun let100 () Int fresh_pf1_cmp_bit1)
(define-fun let101 () Int (* let100 let44))
(define-fun let102 () Int fresh_pf0_cmp_bit0)
(define-fun let103 () Int (+ let102 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83 let81 let79))
(define-fun let104 () Bool (= (mod (- let103 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let1 let1))
(define-fun let106 () Bool (= (mod (- let105 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let80 let80))
(define-fun let108 () Bool (= (mod (- let107 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let82 let82))
(define-fun let110 () Bool (= (mod (- let109 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let84 let84))
(define-fun let112 () Bool (= (mod (- let111 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let86 let86))
(define-fun let114 () Bool (= (mod (- let113 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let88 let88))
(define-fun let116 () Bool (= (mod (- let115 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let90 let90))
(define-fun let118 () Bool (= (mod (- let117 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let92 let92))
(define-fun let120 () Bool (= (mod (- let119 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let94 let94))
(define-fun let122 () Bool (= (mod (- let121 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let96 let96))
(define-fun let124 () Bool (= (mod (- let123 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let98 let98))
(define-fun let126 () Bool (= (mod (- let125 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let100 let100))
(define-fun let128 () Bool (= (mod (- let127 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let102 let102))
(define-fun let130 () Bool (= (mod (- let129 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (and let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106 let104))
(define-fun let132 () Bool (and let131 let76 let9))
(define-fun let133 () Bool (=> let132 let2))
(define-fun let134 () Bool (not let133))
(define-fun let102!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let129!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let127!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let125!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let123!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let121!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let119!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let117!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let88!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let115!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let86!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let113!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let111!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let109!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let107!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let105!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let44!p () (Poly Int) (PConst 2))
(define-fun let101!p () (Poly Int) (PMul let100!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 4))
(define-fun let99!p () (Poly Int) (PMul let98!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 8))
(define-fun let97!p () (Poly Int) (PMul let96!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 16))
(define-fun let95!p () (Poly Int) (PMul let94!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 32))
(define-fun let93!p () (Poly Int) (PMul let92!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 64))
(define-fun let91!p () (Poly Int) (PMul let90!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 128))
(define-fun let89!p () (Poly Int) (PMul let88!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 256))
(define-fun let87!p () (Poly Int) (PMul let86!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 512))
(define-fun let85!p () (Poly Int) (PMul let84!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 1024))
(define-fun let83!p () (Poly Int) (PMul let82!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 2048))
(define-fun let81!p () (Poly Int) (PMul let80!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 4096))
(define-fun let79!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let103!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let102!p let101!p) let99!p) let97!p) let95!p) let93!p) let91!p) let89!p) let87!p) let85!p) let83!p) let81!p) let79!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let77!p () (Poly Int) (PNeg let4!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd let7!p let77!p) let10!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf13_cmp_bit0))
(define-fun let74!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf14_cmp_bit1))
(define-fun let72!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf15_cmp_bit2))
(define-fun let70!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf16_cmp_bit3))
(define-fun let68!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf17_cmp_bit4))
(define-fun let66!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf18_cmp_bit5))
(define-fun let64!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf19_cmp_bit6))
(define-fun let62!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf20_cmp_bit7))
(define-fun let60!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf21_cmp_bit8))
(define-fun let58!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf22_cmp_bit9))
(define-fun let56!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf23_cmp_bit10))
(define-fun let54!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf24_cmp_bit11))
(define-fun let52!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf25_cmp_bit12))
(define-fun let50!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let44!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let47!p let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf25_cmp_bit12 0)) ; native 0
(assert (< fresh_pf25_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 2
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf24_cmp_bit11 0)) ; native 12
(assert (< fresh_pf24_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf23_cmp_bit10 0)) ; native 14
(assert (< fresh_pf23_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf22_cmp_bit9 0)) ; native 16
(assert (< fresh_pf22_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf21_cmp_bit8 0)) ; native 18
(assert (< fresh_pf21_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf20_cmp_bit7 0)) ; native 20
(assert (< fresh_pf20_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf19_cmp_bit6 0)) ; native 22
(assert (< fresh_pf19_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf18_cmp_bit5 0)) ; native 24
(assert (< fresh_pf18_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf17_cmp_bit4 0)) ; native 26
(assert (< fresh_pf17_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf16_cmp_bit3 0)) ; native 28
(assert (< fresh_pf16_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf15_cmp_bit2 0)) ; native 30
(assert (< fresh_pf15_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf14_cmp_bit1 0)) ; native 32
(assert (< fresh_pf14_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf13_cmp_bit0 0)) ; native 34
(assert (< fresh_pf13_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 36
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 38
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 40
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 42
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 44
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 46
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 48
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 50
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 52
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 54
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 56
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 58
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert let130) ; native 60
(assert let128) ; native 61
(assert let126) ; native 62
(assert let124) ; native 63
(assert let122) ; native 64
(assert let120) ; native 65
(assert let118) ; native 66
(assert let116) ; native 67
(assert let114) ; native 68
(assert let112) ; native 69
(assert let110) ; native 70
(assert let108) ; native 71
(assert let106) ; native 72
(assert let104) ; native 73
(assert let75) ; native 74
(assert let73) ; native 75
(assert let71) ; native 76
(assert let69) ; native 77
(assert let67) ; native 78
(assert let65) ; native 79
(assert let63) ; native 80
(assert let61) ; native 81
(assert let59) ; native 82
(assert let57) ; native 83
(assert let55) ; native 84
(assert let53) ; native 85
(assert let51) ; native 86
(assert let49) ; native 87
(assert let8) ; native 88
(assert let5) ; native 89
(assert (not let2)) ; native 90
; algebraic part
(assert (eqmodP1 let129!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let127!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let125!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let123!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let121!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let119!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let117!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let115!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let113!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let111!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let109!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let107!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let105!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let103!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let74!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let72!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let70!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let68!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let66!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let64!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let62!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let60!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let58!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let56!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let54!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let52!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let50!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let48!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 90
(check-sat)
(exit)
