; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvurem_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun fresh_pf21_div_r_bit2 () Int)
(declare-fun fresh_pf20_div_r_bit1 () Int)
(declare-fun fresh_pf19_div_r_bit0 () Int)
(declare-fun fresh_pf7_div_r_bit2 () Int)
(declare-fun fresh_pf6_div_r_bit1 () Int)
(declare-fun fresh_pf5_div_r_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf27_cmp_bit3 () Int)
(declare-fun fresh_pf23_is_zero () Int)
(declare-fun fresh_pf15_div_r () Int)
(declare-fun fresh_pf26_cmp_bit2 () Int)
(declare-fun fresh_pf25_cmp_bit1 () Int)
(declare-fun fresh_pf24_cmp_bit0 () Int)
(declare-fun fresh_pf14_div_q () Int)
(declare-fun fresh_pf22_is_zero_inv () Int)
(declare-fun fresh_pf18_div_q_bit2 () Int)
(declare-fun fresh_pf17_div_q_bit1 () Int)
(declare-fun fresh_pf16_div_q_bit0 () Int)
(declare-fun fresh_pf13_cmp_bit3 () Int)
(declare-fun fresh_pf9_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf12_cmp_bit2 () Int)
(declare-fun fresh_pf11_cmp_bit1 () Int)
(declare-fun fresh_pf10_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf8_is_zero_inv () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(define-fun let0 () Int 4)
(define-fun let1 () Int fresh_pf21_div_r_bit2)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 2)
(define-fun let4 () Int fresh_pf20_div_r_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int fresh_pf19_div_r_bit0)
(define-fun let7 () Int (+ let6 let5 let2))
(define-fun let8 () Int fresh_pf7_div_r_bit2)
(define-fun let9 () Int (* let8 let0))
(define-fun let10 () Int fresh_pf6_div_r_bit1)
(define-fun let11 () Int (* let10 let3))
(define-fun let12 () Int fresh_pf5_div_r_bit0)
(define-fun let13 () Int (+ let12 let11 let9))
(define-fun let14 () Bool (= (mod (- let13 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_uint)
(define-fun let16 () Int b_def_1_uint)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int a_def_2_uint)
(define-fun let19 () Int a_def_1_uint)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let17))
(define-fun let22 () Int 0)
(define-fun let23 () Int fresh_pf27_cmp_bit3)
(define-fun let24 () Int 1)
(define-fun let25 () Int fresh_pf23_is_zero)
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let26 let24))
(define-fun let28 () Int (* let27 let23))
(define-fun let29 () Bool (= (mod (- let28 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int 8)
(define-fun let31 () Int (- let15))
(define-fun let32 () Int fresh_pf15_div_r)
(define-fun let33 () Int (+ let32 let31 let30))
(define-fun let34 () Int (* let23 let30))
(define-fun let35 () Int fresh_pf26_cmp_bit2)
(define-fun let36 () Int (* let35 let0))
(define-fun let37 () Int fresh_pf25_cmp_bit1)
(define-fun let38 () Int (* let37 let3))
(define-fun let39 () Int fresh_pf24_cmp_bit0)
(define-fun let40 () Int (+ let39 let38 let36 let34))
(define-fun let41 () Bool (= (mod (- let40 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let23 let23))
(define-fun let43 () Bool (= (mod (- let42 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let35 let35))
(define-fun let45 () Bool (= (mod (- let44 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let37 let37))
(define-fun let47 () Bool (= (mod (- let46 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let39 let39))
(define-fun let49 () Bool (= (mod (- let48 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184506)
(define-fun let51 () Int fresh_pf14_div_q)
(define-fun let52 () Int (+ let51 let50))
(define-fun let53 () Int (* let25 let52))
(define-fun let54 () Bool (= (mod (- let53 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int fresh_pf22_is_zero_inv)
(define-fun let56 () Int (* let55 let52))
(define-fun let57 () Bool (= (mod (- let56 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (- let32))
(define-fun let59 () Int (+ let18 let58))
(define-fun let60 () Int (* let51 let15))
(define-fun let61 () Bool (= (mod (- let60 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Bool (= (mod (- let7 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let1 let1))
(define-fun let64 () Bool (= (mod (- let63 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let4 let4))
(define-fun let66 () Bool (= (mod (- let65 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let6 let6))
(define-fun let68 () Bool (= (mod (- let67 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int fresh_pf18_div_q_bit2)
(define-fun let70 () Int (* let69 let0))
(define-fun let71 () Int fresh_pf17_div_q_bit1)
(define-fun let72 () Int (* let71 let3))
(define-fun let73 () Int fresh_pf16_div_q_bit0)
(define-fun let74 () Int (+ let73 let72 let70))
(define-fun let75 () Bool (= (mod (- let74 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let69 let69))
(define-fun let77 () Bool (= (mod (- let76 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let71 let71))
(define-fun let79 () Bool (= (mod (- let78 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let73 let73))
(define-fun let81 () Bool (= (mod (- let80 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Bool (and let81 let79 let77 let75 let68 let66 let64 let62 let61 let57 let54 let49 let47 let45 let43 let41 let29))
(define-fun let83 () Int fresh_pf13_cmp_bit3)
(define-fun let84 () Int fresh_pf9_is_zero)
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (+ let85 let24))
(define-fun let87 () Int (* let86 let83))
(define-fun let88 () Bool (= (mod (- let87 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (- let16))
(define-fun let90 () Int fresh_pf1_div_r)
(define-fun let91 () Int (+ let90 let89 let30))
(define-fun let92 () Int (* let83 let30))
(define-fun let93 () Int fresh_pf12_cmp_bit2)
(define-fun let94 () Int (* let93 let0))
(define-fun let95 () Int fresh_pf11_cmp_bit1)
(define-fun let96 () Int (* let95 let3))
(define-fun let97 () Int fresh_pf10_cmp_bit0)
(define-fun let98 () Int (+ let97 let96 let94 let92))
(define-fun let99 () Bool (= (mod (- let98 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let83 let83))
(define-fun let101 () Bool (= (mod (- let100 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let93 let93))
(define-fun let103 () Bool (= (mod (- let102 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let95 let95))
(define-fun let105 () Bool (= (mod (- let104 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let97 let97))
(define-fun let107 () Bool (= (mod (- let106 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int fresh_pf0_div_q)
(define-fun let109 () Int (+ let108 let50))
(define-fun let110 () Int (* let84 let109))
(define-fun let111 () Bool (= (mod (- let110 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int fresh_pf8_is_zero_inv)
(define-fun let113 () Int (* let112 let109))
(define-fun let114 () Bool (= (mod (- let113 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (- let90))
(define-fun let116 () Int (+ let19 let115))
(define-fun let117 () Int (* let108 let16))
(define-fun let118 () Bool (= (mod (- let117 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Bool (= (mod (- let13 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let8 let8))
(define-fun let121 () Bool (= (mod (- let120 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let10 let10))
(define-fun let123 () Bool (= (mod (- let122 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let12 let12))
(define-fun let125 () Bool (= (mod (- let124 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int fresh_pf4_div_q_bit2)
(define-fun let127 () Int (* let126 let0))
(define-fun let128 () Int fresh_pf3_div_q_bit1)
(define-fun let129 () Int (* let128 let3))
(define-fun let130 () Int fresh_pf2_div_q_bit0)
(define-fun let131 () Int (+ let130 let129 let127))
(define-fun let132 () Bool (= (mod (- let131 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let126 let126))
(define-fun let134 () Bool (= (mod (- let133 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let128 let128))
(define-fun let136 () Bool (= (mod (- let135 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let130 let130))
(define-fun let138 () Bool (= (mod (- let137 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Bool (and let138 let136 let134 let132 let125 let123 let121 let119 let118 let114 let111 let107 let105 let103 let101 let99 let88))
(define-fun let140 () Bool (and let139 let82 let21))
(define-fun let141 () Bool (=> let140 let14))
(define-fun let142 () Bool (not let141))
(define-fun let130!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let137!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let135!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let133!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let3!p () (Poly Int) (PConst 2))
(define-fun let129!p () (Poly Int) (PMul let128!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 4))
(define-fun let127!p () (Poly Int) (PMul let126!p let0!p))
(define-fun let131!p () (Poly Int) (PAdd (PAdd let130!p let129!p) let127!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let12!p () (Poly Int) (PConst fresh_pf5_div_r_bit0))
(define-fun let124!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf6_div_r_bit1))
(define-fun let122!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let8!p () (Poly Int) (PConst fresh_pf7_div_r_bit2))
(define-fun let120!p () (Poly Int) (PMul let8!p let8!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let9!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let16!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let117!p () (Poly Int) (PMul let108!p let16!p))
(define-fun let19!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let115!p () (Poly Int) (PNeg let90!p))
(define-fun let116!p () (Poly Int) (PAdd let19!p let115!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf8_is_zero_inv))
(define-fun let50!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184506))
(define-fun let109!p () (Poly Int) (PAdd let108!p let50!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let109!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf9_is_zero))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let24!p () (Poly Int) (PConst 1))
(define-fun let86!p () (Poly Int) (PAdd let85!p let24!p))
(define-fun let110!p () (Poly Int) (PMul let84!p let109!p))
(define-fun let22!p () (Poly Int) (PConst 0))
(define-fun let97!p () (Poly Int) (PConst fresh_pf10_cmp_bit0))
(define-fun let106!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf11_cmp_bit1))
(define-fun let104!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf12_cmp_bit2))
(define-fun let102!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf13_cmp_bit3))
(define-fun let100!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let3!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let0!p))
(define-fun let30!p () (Poly Int) (PConst 8))
(define-fun let92!p () (Poly Int) (PMul let83!p let30!p))
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd let97!p let96!p) let94!p) let92!p))
(define-fun let89!p () (Poly Int) (PNeg let16!p))
(define-fun let91!p () (Poly Int) (PAdd (PAdd let90!p let89!p) let30!p))
(define-fun let87!p () (Poly Int) (PMul let86!p let83!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf16_div_q_bit0))
(define-fun let80!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf17_div_q_bit1))
(define-fun let78!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf18_div_q_bit2))
(define-fun let76!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let3!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let0!p))
(define-fun let74!p () (Poly Int) (PAdd (PAdd let73!p let72!p) let70!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf14_div_q))
(define-fun let6!p () (Poly Int) (PConst fresh_pf19_div_r_bit0))
(define-fun let67!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf20_div_r_bit1))
(define-fun let65!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf21_div_r_bit2))
(define-fun let63!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let2!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf15_div_r))
(define-fun let15!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let60!p () (Poly Int) (PMul let51!p let15!p))
(define-fun let18!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let58!p () (Poly Int) (PNeg let32!p))
(define-fun let59!p () (Poly Int) (PAdd let18!p let58!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf22_is_zero_inv))
(define-fun let52!p () (Poly Int) (PAdd let51!p let50!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let52!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf23_is_zero))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd let26!p let24!p))
(define-fun let53!p () (Poly Int) (PMul let25!p let52!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf24_cmp_bit0))
(define-fun let48!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf25_cmp_bit1))
(define-fun let46!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf26_cmp_bit2))
(define-fun let44!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf27_cmp_bit3))
(define-fun let42!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let38!p () (Poly Int) (PMul let37!p let3!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let0!p))
(define-fun let34!p () (Poly Int) (PMul let23!p let30!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd (PAdd let39!p let38!p) let36!p) let34!p))
(define-fun let31!p () (Poly Int) (PNeg let15!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let32!p let31!p) let30!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let23!p))
; native part
(assert (>= fresh_pf21_div_r_bit2 0)) ; native 0
(assert (< fresh_pf21_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf20_div_r_bit1 0)) ; native 2
(assert (< fresh_pf20_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_div_r_bit0 0)) ; native 4
(assert (< fresh_pf19_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_div_r_bit2 0)) ; native 6
(assert (< fresh_pf7_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_div_r_bit1 0)) ; native 8
(assert (< fresh_pf6_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf5_div_r_bit0 0)) ; native 10
(assert (< fresh_pf5_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_uint 0)) ; native 12
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_uint 0)) ; native 14
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_uint 0)) ; native 16
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_1_uint 0)) ; native 18
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf27_cmp_bit3 0)) ; native 20
(assert (< fresh_pf27_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf23_is_zero 0)) ; native 22
(assert (< fresh_pf23_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf15_div_r 0)) ; native 24
(assert (< fresh_pf15_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf26_cmp_bit2 0)) ; native 26
(assert (< fresh_pf26_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf25_cmp_bit1 0)) ; native 28
(assert (< fresh_pf25_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf24_cmp_bit0 0)) ; native 30
(assert (< fresh_pf24_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf14_div_q 0)) ; native 32
(assert (< fresh_pf14_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf22_is_zero_inv 0)) ; native 34
(assert (< fresh_pf22_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf18_div_q_bit2 0)) ; native 36
(assert (< fresh_pf18_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf17_div_q_bit1 0)) ; native 38
(assert (< fresh_pf17_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf16_div_q_bit0 0)) ; native 40
(assert (< fresh_pf16_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf13_cmp_bit3 0)) ; native 42
(assert (< fresh_pf13_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf9_is_zero 0)) ; native 44
(assert (< fresh_pf9_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf1_div_r 0)) ; native 46
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf12_cmp_bit2 0)) ; native 48
(assert (< fresh_pf12_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf11_cmp_bit1 0)) ; native 50
(assert (< fresh_pf11_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf10_cmp_bit0 0)) ; native 52
(assert (< fresh_pf10_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf0_div_q 0)) ; native 54
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf8_is_zero_inv 0)) ; native 56
(assert (< fresh_pf8_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 58
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 60
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 62
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let138) ; native 64
(assert let136) ; native 65
(assert let134) ; native 66
(assert let132) ; native 67
(assert let125) ; native 68
(assert let123) ; native 69
(assert let121) ; native 70
(assert let119) ; native 71
(assert let118) ; native 72
(assert let114) ; native 73
(assert let111) ; native 74
(assert let107) ; native 75
(assert let105) ; native 76
(assert let103) ; native 77
(assert let101) ; native 78
(assert let99) ; native 79
(assert let88) ; native 80
(assert let81) ; native 81
(assert let79) ; native 82
(assert let77) ; native 83
(assert let75) ; native 84
(assert let68) ; native 85
(assert let66) ; native 86
(assert let64) ; native 87
(assert let62) ; native 88
(assert let61) ; native 89
(assert let57) ; native 90
(assert let54) ; native 91
(assert let49) ; native 92
(assert let47) ; native 93
(assert let45) ; native 94
(assert let43) ; native 95
(assert let41) ; native 96
(assert let29) ; native 97
(assert let20) ; native 98
(assert let17) ; native 99
(assert (not let14)) ; native 100
; algebraic part
(assert (eqmodP1 let137!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let135!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let133!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let131!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let124!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let122!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let120!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let13!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let117!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let113!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let110!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let106!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let104!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let102!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let100!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let98!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let87!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let80!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let78!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let76!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let74!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let67!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let65!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let63!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let7!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let60!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let56!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let53!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let48!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let46!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let44!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let42!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let40!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let28!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (not (eqmodP1 let13!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 100
(check-sat)
(exit)
