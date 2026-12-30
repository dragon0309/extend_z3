; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvudiv_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 42/42/42/42 disj 0/0/0/0 neg 1/1/1/1 other 76/0/76/0; selectors 0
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
(declare-fun fresh_pf22_div_q_bit3 () Int)
(declare-fun fresh_pf21_div_q_bit2 () Int)
(declare-fun fresh_pf20_div_q_bit1 () Int)
(declare-fun fresh_pf19_div_q_bit0 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf33_cmp_bit4 () Int)
(declare-fun fresh_pf28_is_zero () Int)
(declare-fun fresh_pf18_div_r () Int)
(declare-fun fresh_pf32_cmp_bit3 () Int)
(declare-fun fresh_pf31_cmp_bit2 () Int)
(declare-fun fresh_pf30_cmp_bit1 () Int)
(declare-fun fresh_pf29_cmp_bit0 () Int)
(declare-fun fresh_pf17_div_q () Int)
(declare-fun fresh_pf27_is_zero_inv () Int)
(declare-fun fresh_pf26_div_r_bit3 () Int)
(declare-fun fresh_pf25_div_r_bit2 () Int)
(declare-fun fresh_pf24_div_r_bit1 () Int)
(declare-fun fresh_pf23_div_r_bit0 () Int)
(declare-fun fresh_pf16_cmp_bit4 () Int)
(declare-fun fresh_pf11_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf15_cmp_bit3 () Int)
(declare-fun fresh_pf14_cmp_bit2 () Int)
(declare-fun fresh_pf13_cmp_bit1 () Int)
(declare-fun fresh_pf12_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf10_is_zero_inv () Int)
(declare-fun fresh_pf9_div_r_bit3 () Int)
(declare-fun fresh_pf8_div_r_bit2 () Int)
(declare-fun fresh_pf7_div_r_bit1 () Int)
(declare-fun fresh_pf6_div_r_bit0 () Int)
(define-fun let0 () Int 8)
(define-fun let1 () Int fresh_pf22_div_q_bit3)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 4)
(define-fun let4 () Int fresh_pf21_div_q_bit2)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 2)
(define-fun let7 () Int fresh_pf20_div_q_bit1)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int fresh_pf19_div_q_bit0)
(define-fun let10 () Int (+ let9 let8 let5 let2))
(define-fun let11 () Int fresh_pf5_div_q_bit3)
(define-fun let12 () Int (* let11 let0))
(define-fun let13 () Int fresh_pf4_div_q_bit2)
(define-fun let14 () Int (* let13 let3))
(define-fun let15 () Int fresh_pf3_div_q_bit1)
(define-fun let16 () Int (* let15 let6))
(define-fun let17 () Int fresh_pf2_div_q_bit0)
(define-fun let18 () Int (+ let17 let16 let14 let12))
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int b_def_2_uint)
(define-fun let21 () Int b_def_1_uint)
(define-fun let22 () Bool (= (mod (- let21 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int a_def_2_uint)
(define-fun let24 () Int a_def_1_uint)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let22))
(define-fun let27 () Int 0)
(define-fun let28 () Int fresh_pf33_cmp_bit4)
(define-fun let29 () Int 1)
(define-fun let30 () Int fresh_pf28_is_zero)
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let29))
(define-fun let33 () Int (* let32 let28))
(define-fun let34 () Bool (= (mod (- let33 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int 16)
(define-fun let36 () Int (- let20))
(define-fun let37 () Int fresh_pf18_div_r)
(define-fun let38 () Int (+ let37 let36 let35))
(define-fun let39 () Int (* let28 let35))
(define-fun let40 () Int fresh_pf32_cmp_bit3)
(define-fun let41 () Int (* let40 let0))
(define-fun let42 () Int fresh_pf31_cmp_bit2)
(define-fun let43 () Int (* let42 let3))
(define-fun let44 () Int fresh_pf30_cmp_bit1)
(define-fun let45 () Int (* let44 let6))
(define-fun let46 () Int fresh_pf29_cmp_bit0)
(define-fun let47 () Int (+ let46 let45 let43 let41 let39))
(define-fun let48 () Bool (= (mod (- let47 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let28 let28))
(define-fun let50 () Bool (= (mod (- let49 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let40 let40))
(define-fun let52 () Bool (= (mod (- let51 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let42 let42))
(define-fun let54 () Bool (= (mod (- let53 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let44 let44))
(define-fun let56 () Bool (= (mod (- let55 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let46 let46))
(define-fun let58 () Bool (= (mod (- let57 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184498)
(define-fun let60 () Int fresh_pf17_div_q)
(define-fun let61 () Int (+ let60 let59))
(define-fun let62 () Int (* let30 let61))
(define-fun let63 () Bool (= (mod (- let62 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int fresh_pf27_is_zero_inv)
(define-fun let65 () Int (* let64 let61))
(define-fun let66 () Bool (= (mod (- let65 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (- let37))
(define-fun let68 () Int (+ let23 let67))
(define-fun let69 () Int (* let60 let20))
(define-fun let70 () Bool (= (mod (- let69 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf26_div_r_bit3)
(define-fun let72 () Int (* let71 let0))
(define-fun let73 () Int fresh_pf25_div_r_bit2)
(define-fun let74 () Int (* let73 let3))
(define-fun let75 () Int fresh_pf24_div_r_bit1)
(define-fun let76 () Int (* let75 let6))
(define-fun let77 () Int fresh_pf23_div_r_bit0)
(define-fun let78 () Int (+ let77 let76 let74 let72))
(define-fun let79 () Bool (= (mod (- let78 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let71 let71))
(define-fun let81 () Bool (= (mod (- let80 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let73 let73))
(define-fun let83 () Bool (= (mod (- let82 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let75 let75))
(define-fun let85 () Bool (= (mod (- let84 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let77 let77))
(define-fun let87 () Bool (= (mod (- let86 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (= (mod (- let10 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let1 let1))
(define-fun let90 () Bool (= (mod (- let89 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let4 let4))
(define-fun let92 () Bool (= (mod (- let91 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let7 let7))
(define-fun let94 () Bool (= (mod (- let93 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let9 let9))
(define-fun let96 () Bool (= (mod (- let95 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Bool (and let96 let94 let92 let90 let88 let87 let85 let83 let81 let79 let70 let66 let63 let58 let56 let54 let52 let50 let48 let34))
(define-fun let98 () Int fresh_pf16_cmp_bit4)
(define-fun let99 () Int fresh_pf11_is_zero)
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let100 let29))
(define-fun let102 () Int (* let101 let98))
(define-fun let103 () Bool (= (mod (- let102 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (- let21))
(define-fun let105 () Int fresh_pf1_div_r)
(define-fun let106 () Int (+ let105 let104 let35))
(define-fun let107 () Int (* let98 let35))
(define-fun let108 () Int fresh_pf15_cmp_bit3)
(define-fun let109 () Int (* let108 let0))
(define-fun let110 () Int fresh_pf14_cmp_bit2)
(define-fun let111 () Int (* let110 let3))
(define-fun let112 () Int fresh_pf13_cmp_bit1)
(define-fun let113 () Int (* let112 let6))
(define-fun let114 () Int fresh_pf12_cmp_bit0)
(define-fun let115 () Int (+ let114 let113 let111 let109 let107))
(define-fun let116 () Bool (= (mod (- let115 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let98 let98))
(define-fun let118 () Bool (= (mod (- let117 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let108 let108))
(define-fun let120 () Bool (= (mod (- let119 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let110 let110))
(define-fun let122 () Bool (= (mod (- let121 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let112 let112))
(define-fun let124 () Bool (= (mod (- let123 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let114 let114))
(define-fun let126 () Bool (= (mod (- let125 let114) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int fresh_pf0_div_q)
(define-fun let128 () Int (+ let127 let59))
(define-fun let129 () Int (* let99 let128))
(define-fun let130 () Bool (= (mod (- let129 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int fresh_pf10_is_zero_inv)
(define-fun let132 () Int (* let131 let128))
(define-fun let133 () Bool (= (mod (- let132 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (- let105))
(define-fun let135 () Int (+ let24 let134))
(define-fun let136 () Int (* let127 let21))
(define-fun let137 () Bool (= (mod (- let136 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int fresh_pf9_div_r_bit3)
(define-fun let139 () Int (* let138 let0))
(define-fun let140 () Int fresh_pf8_div_r_bit2)
(define-fun let141 () Int (* let140 let3))
(define-fun let142 () Int fresh_pf7_div_r_bit1)
(define-fun let143 () Int (* let142 let6))
(define-fun let144 () Int fresh_pf6_div_r_bit0)
(define-fun let145 () Int (+ let144 let143 let141 let139))
(define-fun let146 () Bool (= (mod (- let145 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let138 let138))
(define-fun let148 () Bool (= (mod (- let147 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let140 let140))
(define-fun let150 () Bool (= (mod (- let149 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let142 let142))
(define-fun let152 () Bool (= (mod (- let151 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let144 let144))
(define-fun let154 () Bool (= (mod (- let153 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Bool (= (mod (- let18 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let11 let11))
(define-fun let157 () Bool (= (mod (- let156 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let13 let13))
(define-fun let159 () Bool (= (mod (- let158 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let15 let15))
(define-fun let161 () Bool (= (mod (- let160 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let17 let17))
(define-fun let163 () Bool (= (mod (- let162 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Bool (and let163 let161 let159 let157 let155 let154 let152 let150 let148 let146 let137 let133 let130 let126 let124 let122 let120 let118 let116 let103))
(define-fun let165 () Bool (and let164 let97 let26))
(define-fun let166 () Bool (=> let165 let19))
(define-fun let167 () Bool (not let166))
(define-fun let17!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let162!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let160!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let158!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let156!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let6!p () (Poly Int) (PConst 2))
(define-fun let16!p () (Poly Int) (PMul let15!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 4))
(define-fun let14!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 8))
(define-fun let12!p () (Poly Int) (PMul let11!p let0!p))
(define-fun let18!p () (Poly Int) (PAdd (PAdd (PAdd let17!p let16!p) let14!p) let12!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let144!p () (Poly Int) (PConst fresh_pf6_div_r_bit0))
(define-fun let153!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf7_div_r_bit1))
(define-fun let151!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf8_div_r_bit2))
(define-fun let149!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf9_div_r_bit3))
(define-fun let147!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let6!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let3!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let0!p))
(define-fun let145!p () (Poly Int) (PAdd (PAdd (PAdd let144!p let143!p) let141!p) let139!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let21!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let136!p () (Poly Int) (PMul let127!p let21!p))
(define-fun let24!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let134!p () (Poly Int) (PNeg let105!p))
(define-fun let135!p () (Poly Int) (PAdd let24!p let134!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf10_is_zero_inv))
(define-fun let59!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184498))
(define-fun let128!p () (Poly Int) (PAdd let127!p let59!p))
(define-fun let132!p () (Poly Int) (PMul let131!p let128!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf11_is_zero))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let29!p () (Poly Int) (PConst 1))
(define-fun let101!p () (Poly Int) (PAdd let100!p let29!p))
(define-fun let129!p () (Poly Int) (PMul let99!p let128!p))
(define-fun let27!p () (Poly Int) (PConst 0))
(define-fun let114!p () (Poly Int) (PConst fresh_pf12_cmp_bit0))
(define-fun let125!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf13_cmp_bit1))
(define-fun let123!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf14_cmp_bit2))
(define-fun let121!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let108!p () (Poly Int) (PConst fresh_pf15_cmp_bit3))
(define-fun let119!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf16_cmp_bit4))
(define-fun let117!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let6!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let3!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let0!p))
(define-fun let35!p () (Poly Int) (PConst 16))
(define-fun let107!p () (Poly Int) (PMul let98!p let35!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let114!p let113!p) let111!p) let109!p) let107!p))
(define-fun let104!p () (Poly Int) (PNeg let21!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let105!p let104!p) let35!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let98!p))
(define-fun let9!p () (Poly Int) (PConst fresh_pf19_div_q_bit0))
(define-fun let95!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf20_div_q_bit1))
(define-fun let93!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf21_div_q_bit2))
(define-fun let91!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf22_div_q_bit3))
(define-fun let89!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let10!p () (Poly Int) (PAdd (PAdd (PAdd let9!p let8!p) let5!p) let2!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf17_div_q))
(define-fun let77!p () (Poly Int) (PConst fresh_pf23_div_r_bit0))
(define-fun let86!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf24_div_r_bit1))
(define-fun let84!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf25_div_r_bit2))
(define-fun let82!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf26_div_r_bit3))
(define-fun let80!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let6!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let3!p))
(define-fun let72!p () (Poly Int) (PMul let71!p let0!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd let77!p let76!p) let74!p) let72!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf18_div_r))
(define-fun let20!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let69!p () (Poly Int) (PMul let60!p let20!p))
(define-fun let23!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let67!p () (Poly Int) (PNeg let37!p))
(define-fun let68!p () (Poly Int) (PAdd let23!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf27_is_zero_inv))
(define-fun let61!p () (Poly Int) (PAdd let60!p let59!p))
(define-fun let65!p () (Poly Int) (PMul let64!p let61!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf28_is_zero))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let29!p))
(define-fun let62!p () (Poly Int) (PMul let30!p let61!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf29_cmp_bit0))
(define-fun let57!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let44!p () (Poly Int) (PConst fresh_pf30_cmp_bit1))
(define-fun let55!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf31_cmp_bit2))
(define-fun let53!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf32_cmp_bit3))
(define-fun let51!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf33_cmp_bit4))
(define-fun let49!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let6!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let3!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let0!p))
(define-fun let39!p () (Poly Int) (PMul let28!p let35!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let46!p let45!p) let43!p) let41!p) let39!p))
(define-fun let36!p () (Poly Int) (PNeg let20!p))
(define-fun let38!p () (Poly Int) (PAdd (PAdd let37!p let36!p) let35!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let28!p))
; native part
(assert (>= fresh_pf22_div_q_bit3 0)) ; native 0
(assert (< fresh_pf22_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf21_div_q_bit2 0)) ; native 2
(assert (< fresh_pf21_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf20_div_q_bit1 0)) ; native 4
(assert (< fresh_pf20_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf19_div_q_bit0 0)) ; native 6
(assert (< fresh_pf19_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 8
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 10
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 12
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 14
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_uint 0)) ; native 16
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_uint 0)) ; native 18
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_uint 0)) ; native 20
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_uint 0)) ; native 22
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf33_cmp_bit4 0)) ; native 24
(assert (< fresh_pf33_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf28_is_zero 0)) ; native 26
(assert (< fresh_pf28_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf18_div_r 0)) ; native 28
(assert (< fresh_pf18_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf32_cmp_bit3 0)) ; native 30
(assert (< fresh_pf32_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf31_cmp_bit2 0)) ; native 32
(assert (< fresh_pf31_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf30_cmp_bit1 0)) ; native 34
(assert (< fresh_pf30_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf29_cmp_bit0 0)) ; native 36
(assert (< fresh_pf29_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf17_div_q 0)) ; native 38
(assert (< fresh_pf17_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf27_is_zero_inv 0)) ; native 40
(assert (< fresh_pf27_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf26_div_r_bit3 0)) ; native 42
(assert (< fresh_pf26_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf25_div_r_bit2 0)) ; native 44
(assert (< fresh_pf25_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf24_div_r_bit1 0)) ; native 46
(assert (< fresh_pf24_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf23_div_r_bit0 0)) ; native 48
(assert (< fresh_pf23_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf16_cmp_bit4 0)) ; native 50
(assert (< fresh_pf16_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf11_is_zero 0)) ; native 52
(assert (< fresh_pf11_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf1_div_r 0)) ; native 54
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf15_cmp_bit3 0)) ; native 56
(assert (< fresh_pf15_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf14_cmp_bit2 0)) ; native 58
(assert (< fresh_pf14_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf13_cmp_bit1 0)) ; native 60
(assert (< fresh_pf13_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf12_cmp_bit0 0)) ; native 62
(assert (< fresh_pf12_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf0_div_q 0)) ; native 64
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf10_is_zero_inv 0)) ; native 66
(assert (< fresh_pf10_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf9_div_r_bit3 0)) ; native 68
(assert (< fresh_pf9_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf8_div_r_bit2 0)) ; native 70
(assert (< fresh_pf8_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf7_div_r_bit1 0)) ; native 72
(assert (< fresh_pf7_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf6_div_r_bit0 0)) ; native 74
(assert (< fresh_pf6_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert let163) ; native 76
(assert let161) ; native 77
(assert let159) ; native 78
(assert let157) ; native 79
(assert let155) ; native 80
(assert let154) ; native 81
(assert let152) ; native 82
(assert let150) ; native 83
(assert let148) ; native 84
(assert let146) ; native 85
(assert let137) ; native 86
(assert let133) ; native 87
(assert let130) ; native 88
(assert let126) ; native 89
(assert let124) ; native 90
(assert let122) ; native 91
(assert let120) ; native 92
(assert let118) ; native 93
(assert let116) ; native 94
(assert let103) ; native 95
(assert let96) ; native 96
(assert let94) ; native 97
(assert let92) ; native 98
(assert let90) ; native 99
(assert let88) ; native 100
(assert let87) ; native 101
(assert let85) ; native 102
(assert let83) ; native 103
(assert let81) ; native 104
(assert let79) ; native 105
(assert let70) ; native 106
(assert let66) ; native 107
(assert let63) ; native 108
(assert let58) ; native 109
(assert let56) ; native 110
(assert let54) ; native 111
(assert let52) ; native 112
(assert let50) ; native 113
(assert let48) ; native 114
(assert let34) ; native 115
(assert let25) ; native 116
(assert let22) ; native 117
(assert (not let19)) ; native 118
; algebraic part
(assert (eqmodP1 let162!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let160!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let158!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let156!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let18!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let153!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let151!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let149!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let147!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let145!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let136!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let132!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let129!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let125!p let114!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let123!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let121!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let119!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let117!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let115!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let102!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let95!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let93!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let91!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let89!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let10!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let86!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let84!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let82!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let80!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let78!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let69!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let65!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let62!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let57!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let55!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let53!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let51!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let49!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let47!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let33!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let21!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (not (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 118
(check-sat)
(exit)
