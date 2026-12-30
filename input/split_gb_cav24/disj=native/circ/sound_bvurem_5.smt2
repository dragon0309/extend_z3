; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 23/23/23/23 disj 0/0/0/0 neg 1/0/1/0 other 40/0/40/0; selectors 10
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
(declare-fun fresh_pf11_div_r_bit4 () Int)
(declare-fun b () (_ BitVec 5))
(declare-fun a () (_ BitVec 5))
(declare-fun fresh_pf10_div_r_bit3 () Int)
(declare-fun fresh_pf9_div_r_bit2 () Int)
(declare-fun fresh_pf8_div_r_bit1 () Int)
(declare-fun fresh_pf7_div_r_bit0 () Int)
(declare-fun fresh_pf19_cmp_bit5 () Int)
(declare-fun fresh_pf13_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf18_cmp_bit4 () Int)
(declare-fun fresh_pf17_cmp_bit3 () Int)
(declare-fun fresh_pf16_cmp_bit2 () Int)
(declare-fun fresh_pf15_cmp_bit1 () Int)
(declare-fun fresh_pf14_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf12_is_zero_inv () Int)
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(define-fun let0 () Int fresh_pf11_div_r_bit4)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 5) b)
(define-fun let5 () (_ BitVec 5) a)
(define-fun let6 () (_ BitVec 5) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf10_div_r_bit3)
(define-fun let12 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf9_div_r_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf8_div_r_bit1)
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf7_div_r_bit0)
(define-fun let27 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25 let20 let15 let10))
(define-fun let32 () Int fresh_pf19_cmp_bit5)
(define-fun let33 () Int fresh_pf13_is_zero)
(define-fun let34 () Int (- let33))
(define-fun let35 () Int (+ let34 let2))
(define-fun let36 () Int (* let35 let32))
(define-fun let37 () Bool (= (mod (- let36 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int 32)
(define-fun let39 () Int 16)
(define-fun let40 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let41 () Bool (= let40 let3))
(define-fun let42 () Int (ite let41 let39 let1))
(define-fun let43 () Int 8)
(define-fun let44 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let45 () Bool (= let44 let3))
(define-fun let46 () Int (ite let45 let43 let1))
(define-fun let47 () Int 4)
(define-fun let48 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let47 let1))
(define-fun let51 () Int 2)
(define-fun let52 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let51 let1))
(define-fun let55 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let56 () Bool (= let55 let3))
(define-fun let57 () Int (ite let56 let2 let1))
(define-fun let58 () Int (+ let57 let54 let50 let46 let42))
(define-fun let59 () Int (- let58))
(define-fun let60 () Int fresh_pf1_div_r)
(define-fun let61 () Int (+ let60 let59 let38))
(define-fun let62 () Int (* let32 let38))
(define-fun let63 () Int fresh_pf18_cmp_bit4)
(define-fun let64 () Int (* let63 let39))
(define-fun let65 () Int fresh_pf17_cmp_bit3)
(define-fun let66 () Int (* let65 let43))
(define-fun let67 () Int fresh_pf16_cmp_bit2)
(define-fun let68 () Int (* let67 let47))
(define-fun let69 () Int fresh_pf15_cmp_bit1)
(define-fun let70 () Int (* let69 let51))
(define-fun let71 () Int fresh_pf14_cmp_bit0)
(define-fun let72 () Int (+ let71 let70 let68 let66 let64 let62))
(define-fun let73 () Bool (= (mod (- let72 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let32 let32))
(define-fun let75 () Bool (= (mod (- let74 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let63 let63))
(define-fun let77 () Bool (= (mod (- let76 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let65 let65))
(define-fun let79 () Bool (= (mod (- let78 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let67 let67))
(define-fun let81 () Bool (= (mod (- let80 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let69 let69))
(define-fun let83 () Bool (= (mod (- let82 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let71 let71))
(define-fun let85 () Bool (= (mod (- let84 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184482)
(define-fun let87 () Int fresh_pf0_div_q)
(define-fun let88 () Int (+ let87 let86))
(define-fun let89 () Int (* let33 let88))
(define-fun let90 () Bool (= (mod (- let89 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int fresh_pf12_is_zero_inv)
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Bool (= (mod (- let92 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (- let60))
(define-fun let95 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let39 let1))
(define-fun let98 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let43 let1))
(define-fun let101 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let102 () Bool (= let101 let3))
(define-fun let103 () Int (ite let102 let47 let1))
(define-fun let104 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let51 let1))
(define-fun let107 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let2 let1))
(define-fun let110 () Int (+ let109 let106 let103 let100 let97))
(define-fun let111 () Int (+ let110 let94))
(define-fun let112 () Int (* let87 let58))
(define-fun let113 () Bool (= (mod (- let112 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let0 let39))
(define-fun let115 () Int (* let11 let43))
(define-fun let116 () Int (* let16 let47))
(define-fun let117 () Int (* let21 let51))
(define-fun let118 () Int (+ let26 let117 let116 let115 let114))
(define-fun let119 () Bool (= (mod (- let118 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let0 let0))
(define-fun let121 () Bool (= (mod (- let120 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let11 let11))
(define-fun let123 () Bool (= (mod (- let122 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let16 let16))
(define-fun let125 () Bool (= (mod (- let124 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let21 let21))
(define-fun let127 () Bool (= (mod (- let126 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let26 let26))
(define-fun let129 () Bool (= (mod (- let128 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int fresh_pf6_div_q_bit4)
(define-fun let131 () Int (* let130 let39))
(define-fun let132 () Int fresh_pf5_div_q_bit3)
(define-fun let133 () Int (* let132 let43))
(define-fun let134 () Int fresh_pf4_div_q_bit2)
(define-fun let135 () Int (* let134 let47))
(define-fun let136 () Int fresh_pf3_div_q_bit1)
(define-fun let137 () Int (* let136 let51))
(define-fun let138 () Int fresh_pf2_div_q_bit0)
(define-fun let139 () Int (+ let138 let137 let135 let133 let131))
(define-fun let140 () Bool (= (mod (- let139 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let130 let130))
(define-fun let142 () Bool (= (mod (- let141 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let132 let132))
(define-fun let144 () Bool (= (mod (- let143 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let134 let134))
(define-fun let146 () Bool (= (mod (- let145 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let136 let136))
(define-fun let148 () Bool (= (mod (- let147 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let138 let138))
(define-fun let150 () Bool (= (mod (- let149 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let148 let146 let144 let142 let140 let129 let127 let125 let123 let121 let119 let113 let93 let90 let85 let83 let81 let79 let77 let75 let73 let37))
(define-fun let152 () Bool (=> let151 let31))
(define-fun let153 () Bool (not let152))
(define-fun let138!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let149!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let147!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let145!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let143!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let141!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let51!p () (Poly Int) (PConst 2))
(define-fun let137!p () (Poly Int) (PMul let136!p let51!p))
(define-fun let47!p () (Poly Int) (PConst 4))
(define-fun let135!p () (Poly Int) (PMul let134!p let47!p))
(define-fun let43!p () (Poly Int) (PConst 8))
(define-fun let133!p () (Poly Int) (PMul let132!p let43!p))
(define-fun let39!p () (Poly Int) (PConst 16))
(define-fun let131!p () (Poly Int) (PMul let130!p let39!p))
(define-fun let139!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let138!p let137!p) let135!p) let133!p) let131!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let26!p () (Poly Int) (PConst fresh_pf7_div_r_bit0))
(define-fun let128!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf8_div_r_bit1))
(define-fun let126!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf9_div_r_bit2))
(define-fun let124!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf10_div_r_bit3))
(define-fun let122!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_div_r_bit4))
(define-fun let120!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let117!p () (Poly Int) (PMul let21!p let51!p))
(define-fun let116!p () (Poly Int) (PMul let16!p let47!p))
(define-fun let115!p () (Poly Int) (PMul let11!p let43!p))
(define-fun let114!p () (Poly Int) (PMul let0!p let39!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let26!p let117!p) let116!p) let115!p) let114!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_2) let51!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_3) let47!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_4) let43!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let42!p () (Poly Int) (PAdd (PMul (PConst sel_5) let39!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let58!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let57!p let54!p) let50!p) let46!p) let42!p))
(define-fun let112!p () (Poly Int) (PMul let87!p let58!p))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_7) let51!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_8) let47!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_9) let43!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_10) let39!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let109!p let106!p) let103!p) let100!p) let97!p))
(define-fun let94!p () (Poly Int) (PNeg let60!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let94!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf12_is_zero_inv))
(define-fun let86!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184482))
(define-fun let88!p () (Poly Int) (PAdd let87!p let86!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf13_is_zero))
(define-fun let34!p () (Poly Int) (PNeg let33!p))
(define-fun let35!p () (Poly Int) (PAdd let34!p let2!p))
(define-fun let89!p () (Poly Int) (PMul let33!p let88!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf14_cmp_bit0))
(define-fun let84!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf15_cmp_bit1))
(define-fun let82!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf16_cmp_bit2))
(define-fun let80!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf17_cmp_bit3))
(define-fun let78!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf18_cmp_bit4))
(define-fun let76!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf19_cmp_bit5))
(define-fun let74!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let51!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let47!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let43!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let39!p))
(define-fun let38!p () (Poly Int) (PConst 32))
(define-fun let62!p () (Poly Int) (PMul let32!p let38!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let71!p let70!p) let68!p) let66!p) let64!p) let62!p))
(define-fun let59!p () (Poly Int) (PNeg let58!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let60!p let59!p) let38!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let32!p))
; native part
(assert (>= fresh_pf11_div_r_bit4 0)) ; native 0
(assert (< fresh_pf11_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_div_r_bit3 0)) ; native 2
(assert (< fresh_pf10_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_div_r_bit2 0)) ; native 4
(assert (< fresh_pf9_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf8_div_r_bit1 0)) ; native 6
(assert (< fresh_pf8_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf7_div_r_bit0 0)) ; native 8
(assert (< fresh_pf7_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf19_cmp_bit5 0)) ; native 10
(assert (< fresh_pf19_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf13_is_zero 0)) ; native 12
(assert (< fresh_pf13_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf1_div_r 0)) ; native 14
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf18_cmp_bit4 0)) ; native 16
(assert (< fresh_pf18_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf17_cmp_bit3 0)) ; native 18
(assert (< fresh_pf17_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf16_cmp_bit2 0)) ; native 20
(assert (< fresh_pf16_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf15_cmp_bit1 0)) ; native 22
(assert (< fresh_pf15_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf14_cmp_bit0 0)) ; native 24
(assert (< fresh_pf14_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf0_div_q 0)) ; native 26
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf12_is_zero_inv 0)) ; native 28
(assert (< fresh_pf12_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 30
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 32
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 34
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 36
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 38
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let150) ; native 40
(assert let148) ; native 41
(assert let146) ; native 42
(assert let144) ; native 43
(assert let142) ; native 44
(assert let140) ; native 45
(assert let129) ; native 46
(assert let127) ; native 47
(assert let125) ; native 48
(assert let123) ; native 49
(assert let121) ; native 50
(assert let119) ; native 51
(assert let113) ; native 52
(assert let93) ; native 53
(assert let90) ; native 54
(assert let85) ; native 55
(assert let83) ; native 56
(assert let81) ; native 57
(assert let79) ; native 58
(assert let77) ; native 59
(assert let75) ; native 60
(assert let73) ; native 61
(assert let37) ; native 62
(assert (not let31)) ; native 63
; selector definitions
(assert (= sel_1 (ite let56 1 0))) ; def sel_1
(assert (= sel_2 (ite let53 1 0))) ; def sel_2
(assert (= sel_3 (ite let49 1 0))) ; def sel_3
(assert (= sel_4 (ite let45 1 0))) ; def sel_4
(assert (= sel_5 (ite let41 1 0))) ; def sel_5
(assert (= sel_6 (ite let108 1 0))) ; def sel_6
(assert (= sel_7 (ite let105 1 0))) ; def sel_7
(assert (= sel_8 (ite let102 1 0))) ; def sel_8
(assert (= sel_9 (ite let99 1 0))) ; def sel_9
(assert (= sel_10 (ite let96 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let149!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let147!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let145!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let143!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let141!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let139!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let128!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let126!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let124!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let122!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let120!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let118!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let112!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let92!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let89!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let84!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let82!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let80!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let78!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let76!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let74!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let72!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let36!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(assert (eqP (PMul (PConst sel_9) (PSub (PConst sel_9) (PConst 1))) (PConst 0))) ; selfact sel_9
(assert (eqP (PMul (PConst sel_10) (PSub (PConst sel_10) (PConst 1))) (PConst 0))) ; selfact sel_10
(check-sat)
(exit)
