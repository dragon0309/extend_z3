; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 26/26/26/26 disj 0/0/0/0 neg 1/0/1/0 other 46/0/46/0; selectors 12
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
(declare-fun fresh_pf7_div_q_bit5 () Int)
(declare-fun b () (_ BitVec 6))
(declare-fun a () (_ BitVec 6))
(declare-fun fresh_pf6_div_q_bit4 () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun fresh_pf22_cmp_bit6 () Int)
(declare-fun fresh_pf15_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf21_cmp_bit5 () Int)
(declare-fun fresh_pf20_cmp_bit4 () Int)
(declare-fun fresh_pf19_cmp_bit3 () Int)
(declare-fun fresh_pf18_cmp_bit2 () Int)
(declare-fun fresh_pf17_cmp_bit1 () Int)
(declare-fun fresh_pf16_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf14_is_zero_inv () Int)
(declare-fun fresh_pf13_div_r_bit5 () Int)
(declare-fun fresh_pf12_div_r_bit4 () Int)
(declare-fun fresh_pf11_div_r_bit3 () Int)
(declare-fun fresh_pf10_div_r_bit2 () Int)
(declare-fun fresh_pf9_div_r_bit1 () Int)
(declare-fun fresh_pf8_div_r_bit0 () Int)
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
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(define-fun let0 () Int fresh_pf7_div_q_bit5)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 6) b)
(define-fun let5 () (_ BitVec 6) a)
(define-fun let6 () (_ BitVec 6) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf6_div_q_bit4)
(define-fun let12 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf5_div_q_bit3)
(define-fun let17 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf4_div_q_bit2)
(define-fun let22 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf3_div_q_bit1)
(define-fun let27 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf2_div_q_bit0)
(define-fun let32 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let30 let25 let20 let15 let10))
(define-fun let37 () Int fresh_pf22_cmp_bit6)
(define-fun let38 () Int fresh_pf15_is_zero)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let2))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Bool (= (mod (- let41 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int 64)
(define-fun let44 () Int 32)
(define-fun let45 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let46 () Bool (= let45 let3))
(define-fun let47 () Int (ite let46 let44 let1))
(define-fun let48 () Int 16)
(define-fun let49 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let50 () Bool (= let49 let3))
(define-fun let51 () Int (ite let50 let48 let1))
(define-fun let52 () Int 8)
(define-fun let53 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let54 () Bool (= let53 let3))
(define-fun let55 () Int (ite let54 let52 let1))
(define-fun let56 () Int 4)
(define-fun let57 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let56 let1))
(define-fun let60 () Int 2)
(define-fun let61 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let62 () Bool (= let61 let3))
(define-fun let63 () Int (ite let62 let60 let1))
(define-fun let64 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let2 let1))
(define-fun let67 () Int (+ let66 let63 let59 let55 let51 let47))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int fresh_pf1_div_r)
(define-fun let70 () Int (+ let69 let68 let43))
(define-fun let71 () Int (* let37 let43))
(define-fun let72 () Int fresh_pf21_cmp_bit5)
(define-fun let73 () Int (* let72 let44))
(define-fun let74 () Int fresh_pf20_cmp_bit4)
(define-fun let75 () Int (* let74 let48))
(define-fun let76 () Int fresh_pf19_cmp_bit3)
(define-fun let77 () Int (* let76 let52))
(define-fun let78 () Int fresh_pf18_cmp_bit2)
(define-fun let79 () Int (* let78 let56))
(define-fun let80 () Int fresh_pf17_cmp_bit1)
(define-fun let81 () Int (* let80 let60))
(define-fun let82 () Int fresh_pf16_cmp_bit0)
(define-fun let83 () Int (+ let82 let81 let79 let77 let75 let73 let71))
(define-fun let84 () Bool (= (mod (- let83 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let37 let37))
(define-fun let86 () Bool (= (mod (- let85 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let72 let72))
(define-fun let88 () Bool (= (mod (- let87 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let74 let74))
(define-fun let90 () Bool (= (mod (- let89 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let76 let76))
(define-fun let92 () Bool (= (mod (- let91 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let78 let78))
(define-fun let94 () Bool (= (mod (- let93 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let80 let80))
(define-fun let96 () Bool (= (mod (- let95 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let82 let82))
(define-fun let98 () Bool (= (mod (- let97 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184450)
(define-fun let100 () Int fresh_pf0_div_q)
(define-fun let101 () Int (+ let100 let99))
(define-fun let102 () Int (* let38 let101))
(define-fun let103 () Bool (= (mod (- let102 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int fresh_pf14_is_zero_inv)
(define-fun let105 () Int (* let104 let101))
(define-fun let106 () Bool (= (mod (- let105 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (- let69))
(define-fun let108 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let44 let1))
(define-fun let111 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let112 () Bool (= let111 let3))
(define-fun let113 () Int (ite let112 let48 let1))
(define-fun let114 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let52 let1))
(define-fun let117 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let56 let1))
(define-fun let120 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let60 let1))
(define-fun let123 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let2 let1))
(define-fun let126 () Int (+ let125 let122 let119 let116 let113 let110))
(define-fun let127 () Int (+ let126 let107))
(define-fun let128 () Int (* let100 let67))
(define-fun let129 () Bool (= (mod (- let128 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int fresh_pf13_div_r_bit5)
(define-fun let131 () Int (* let130 let44))
(define-fun let132 () Int fresh_pf12_div_r_bit4)
(define-fun let133 () Int (* let132 let48))
(define-fun let134 () Int fresh_pf11_div_r_bit3)
(define-fun let135 () Int (* let134 let52))
(define-fun let136 () Int fresh_pf10_div_r_bit2)
(define-fun let137 () Int (* let136 let56))
(define-fun let138 () Int fresh_pf9_div_r_bit1)
(define-fun let139 () Int (* let138 let60))
(define-fun let140 () Int fresh_pf8_div_r_bit0)
(define-fun let141 () Int (+ let140 let139 let137 let135 let133 let131))
(define-fun let142 () Bool (= (mod (- let141 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let130 let130))
(define-fun let144 () Bool (= (mod (- let143 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let132 let132))
(define-fun let146 () Bool (= (mod (- let145 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let134 let134))
(define-fun let148 () Bool (= (mod (- let147 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let136 let136))
(define-fun let150 () Bool (= (mod (- let149 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let138 let138))
(define-fun let152 () Bool (= (mod (- let151 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let140 let140))
(define-fun let154 () Bool (= (mod (- let153 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let0 let44))
(define-fun let156 () Int (* let11 let48))
(define-fun let157 () Int (* let16 let52))
(define-fun let158 () Int (* let21 let56))
(define-fun let159 () Int (* let26 let60))
(define-fun let160 () Int (+ let31 let159 let158 let157 let156 let155))
(define-fun let161 () Bool (= (mod (- let160 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let0 let0))
(define-fun let163 () Bool (= (mod (- let162 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let11 let11))
(define-fun let165 () Bool (= (mod (- let164 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let16 let16))
(define-fun let167 () Bool (= (mod (- let166 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let21 let21))
(define-fun let169 () Bool (= (mod (- let168 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let26 let26))
(define-fun let171 () Bool (= (mod (- let170 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let31 let31))
(define-fun let173 () Bool (= (mod (- let172 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Bool (and let173 let171 let169 let167 let165 let163 let161 let154 let152 let150 let148 let146 let144 let142 let129 let106 let103 let98 let96 let94 let92 let90 let88 let86 let84 let42))
(define-fun let175 () Bool (=> let174 let36))
(define-fun let176 () Bool (not let175))
(define-fun let31!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let172!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let170!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let168!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let166!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let164!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let162!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let60!p () (Poly Int) (PConst 2))
(define-fun let159!p () (Poly Int) (PMul let26!p let60!p))
(define-fun let56!p () (Poly Int) (PConst 4))
(define-fun let158!p () (Poly Int) (PMul let21!p let56!p))
(define-fun let52!p () (Poly Int) (PConst 8))
(define-fun let157!p () (Poly Int) (PMul let16!p let52!p))
(define-fun let48!p () (Poly Int) (PConst 16))
(define-fun let156!p () (Poly Int) (PMul let11!p let48!p))
(define-fun let44!p () (Poly Int) (PConst 32))
(define-fun let155!p () (Poly Int) (PMul let0!p let44!p))
(define-fun let160!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let31!p let159!p) let158!p) let157!p) let156!p) let155!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let140!p () (Poly Int) (PConst fresh_pf8_div_r_bit0))
(define-fun let153!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf9_div_r_bit1))
(define-fun let151!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf10_div_r_bit2))
(define-fun let149!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf11_div_r_bit3))
(define-fun let147!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf12_div_r_bit4))
(define-fun let145!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf13_div_r_bit5))
(define-fun let143!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let60!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let56!p))
(define-fun let135!p () (Poly Int) (PMul let134!p let52!p))
(define-fun let133!p () (Poly Int) (PMul let132!p let48!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let44!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let140!p let139!p) let137!p) let135!p) let133!p) let131!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_2) let60!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_3) let56!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_4) let52!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_5) let48!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_6) let44!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let66!p let63!p) let59!p) let55!p) let51!p) let47!p))
(define-fun let128!p () (Poly Int) (PMul let100!p let67!p))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_8) let60!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_9) let56!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_10) let52!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_11) let48!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_12) let44!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let125!p let122!p) let119!p) let116!p) let113!p) let110!p))
(define-fun let107!p () (Poly Int) (PNeg let69!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let107!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf14_is_zero_inv))
(define-fun let99!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184450))
(define-fun let101!p () (Poly Int) (PAdd let100!p let99!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let101!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf15_is_zero))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let2!p))
(define-fun let102!p () (Poly Int) (PMul let38!p let101!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf16_cmp_bit0))
(define-fun let97!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let80!p () (Poly Int) (PConst fresh_pf17_cmp_bit1))
(define-fun let95!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf18_cmp_bit2))
(define-fun let93!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf19_cmp_bit3))
(define-fun let91!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf20_cmp_bit4))
(define-fun let89!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf21_cmp_bit5))
(define-fun let87!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf22_cmp_bit6))
(define-fun let85!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let60!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let56!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let52!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let48!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let44!p))
(define-fun let43!p () (Poly Int) (PConst 64))
(define-fun let71!p () (Poly Int) (PMul let37!p let43!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let82!p let81!p) let79!p) let77!p) let75!p) let73!p) let71!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let70!p () (Poly Int) (PAdd (PAdd let69!p let68!p) let43!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
; native part
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 0
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 2
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 4
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 6
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 8
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 10
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf22_cmp_bit6 0)) ; native 12
(assert (< fresh_pf22_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_is_zero 0)) ; native 14
(assert (< fresh_pf15_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_div_r 0)) ; native 16
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf21_cmp_bit5 0)) ; native 18
(assert (< fresh_pf21_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf20_cmp_bit4 0)) ; native 20
(assert (< fresh_pf20_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf19_cmp_bit3 0)) ; native 22
(assert (< fresh_pf19_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf18_cmp_bit2 0)) ; native 24
(assert (< fresh_pf18_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf17_cmp_bit1 0)) ; native 26
(assert (< fresh_pf17_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf16_cmp_bit0 0)) ; native 28
(assert (< fresh_pf16_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_div_q 0)) ; native 30
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf14_is_zero_inv 0)) ; native 32
(assert (< fresh_pf14_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf13_div_r_bit5 0)) ; native 34
(assert (< fresh_pf13_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf12_div_r_bit4 0)) ; native 36
(assert (< fresh_pf12_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf11_div_r_bit3 0)) ; native 38
(assert (< fresh_pf11_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf10_div_r_bit2 0)) ; native 40
(assert (< fresh_pf10_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf9_div_r_bit1 0)) ; native 42
(assert (< fresh_pf9_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf8_div_r_bit0 0)) ; native 44
(assert (< fresh_pf8_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert let173) ; native 46
(assert let171) ; native 47
(assert let169) ; native 48
(assert let167) ; native 49
(assert let165) ; native 50
(assert let163) ; native 51
(assert let161) ; native 52
(assert let154) ; native 53
(assert let152) ; native 54
(assert let150) ; native 55
(assert let148) ; native 56
(assert let146) ; native 57
(assert let144) ; native 58
(assert let142) ; native 59
(assert let129) ; native 60
(assert let106) ; native 61
(assert let103) ; native 62
(assert let98) ; native 63
(assert let96) ; native 64
(assert let94) ; native 65
(assert let92) ; native 66
(assert let90) ; native 67
(assert let88) ; native 68
(assert let86) ; native 69
(assert let84) ; native 70
(assert let42) ; native 71
(assert (not let36)) ; native 72
; selector definitions
(assert (= sel_1 (ite let65 1 0))) ; def sel_1
(assert (= sel_2 (ite let62 1 0))) ; def sel_2
(assert (= sel_3 (ite let58 1 0))) ; def sel_3
(assert (= sel_4 (ite let54 1 0))) ; def sel_4
(assert (= sel_5 (ite let50 1 0))) ; def sel_5
(assert (= sel_6 (ite let46 1 0))) ; def sel_6
(assert (= sel_7 (ite let124 1 0))) ; def sel_7
(assert (= sel_8 (ite let121 1 0))) ; def sel_8
(assert (= sel_9 (ite let118 1 0))) ; def sel_9
(assert (= sel_10 (ite let115 1 0))) ; def sel_10
(assert (= sel_11 (ite let112 1 0))) ; def sel_11
(assert (= sel_12 (ite let109 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let172!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let170!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let168!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let166!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let164!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let162!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let160!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let153!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let151!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let149!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let147!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let145!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let143!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let141!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let128!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let105!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let102!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let97!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let95!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let93!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let91!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let89!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let87!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let85!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let83!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let41!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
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
(assert (eqP (PMul (PConst sel_11) (PSub (PConst sel_11) (PConst 1))) (PConst 0))) ; selfact sel_11
(assert (eqP (PMul (PConst sel_12) (PSub (PConst sel_12) (PConst 1))) (PConst 0))) ; selfact sel_12
(check-sat)
(exit)
