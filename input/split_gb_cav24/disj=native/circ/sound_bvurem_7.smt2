; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 29/29/29/29 disj 0/0/0/0 neg 1/0/1/0 other 52/0/52/0; selectors 14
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
(declare-fun fresh_pf15_div_r_bit6 () Int)
(declare-fun b () (_ BitVec 7))
(declare-fun a () (_ BitVec 7))
(declare-fun fresh_pf14_div_r_bit5 () Int)
(declare-fun fresh_pf13_div_r_bit4 () Int)
(declare-fun fresh_pf12_div_r_bit3 () Int)
(declare-fun fresh_pf11_div_r_bit2 () Int)
(declare-fun fresh_pf10_div_r_bit1 () Int)
(declare-fun fresh_pf9_div_r_bit0 () Int)
(declare-fun fresh_pf25_cmp_bit7 () Int)
(declare-fun fresh_pf17_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf24_cmp_bit6 () Int)
(declare-fun fresh_pf23_cmp_bit5 () Int)
(declare-fun fresh_pf22_cmp_bit4 () Int)
(declare-fun fresh_pf21_cmp_bit3 () Int)
(declare-fun fresh_pf20_cmp_bit2 () Int)
(declare-fun fresh_pf19_cmp_bit1 () Int)
(declare-fun fresh_pf18_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf16_is_zero_inv () Int)
(declare-fun fresh_pf8_div_q_bit6 () Int)
(declare-fun fresh_pf7_div_q_bit5 () Int)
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
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(declare-fun sel_13 () Int)
(declare-fun sel_14 () Int)
(define-fun let0 () Int fresh_pf15_div_r_bit6)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 7) b)
(define-fun let5 () (_ BitVec 7) a)
(define-fun let6 () (_ BitVec 7) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf14_div_r_bit5)
(define-fun let12 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf13_div_r_bit4)
(define-fun let17 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf12_div_r_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf11_div_r_bit2)
(define-fun let27 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf10_div_r_bit1)
(define-fun let32 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf9_div_r_bit0)
(define-fun let37 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let35 let30 let25 let20 let15 let10))
(define-fun let42 () Int fresh_pf25_cmp_bit7)
(define-fun let43 () Int fresh_pf17_is_zero)
(define-fun let44 () Int (- let43))
(define-fun let45 () Int (+ let44 let2))
(define-fun let46 () Int (* let45 let42))
(define-fun let47 () Bool (= (mod (- let46 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int 128)
(define-fun let49 () Int 64)
(define-fun let50 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let51 () Bool (= let50 let3))
(define-fun let52 () Int (ite let51 let49 let1))
(define-fun let53 () Int 32)
(define-fun let54 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let55 () Bool (= let54 let3))
(define-fun let56 () Int (ite let55 let53 let1))
(define-fun let57 () Int 16)
(define-fun let58 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let57 let1))
(define-fun let61 () Int 8)
(define-fun let62 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let61 let1))
(define-fun let65 () Int 4)
(define-fun let66 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let67 () Bool (= let66 let3))
(define-fun let68 () Int (ite let67 let65 let1))
(define-fun let69 () Int 2)
(define-fun let70 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let69 let1))
(define-fun let73 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let2 let1))
(define-fun let76 () Int (+ let75 let72 let68 let64 let60 let56 let52))
(define-fun let77 () Int (- let76))
(define-fun let78 () Int fresh_pf1_div_r)
(define-fun let79 () Int (+ let78 let77 let48))
(define-fun let80 () Int (* let42 let48))
(define-fun let81 () Int fresh_pf24_cmp_bit6)
(define-fun let82 () Int (* let81 let49))
(define-fun let83 () Int fresh_pf23_cmp_bit5)
(define-fun let84 () Int (* let83 let53))
(define-fun let85 () Int fresh_pf22_cmp_bit4)
(define-fun let86 () Int (* let85 let57))
(define-fun let87 () Int fresh_pf21_cmp_bit3)
(define-fun let88 () Int (* let87 let61))
(define-fun let89 () Int fresh_pf20_cmp_bit2)
(define-fun let90 () Int (* let89 let65))
(define-fun let91 () Int fresh_pf19_cmp_bit1)
(define-fun let92 () Int (* let91 let69))
(define-fun let93 () Int fresh_pf18_cmp_bit0)
(define-fun let94 () Int (+ let93 let92 let90 let88 let86 let84 let82 let80))
(define-fun let95 () Bool (= (mod (- let94 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let42 let42))
(define-fun let97 () Bool (= (mod (- let96 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let81 let81))
(define-fun let99 () Bool (= (mod (- let98 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let83 let83))
(define-fun let101 () Bool (= (mod (- let100 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let85 let85))
(define-fun let103 () Bool (= (mod (- let102 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let87 let87))
(define-fun let105 () Bool (= (mod (- let104 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let89 let89))
(define-fun let107 () Bool (= (mod (- let106 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let91 let91))
(define-fun let109 () Bool (= (mod (- let108 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let93 let93))
(define-fun let111 () Bool (= (mod (- let110 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184386)
(define-fun let113 () Int fresh_pf0_div_q)
(define-fun let114 () Int (+ let113 let112))
(define-fun let115 () Int (* let43 let114))
(define-fun let116 () Bool (= (mod (- let115 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int fresh_pf16_is_zero_inv)
(define-fun let118 () Int (* let117 let114))
(define-fun let119 () Bool (= (mod (- let118 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (- let78))
(define-fun let121 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let122 () Bool (= let121 let3))
(define-fun let123 () Int (ite let122 let49 let1))
(define-fun let124 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let53 let1))
(define-fun let127 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let57 let1))
(define-fun let130 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let61 let1))
(define-fun let133 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let65 let1))
(define-fun let136 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let69 let1))
(define-fun let139 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let2 let1))
(define-fun let142 () Int (+ let141 let138 let135 let132 let129 let126 let123))
(define-fun let143 () Int (+ let142 let120))
(define-fun let144 () Int (* let113 let76))
(define-fun let145 () Bool (= (mod (- let144 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let0 let49))
(define-fun let147 () Int (* let11 let53))
(define-fun let148 () Int (* let16 let57))
(define-fun let149 () Int (* let21 let61))
(define-fun let150 () Int (* let26 let65))
(define-fun let151 () Int (* let31 let69))
(define-fun let152 () Int (+ let36 let151 let150 let149 let148 let147 let146))
(define-fun let153 () Bool (= (mod (- let152 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let0 let0))
(define-fun let155 () Bool (= (mod (- let154 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let11 let11))
(define-fun let157 () Bool (= (mod (- let156 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let16 let16))
(define-fun let159 () Bool (= (mod (- let158 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let21 let21))
(define-fun let161 () Bool (= (mod (- let160 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let26 let26))
(define-fun let163 () Bool (= (mod (- let162 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let31 let31))
(define-fun let165 () Bool (= (mod (- let164 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let36 let36))
(define-fun let167 () Bool (= (mod (- let166 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int fresh_pf8_div_q_bit6)
(define-fun let169 () Int (* let168 let49))
(define-fun let170 () Int fresh_pf7_div_q_bit5)
(define-fun let171 () Int (* let170 let53))
(define-fun let172 () Int fresh_pf6_div_q_bit4)
(define-fun let173 () Int (* let172 let57))
(define-fun let174 () Int fresh_pf5_div_q_bit3)
(define-fun let175 () Int (* let174 let61))
(define-fun let176 () Int fresh_pf4_div_q_bit2)
(define-fun let177 () Int (* let176 let65))
(define-fun let178 () Int fresh_pf3_div_q_bit1)
(define-fun let179 () Int (* let178 let69))
(define-fun let180 () Int fresh_pf2_div_q_bit0)
(define-fun let181 () Int (+ let180 let179 let177 let175 let173 let171 let169))
(define-fun let182 () Bool (= (mod (- let181 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let168 let168))
(define-fun let184 () Bool (= (mod (- let183 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let170 let170))
(define-fun let186 () Bool (= (mod (- let185 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let172 let172))
(define-fun let188 () Bool (= (mod (- let187 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let174 let174))
(define-fun let190 () Bool (= (mod (- let189 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let176 let176))
(define-fun let192 () Bool (= (mod (- let191 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let178 let178))
(define-fun let194 () Bool (= (mod (- let193 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let180 let180))
(define-fun let196 () Bool (= (mod (- let195 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Bool (and let196 let194 let192 let190 let188 let186 let184 let182 let167 let165 let163 let161 let159 let157 let155 let153 let145 let119 let116 let111 let109 let107 let105 let103 let101 let99 let97 let95 let47))
(define-fun let198 () Bool (=> let197 let41))
(define-fun let199 () Bool (not let198))
(define-fun let180!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let195!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let193!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let191!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let189!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let187!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let185!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let183!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let69!p () (Poly Int) (PConst 2))
(define-fun let179!p () (Poly Int) (PMul let178!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 4))
(define-fun let177!p () (Poly Int) (PMul let176!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 8))
(define-fun let175!p () (Poly Int) (PMul let174!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 16))
(define-fun let173!p () (Poly Int) (PMul let172!p let57!p))
(define-fun let53!p () (Poly Int) (PConst 32))
(define-fun let171!p () (Poly Int) (PMul let170!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 64))
(define-fun let169!p () (Poly Int) (PMul let168!p let49!p))
(define-fun let181!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let180!p let179!p) let177!p) let175!p) let173!p) let171!p) let169!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let36!p () (Poly Int) (PConst fresh_pf9_div_r_bit0))
(define-fun let166!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf10_div_r_bit1))
(define-fun let164!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf11_div_r_bit2))
(define-fun let162!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf12_div_r_bit3))
(define-fun let160!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf13_div_r_bit4))
(define-fun let158!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf14_div_r_bit5))
(define-fun let156!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf15_div_r_bit6))
(define-fun let154!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let151!p () (Poly Int) (PMul let31!p let69!p))
(define-fun let150!p () (Poly Int) (PMul let26!p let65!p))
(define-fun let149!p () (Poly Int) (PMul let21!p let61!p))
(define-fun let148!p () (Poly Int) (PMul let16!p let57!p))
(define-fun let147!p () (Poly Int) (PMul let11!p let53!p))
(define-fun let146!p () (Poly Int) (PMul let0!p let49!p))
(define-fun let152!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let36!p let151!p) let150!p) let149!p) let148!p) let147!p) let146!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_2) let69!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_3) let65!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_4) let61!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_5) let57!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_6) let53!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_7) let49!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let76!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let75!p let72!p) let68!p) let64!p) let60!p) let56!p) let52!p))
(define-fun let144!p () (Poly Int) (PMul let113!p let76!p))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_9) let69!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_10) let65!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_11) let61!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_12) let57!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_13) let53!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_14) let49!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let142!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let141!p let138!p) let135!p) let132!p) let129!p) let126!p) let123!p))
(define-fun let120!p () (Poly Int) (PNeg let78!p))
(define-fun let143!p () (Poly Int) (PAdd let142!p let120!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf16_is_zero_inv))
(define-fun let112!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184386))
(define-fun let114!p () (Poly Int) (PAdd let113!p let112!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let114!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf17_is_zero))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let2!p))
(define-fun let115!p () (Poly Int) (PMul let43!p let114!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf18_cmp_bit0))
(define-fun let110!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf19_cmp_bit1))
(define-fun let108!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let89!p () (Poly Int) (PConst fresh_pf20_cmp_bit2))
(define-fun let106!p () (Poly Int) (PMul let89!p let89!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf21_cmp_bit3))
(define-fun let104!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf22_cmp_bit4))
(define-fun let102!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf23_cmp_bit5))
(define-fun let100!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf24_cmp_bit6))
(define-fun let98!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf25_cmp_bit7))
(define-fun let96!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let69!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let65!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let61!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let57!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let53!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let49!p))
(define-fun let48!p () (Poly Int) (PConst 128))
(define-fun let80!p () (Poly Int) (PMul let42!p let48!p))
(define-fun let94!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let93!p let92!p) let90!p) let88!p) let86!p) let84!p) let82!p) let80!p))
(define-fun let77!p () (Poly Int) (PNeg let76!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let77!p) let48!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let42!p))
; native part
(assert (>= fresh_pf15_div_r_bit6 0)) ; native 0
(assert (< fresh_pf15_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf14_div_r_bit5 0)) ; native 2
(assert (< fresh_pf14_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf13_div_r_bit4 0)) ; native 4
(assert (< fresh_pf13_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf12_div_r_bit3 0)) ; native 6
(assert (< fresh_pf12_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf11_div_r_bit2 0)) ; native 8
(assert (< fresh_pf11_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf10_div_r_bit1 0)) ; native 10
(assert (< fresh_pf10_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf9_div_r_bit0 0)) ; native 12
(assert (< fresh_pf9_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf25_cmp_bit7 0)) ; native 14
(assert (< fresh_pf25_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf17_is_zero 0)) ; native 16
(assert (< fresh_pf17_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf1_div_r 0)) ; native 18
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf24_cmp_bit6 0)) ; native 20
(assert (< fresh_pf24_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf23_cmp_bit5 0)) ; native 22
(assert (< fresh_pf23_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf22_cmp_bit4 0)) ; native 24
(assert (< fresh_pf22_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf21_cmp_bit3 0)) ; native 26
(assert (< fresh_pf21_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf20_cmp_bit2 0)) ; native 28
(assert (< fresh_pf20_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf19_cmp_bit1 0)) ; native 30
(assert (< fresh_pf19_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf18_cmp_bit0 0)) ; native 32
(assert (< fresh_pf18_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_div_q 0)) ; native 34
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf16_is_zero_inv 0)) ; native 36
(assert (< fresh_pf16_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 38
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 40
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 42
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 44
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 46
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 48
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 50
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert let196) ; native 52
(assert let194) ; native 53
(assert let192) ; native 54
(assert let190) ; native 55
(assert let188) ; native 56
(assert let186) ; native 57
(assert let184) ; native 58
(assert let182) ; native 59
(assert let167) ; native 60
(assert let165) ; native 61
(assert let163) ; native 62
(assert let161) ; native 63
(assert let159) ; native 64
(assert let157) ; native 65
(assert let155) ; native 66
(assert let153) ; native 67
(assert let145) ; native 68
(assert let119) ; native 69
(assert let116) ; native 70
(assert let111) ; native 71
(assert let109) ; native 72
(assert let107) ; native 73
(assert let105) ; native 74
(assert let103) ; native 75
(assert let101) ; native 76
(assert let99) ; native 77
(assert let97) ; native 78
(assert let95) ; native 79
(assert let47) ; native 80
(assert (not let41)) ; native 81
; selector definitions
(assert (= sel_1 (ite let74 1 0))) ; def sel_1
(assert (= sel_2 (ite let71 1 0))) ; def sel_2
(assert (= sel_3 (ite let67 1 0))) ; def sel_3
(assert (= sel_4 (ite let63 1 0))) ; def sel_4
(assert (= sel_5 (ite let59 1 0))) ; def sel_5
(assert (= sel_6 (ite let55 1 0))) ; def sel_6
(assert (= sel_7 (ite let51 1 0))) ; def sel_7
(assert (= sel_8 (ite let140 1 0))) ; def sel_8
(assert (= sel_9 (ite let137 1 0))) ; def sel_9
(assert (= sel_10 (ite let134 1 0))) ; def sel_10
(assert (= sel_11 (ite let131 1 0))) ; def sel_11
(assert (= sel_12 (ite let128 1 0))) ; def sel_12
(assert (= sel_13 (ite let125 1 0))) ; def sel_13
(assert (= sel_14 (ite let122 1 0))) ; def sel_14
; algebraic part
(assert (eqmodP1 let195!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let193!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let191!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let189!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let187!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let185!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let183!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let181!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let166!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let164!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let162!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let160!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let158!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let156!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let154!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let152!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let144!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let118!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let115!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let110!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let108!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let106!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let104!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let102!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let100!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let98!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let96!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let94!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let46!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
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
(assert (eqP (PMul (PConst sel_13) (PSub (PConst sel_13) (PConst 1))) (PConst 0))) ; selfact sel_13
(assert (eqP (PMul (PConst sel_14) (PSub (PConst sel_14) (PConst 1))) (PConst 0))) ; selfact sel_14
(check-sat)
(exit)
