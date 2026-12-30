; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/0/1/0 other 58/0/58/0; selectors 16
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
(declare-fun fresh_pf17_div_r_bit7 () Int)
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf16_div_r_bit6 () Int)
(declare-fun fresh_pf15_div_r_bit5 () Int)
(declare-fun fresh_pf14_div_r_bit4 () Int)
(declare-fun fresh_pf13_div_r_bit3 () Int)
(declare-fun fresh_pf12_div_r_bit2 () Int)
(declare-fun fresh_pf11_div_r_bit1 () Int)
(declare-fun fresh_pf10_div_r_bit0 () Int)
(declare-fun fresh_pf28_cmp_bit8 () Int)
(declare-fun fresh_pf19_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf27_cmp_bit7 () Int)
(declare-fun fresh_pf26_cmp_bit6 () Int)
(declare-fun fresh_pf25_cmp_bit5 () Int)
(declare-fun fresh_pf24_cmp_bit4 () Int)
(declare-fun fresh_pf23_cmp_bit3 () Int)
(declare-fun fresh_pf22_cmp_bit2 () Int)
(declare-fun fresh_pf21_cmp_bit1 () Int)
(declare-fun fresh_pf20_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf18_is_zero_inv () Int)
(declare-fun fresh_pf9_div_q_bit7 () Int)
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
(declare-fun sel_15 () Int)
(declare-fun sel_16 () Int)
(define-fun let0 () Int fresh_pf17_div_r_bit7)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 8) b)
(define-fun let5 () (_ BitVec 8) a)
(define-fun let6 () (_ BitVec 8) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf16_div_r_bit6)
(define-fun let12 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf15_div_r_bit5)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf14_div_r_bit4)
(define-fun let22 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf13_div_r_bit3)
(define-fun let27 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf12_div_r_bit2)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf11_div_r_bit1)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf10_div_r_bit0)
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let47 () Int fresh_pf28_cmp_bit8)
(define-fun let48 () Int fresh_pf19_is_zero)
(define-fun let49 () Int (- let48))
(define-fun let50 () Int (+ let49 let2))
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () Bool (= (mod (- let51 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int 256)
(define-fun let54 () Int 128)
(define-fun let55 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let56 () Bool (= let55 let3))
(define-fun let57 () Int (ite let56 let54 let1))
(define-fun let58 () Int 64)
(define-fun let59 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let60 () Bool (= let59 let3))
(define-fun let61 () Int (ite let60 let58 let1))
(define-fun let62 () Int 32)
(define-fun let63 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let62 let1))
(define-fun let66 () Int 16)
(define-fun let67 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let66 let1))
(define-fun let70 () Int 8)
(define-fun let71 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let72 () Bool (= let71 let3))
(define-fun let73 () Int (ite let72 let70 let1))
(define-fun let74 () Int 4)
(define-fun let75 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let74 let1))
(define-fun let78 () Int 2)
(define-fun let79 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let80 () Bool (= let79 let3))
(define-fun let81 () Int (ite let80 let78 let1))
(define-fun let82 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Int (+ let84 let81 let77 let73 let69 let65 let61 let57))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int fresh_pf1_div_r)
(define-fun let88 () Int (+ let87 let86 let53))
(define-fun let89 () Int (* let47 let53))
(define-fun let90 () Int fresh_pf27_cmp_bit7)
(define-fun let91 () Int (* let90 let54))
(define-fun let92 () Int fresh_pf26_cmp_bit6)
(define-fun let93 () Int (* let92 let58))
(define-fun let94 () Int fresh_pf25_cmp_bit5)
(define-fun let95 () Int (* let94 let62))
(define-fun let96 () Int fresh_pf24_cmp_bit4)
(define-fun let97 () Int (* let96 let66))
(define-fun let98 () Int fresh_pf23_cmp_bit3)
(define-fun let99 () Int (* let98 let70))
(define-fun let100 () Int fresh_pf22_cmp_bit2)
(define-fun let101 () Int (* let100 let74))
(define-fun let102 () Int fresh_pf21_cmp_bit1)
(define-fun let103 () Int (* let102 let78))
(define-fun let104 () Int fresh_pf20_cmp_bit0)
(define-fun let105 () Int (+ let104 let103 let101 let99 let97 let95 let93 let91 let89))
(define-fun let106 () Bool (= (mod (- let105 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let47 let47))
(define-fun let108 () Bool (= (mod (- let107 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let90 let90))
(define-fun let110 () Bool (= (mod (- let109 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let92 let92))
(define-fun let112 () Bool (= (mod (- let111 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let94 let94))
(define-fun let114 () Bool (= (mod (- let113 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let96 let96))
(define-fun let116 () Bool (= (mod (- let115 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let98 let98))
(define-fun let118 () Bool (= (mod (- let117 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let100 let100))
(define-fun let120 () Bool (= (mod (- let119 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let102 let102))
(define-fun let122 () Bool (= (mod (- let121 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let104 let104))
(define-fun let124 () Bool (= (mod (- let123 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184258)
(define-fun let126 () Int fresh_pf0_div_q)
(define-fun let127 () Int (+ let126 let125))
(define-fun let128 () Int (* let48 let127))
(define-fun let129 () Bool (= (mod (- let128 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int fresh_pf18_is_zero_inv)
(define-fun let131 () Int (* let130 let127))
(define-fun let132 () Bool (= (mod (- let131 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (- let87))
(define-fun let134 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let135 () Bool (= let134 let3))
(define-fun let136 () Int (ite let135 let54 let1))
(define-fun let137 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let138 () Bool (= let137 let3))
(define-fun let139 () Int (ite let138 let58 let1))
(define-fun let140 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let141 () Bool (= let140 let3))
(define-fun let142 () Int (ite let141 let62 let1))
(define-fun let143 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let144 () Bool (= let143 let3))
(define-fun let145 () Int (ite let144 let66 let1))
(define-fun let146 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let147 () Bool (= let146 let3))
(define-fun let148 () Int (ite let147 let70 let1))
(define-fun let149 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let150 () Bool (= let149 let3))
(define-fun let151 () Int (ite let150 let74 let1))
(define-fun let152 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let153 () Bool (= let152 let3))
(define-fun let154 () Int (ite let153 let78 let1))
(define-fun let155 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let156 () Bool (= let155 let3))
(define-fun let157 () Int (ite let156 let2 let1))
(define-fun let158 () Int (+ let157 let154 let151 let148 let145 let142 let139 let136))
(define-fun let159 () Int (+ let158 let133))
(define-fun let160 () Int (* let126 let85))
(define-fun let161 () Bool (= (mod (- let160 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let0 let54))
(define-fun let163 () Int (* let11 let58))
(define-fun let164 () Int (* let16 let62))
(define-fun let165 () Int (* let21 let66))
(define-fun let166 () Int (* let26 let70))
(define-fun let167 () Int (* let31 let74))
(define-fun let168 () Int (* let36 let78))
(define-fun let169 () Int (+ let41 let168 let167 let166 let165 let164 let163 let162))
(define-fun let170 () Bool (= (mod (- let169 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let0 let0))
(define-fun let172 () Bool (= (mod (- let171 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let11 let11))
(define-fun let174 () Bool (= (mod (- let173 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let16 let16))
(define-fun let176 () Bool (= (mod (- let175 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let21 let21))
(define-fun let178 () Bool (= (mod (- let177 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let26 let26))
(define-fun let180 () Bool (= (mod (- let179 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let31 let31))
(define-fun let182 () Bool (= (mod (- let181 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let36 let36))
(define-fun let184 () Bool (= (mod (- let183 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let41 let41))
(define-fun let186 () Bool (= (mod (- let185 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int fresh_pf9_div_q_bit7)
(define-fun let188 () Int (* let187 let54))
(define-fun let189 () Int fresh_pf8_div_q_bit6)
(define-fun let190 () Int (* let189 let58))
(define-fun let191 () Int fresh_pf7_div_q_bit5)
(define-fun let192 () Int (* let191 let62))
(define-fun let193 () Int fresh_pf6_div_q_bit4)
(define-fun let194 () Int (* let193 let66))
(define-fun let195 () Int fresh_pf5_div_q_bit3)
(define-fun let196 () Int (* let195 let70))
(define-fun let197 () Int fresh_pf4_div_q_bit2)
(define-fun let198 () Int (* let197 let74))
(define-fun let199 () Int fresh_pf3_div_q_bit1)
(define-fun let200 () Int (* let199 let78))
(define-fun let201 () Int fresh_pf2_div_q_bit0)
(define-fun let202 () Int (+ let201 let200 let198 let196 let194 let192 let190 let188))
(define-fun let203 () Bool (= (mod (- let202 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let187 let187))
(define-fun let205 () Bool (= (mod (- let204 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let189 let189))
(define-fun let207 () Bool (= (mod (- let206 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let191 let191))
(define-fun let209 () Bool (= (mod (- let208 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let193 let193))
(define-fun let211 () Bool (= (mod (- let210 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let195 let195))
(define-fun let213 () Bool (= (mod (- let212 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let197 let197))
(define-fun let215 () Bool (= (mod (- let214 let197) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let199 let199))
(define-fun let217 () Bool (= (mod (- let216 let199) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let201 let201))
(define-fun let219 () Bool (= (mod (- let218 let201) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Bool (and let219 let217 let215 let213 let211 let209 let207 let205 let203 let186 let184 let182 let180 let178 let176 let174 let172 let170 let161 let132 let129 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106 let52))
(define-fun let221 () Bool (=> let220 let46))
(define-fun let222 () Bool (not let221))
(define-fun let201!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let218!p () (Poly Int) (PMul let201!p let201!p))
(define-fun let199!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let216!p () (Poly Int) (PMul let199!p let199!p))
(define-fun let197!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let214!p () (Poly Int) (PMul let197!p let197!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let212!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf6_div_q_bit4))
(define-fun let210!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf7_div_q_bit5))
(define-fun let208!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf8_div_q_bit6))
(define-fun let206!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf9_div_q_bit7))
(define-fun let204!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let78!p () (Poly Int) (PConst 2))
(define-fun let200!p () (Poly Int) (PMul let199!p let78!p))
(define-fun let74!p () (Poly Int) (PConst 4))
(define-fun let198!p () (Poly Int) (PMul let197!p let74!p))
(define-fun let70!p () (Poly Int) (PConst 8))
(define-fun let196!p () (Poly Int) (PMul let195!p let70!p))
(define-fun let66!p () (Poly Int) (PConst 16))
(define-fun let194!p () (Poly Int) (PMul let193!p let66!p))
(define-fun let62!p () (Poly Int) (PConst 32))
(define-fun let192!p () (Poly Int) (PMul let191!p let62!p))
(define-fun let58!p () (Poly Int) (PConst 64))
(define-fun let190!p () (Poly Int) (PMul let189!p let58!p))
(define-fun let54!p () (Poly Int) (PConst 128))
(define-fun let188!p () (Poly Int) (PMul let187!p let54!p))
(define-fun let202!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let201!p let200!p) let198!p) let196!p) let194!p) let192!p) let190!p) let188!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let41!p () (Poly Int) (PConst fresh_pf10_div_r_bit0))
(define-fun let185!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf11_div_r_bit1))
(define-fun let183!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf12_div_r_bit2))
(define-fun let181!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf13_div_r_bit3))
(define-fun let179!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf14_div_r_bit4))
(define-fun let177!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf15_div_r_bit5))
(define-fun let175!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf16_div_r_bit6))
(define-fun let173!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf17_div_r_bit7))
(define-fun let171!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let168!p () (Poly Int) (PMul let36!p let78!p))
(define-fun let167!p () (Poly Int) (PMul let31!p let74!p))
(define-fun let166!p () (Poly Int) (PMul let26!p let70!p))
(define-fun let165!p () (Poly Int) (PMul let21!p let66!p))
(define-fun let164!p () (Poly Int) (PMul let16!p let62!p))
(define-fun let163!p () (Poly Int) (PMul let11!p let58!p))
(define-fun let162!p () (Poly Int) (PMul let0!p let54!p))
(define-fun let169!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let41!p let168!p) let167!p) let166!p) let165!p) let164!p) let163!p) let162!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_2) let78!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_3) let74!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_4) let70!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_5) let66!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_6) let62!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_7) let58!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_8) let54!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let84!p let81!p) let77!p) let73!p) let69!p) let65!p) let61!p) let57!p))
(define-fun let160!p () (Poly Int) (PMul let126!p let85!p))
(define-fun let157!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let154!p () (Poly Int) (PAdd (PMul (PConst sel_10) let78!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let151!p () (Poly Int) (PAdd (PMul (PConst sel_11) let74!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_12) let70!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let145!p () (Poly Int) (PAdd (PMul (PConst sel_13) let66!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_14) let62!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let139!p () (Poly Int) (PAdd (PMul (PConst sel_15) let58!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_16) let54!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let158!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let157!p let154!p) let151!p) let148!p) let145!p) let142!p) let139!p) let136!p))
(define-fun let133!p () (Poly Int) (PNeg let87!p))
(define-fun let159!p () (Poly Int) (PAdd let158!p let133!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf18_is_zero_inv))
(define-fun let125!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184258))
(define-fun let127!p () (Poly Int) (PAdd let126!p let125!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let127!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf19_is_zero))
(define-fun let49!p () (Poly Int) (PNeg let48!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let2!p))
(define-fun let128!p () (Poly Int) (PMul let48!p let127!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf20_cmp_bit0))
(define-fun let123!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf21_cmp_bit1))
(define-fun let121!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf22_cmp_bit2))
(define-fun let119!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf23_cmp_bit3))
(define-fun let117!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf24_cmp_bit4))
(define-fun let115!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf25_cmp_bit5))
(define-fun let113!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf26_cmp_bit6))
(define-fun let111!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf27_cmp_bit7))
(define-fun let109!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf28_cmp_bit8))
(define-fun let107!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let78!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let74!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let70!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let66!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let62!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let58!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let54!p))
(define-fun let53!p () (Poly Int) (PConst 256))
(define-fun let89!p () (Poly Int) (PMul let47!p let53!p))
(define-fun let105!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let104!p let103!p) let101!p) let99!p) let97!p) let95!p) let93!p) let91!p) let89!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let87!p let86!p) let53!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
; native part
(assert (>= fresh_pf17_div_r_bit7 0)) ; native 0
(assert (< fresh_pf17_div_r_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf16_div_r_bit6 0)) ; native 2
(assert (< fresh_pf16_div_r_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf15_div_r_bit5 0)) ; native 4
(assert (< fresh_pf15_div_r_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf14_div_r_bit4 0)) ; native 6
(assert (< fresh_pf14_div_r_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf13_div_r_bit3 0)) ; native 8
(assert (< fresh_pf13_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf12_div_r_bit2 0)) ; native 10
(assert (< fresh_pf12_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf11_div_r_bit1 0)) ; native 12
(assert (< fresh_pf11_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf10_div_r_bit0 0)) ; native 14
(assert (< fresh_pf10_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf28_cmp_bit8 0)) ; native 16
(assert (< fresh_pf28_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf19_is_zero 0)) ; native 18
(assert (< fresh_pf19_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_div_r 0)) ; native 20
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf27_cmp_bit7 0)) ; native 22
(assert (< fresh_pf27_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf26_cmp_bit6 0)) ; native 24
(assert (< fresh_pf26_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf25_cmp_bit5 0)) ; native 26
(assert (< fresh_pf25_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf24_cmp_bit4 0)) ; native 28
(assert (< fresh_pf24_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf23_cmp_bit3 0)) ; native 30
(assert (< fresh_pf23_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf22_cmp_bit2 0)) ; native 32
(assert (< fresh_pf22_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf21_cmp_bit1 0)) ; native 34
(assert (< fresh_pf21_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf20_cmp_bit0 0)) ; native 36
(assert (< fresh_pf20_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf0_div_q 0)) ; native 38
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf18_is_zero_inv 0)) ; native 40
(assert (< fresh_pf18_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf9_div_q_bit7 0)) ; native 42
(assert (< fresh_pf9_div_q_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf8_div_q_bit6 0)) ; native 44
(assert (< fresh_pf8_div_q_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf7_div_q_bit5 0)) ; native 46
(assert (< fresh_pf7_div_q_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf6_div_q_bit4 0)) ; native 48
(assert (< fresh_pf6_div_q_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 50
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 52
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 54
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 56
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert let219) ; native 58
(assert let217) ; native 59
(assert let215) ; native 60
(assert let213) ; native 61
(assert let211) ; native 62
(assert let209) ; native 63
(assert let207) ; native 64
(assert let205) ; native 65
(assert let203) ; native 66
(assert let186) ; native 67
(assert let184) ; native 68
(assert let182) ; native 69
(assert let180) ; native 70
(assert let178) ; native 71
(assert let176) ; native 72
(assert let174) ; native 73
(assert let172) ; native 74
(assert let170) ; native 75
(assert let161) ; native 76
(assert let132) ; native 77
(assert let129) ; native 78
(assert let124) ; native 79
(assert let122) ; native 80
(assert let120) ; native 81
(assert let118) ; native 82
(assert let116) ; native 83
(assert let114) ; native 84
(assert let112) ; native 85
(assert let110) ; native 86
(assert let108) ; native 87
(assert let106) ; native 88
(assert let52) ; native 89
(assert (not let46)) ; native 90
; selector definitions
(assert (= sel_1 (ite let83 1 0))) ; def sel_1
(assert (= sel_2 (ite let80 1 0))) ; def sel_2
(assert (= sel_3 (ite let76 1 0))) ; def sel_3
(assert (= sel_4 (ite let72 1 0))) ; def sel_4
(assert (= sel_5 (ite let68 1 0))) ; def sel_5
(assert (= sel_6 (ite let64 1 0))) ; def sel_6
(assert (= sel_7 (ite let60 1 0))) ; def sel_7
(assert (= sel_8 (ite let56 1 0))) ; def sel_8
(assert (= sel_9 (ite let156 1 0))) ; def sel_9
(assert (= sel_10 (ite let153 1 0))) ; def sel_10
(assert (= sel_11 (ite let150 1 0))) ; def sel_11
(assert (= sel_12 (ite let147 1 0))) ; def sel_12
(assert (= sel_13 (ite let144 1 0))) ; def sel_13
(assert (= sel_14 (ite let141 1 0))) ; def sel_14
(assert (= sel_15 (ite let138 1 0))) ; def sel_15
(assert (= sel_16 (ite let135 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let218!p let201!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let216!p let199!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let214!p let197!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let212!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let210!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let208!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let206!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let204!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let202!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let185!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let183!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let181!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let179!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let177!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let175!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let173!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let171!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let169!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let160!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let131!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let128!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let123!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let121!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let119!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let117!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let115!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let113!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let111!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let109!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let107!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let105!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let51!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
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
(assert (eqP (PMul (PConst sel_15) (PSub (PConst sel_15) (PConst 1))) (PConst 0))) ; selfact sel_15
(assert (eqP (PMul (PConst sel_16) (PSub (PConst sel_16) (PConst 1))) (PConst 0))) ; selfact sel_16
(check-sat)
(exit)
