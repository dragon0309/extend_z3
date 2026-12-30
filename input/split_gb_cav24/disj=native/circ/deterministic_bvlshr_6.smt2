; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvlshr_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/1/1/1 other 108/0/108/0; selectors 0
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
(declare-fun fresh_pf17_shift_bit0 () Int)
(declare-fun fresh_pf18_shift_bit1 () Int)
(declare-fun fresh_pf19_shift_bit2 () Int)
(declare-fun fresh_pf20_shift_bit3 () Int)
(declare-fun fresh_pf21_shift_bit4 () Int)
(declare-fun fresh_pf22_shift_bit5 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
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
(declare-fun a_def_2_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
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
(declare-fun fresh_pf16_is_zero () Int)
(declare-fun fresh_pf29_shift_bit12 () Int)
(declare-fun fresh_pf28_shift_bit11 () Int)
(declare-fun fresh_pf27_shift_bit10 () Int)
(declare-fun fresh_pf26_shift_bit9 () Int)
(declare-fun fresh_pf25_shift_bit8 () Int)
(declare-fun fresh_pf24_shift_bit7 () Int)
(declare-fun fresh_pf23_shift_bit6 () Int)
(declare-fun fresh_pf15_is_zero_inv () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int fresh_pf17_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 16)
(define-fun let4 () Int fresh_pf18_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 8)
(define-fun let7 () Int fresh_pf19_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 4)
(define-fun let10 () Int fresh_pf20_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 2)
(define-fun let13 () Int fresh_pf21_shift_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int fresh_pf22_shift_bit5)
(define-fun let16 () Int (+ let15 let14 let11 let8 let5 let2))
(define-fun let17 () Int fresh_pf2_shift_bit0)
(define-fun let18 () Int (* let17 let0))
(define-fun let19 () Int fresh_pf3_shift_bit1)
(define-fun let20 () Int (* let19 let3))
(define-fun let21 () Int fresh_pf4_shift_bit2)
(define-fun let22 () Int (* let21 let6))
(define-fun let23 () Int fresh_pf5_shift_bit3)
(define-fun let24 () Int (* let23 let9))
(define-fun let25 () Int fresh_pf6_shift_bit4)
(define-fun let26 () Int (* let25 let12))
(define-fun let27 () Int fresh_pf7_shift_bit5)
(define-fun let28 () Int (+ let27 let26 let24 let22 let20 let18))
(define-fun let29 () Bool (= (mod (- let28 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit5)
(define-fun let31 () Int b_def_1_bit5)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int b_def_2_bit4)
(define-fun let34 () Int b_def_1_bit4)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int b_def_2_bit3)
(define-fun let37 () Int b_def_1_bit3)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int b_def_2_bit2)
(define-fun let40 () Int b_def_1_bit2)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int b_def_2_bit1)
(define-fun let43 () Int b_def_1_bit1)
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_def_2_bit0)
(define-fun let46 () Int b_def_1_bit0)
(define-fun let47 () Bool (= (mod (- let46 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (and let47 let44 let41 let38 let35 let32))
(define-fun let49 () Int a_def_2_bit5)
(define-fun let50 () Int a_def_1_bit5)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit4)
(define-fun let53 () Int a_def_1_bit4)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit3)
(define-fun let56 () Int a_def_1_bit3)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit2)
(define-fun let59 () Int a_def_1_bit2)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit1)
(define-fun let62 () Int a_def_1_bit1)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit0)
(define-fun let65 () Int a_def_1_bit0)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Bool (and let66 let63 let60 let57 let54 let51))
(define-fun let68 () Bool (and let67 let48))
(define-fun let69 () Int (* let64 let0))
(define-fun let70 () Int (* let61 let3))
(define-fun let71 () Int (* let58 let6))
(define-fun let72 () Int (* let55 let9))
(define-fun let73 () Int (* let52 let12))
(define-fun let74 () Int (+ let49 let73 let72 let71 let70 let69))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (* let74 let12))
(define-fun let77 () Int (+ let76 let75))
(define-fun let78 () Int (* let45 let77))
(define-fun let79 () Int (+ let78 let74))
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (* let79 let9))
(define-fun let82 () Int (+ let81 let80))
(define-fun let83 () Int (* let42 let82))
(define-fun let84 () Int (+ let83 let79))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (* let84 let3))
(define-fun let87 () Int (+ let86 let85))
(define-fun let88 () Int (* let39 let87))
(define-fun let89 () Int (+ let88 let84))
(define-fun let90 () Int (- let89))
(define-fun let91 () Int 1)
(define-fun let92 () Int fresh_pf16_is_zero)
(define-fun let93 () Int (- let92))
(define-fun let94 () Int (+ let93 let91))
(define-fun let95 () Int (* let94 let90))
(define-fun let96 () Int (+ let95 let89))
(define-fun let97 () Int 4096)
(define-fun let98 () Int fresh_pf29_shift_bit12)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Int 2048)
(define-fun let101 () Int fresh_pf28_shift_bit11)
(define-fun let102 () Int (* let101 let100))
(define-fun let103 () Int 1024)
(define-fun let104 () Int fresh_pf27_shift_bit10)
(define-fun let105 () Int (* let104 let103))
(define-fun let106 () Int 512)
(define-fun let107 () Int fresh_pf26_shift_bit9)
(define-fun let108 () Int (* let107 let106))
(define-fun let109 () Int 256)
(define-fun let110 () Int fresh_pf25_shift_bit8)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Int 128)
(define-fun let113 () Int fresh_pf24_shift_bit7)
(define-fun let114 () Int (* let113 let112))
(define-fun let115 () Int 64)
(define-fun let116 () Int fresh_pf23_shift_bit6)
(define-fun let117 () Int (* let116 let115))
(define-fun let118 () Int (* let15 let0))
(define-fun let119 () Int (* let13 let3))
(define-fun let120 () Int (* let10 let6))
(define-fun let121 () Int (* let7 let9))
(define-fun let122 () Int (* let4 let12))
(define-fun let123 () Int (+ let1 let122 let121 let120 let119 let118 let117 let114 let111 let108 let105 let102 let99))
(define-fun let124 () Bool (= (mod (- let123 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let98 let98))
(define-fun let126 () Bool (= (mod (- let125 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let101 let101))
(define-fun let128 () Bool (= (mod (- let127 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let104 let104))
(define-fun let130 () Bool (= (mod (- let129 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let107 let107))
(define-fun let132 () Bool (= (mod (- let131 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let110 let110))
(define-fun let134 () Bool (= (mod (- let133 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let113 let113))
(define-fun let136 () Bool (= (mod (- let135 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let116 let116))
(define-fun let138 () Bool (= (mod (- let137 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let15 let15))
(define-fun let140 () Bool (= (mod (- let139 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let13 let13))
(define-fun let142 () Bool (= (mod (- let141 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let10 let10))
(define-fun let144 () Bool (= (mod (- let143 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let7 let7))
(define-fun let146 () Bool (= (mod (- let145 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let4 let4))
(define-fun let148 () Bool (= (mod (- let147 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let1 let1))
(define-fun let150 () Bool (= (mod (- let149 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int 0)
(define-fun let152 () Int (+ let36 let33 let30))
(define-fun let153 () Int (* let92 let152))
(define-fun let154 () Bool (= (mod (- let153 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int fresh_pf15_is_zero_inv)
(define-fun let156 () Int (* let155 let152))
(define-fun let157 () Bool (= (mod (- let156 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Bool (and let157 let154 let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124))
(define-fun let159 () Int (* let65 let0))
(define-fun let160 () Int (* let62 let3))
(define-fun let161 () Int (* let59 let6))
(define-fun let162 () Int (* let56 let9))
(define-fun let163 () Int (* let53 let12))
(define-fun let164 () Int (+ let50 let163 let162 let161 let160 let159))
(define-fun let165 () Int (- let164))
(define-fun let166 () Int (* let164 let12))
(define-fun let167 () Int (+ let166 let165))
(define-fun let168 () Int (* let46 let167))
(define-fun let169 () Int (+ let168 let164))
(define-fun let170 () Int (- let169))
(define-fun let171 () Int (* let169 let9))
(define-fun let172 () Int (+ let171 let170))
(define-fun let173 () Int (* let43 let172))
(define-fun let174 () Int (+ let173 let169))
(define-fun let175 () Int (- let174))
(define-fun let176 () Int (* let174 let3))
(define-fun let177 () Int (+ let176 let175))
(define-fun let178 () Int (* let40 let177))
(define-fun let179 () Int (+ let178 let174))
(define-fun let180 () Int (- let179))
(define-fun let181 () Int fresh_pf1_is_zero)
(define-fun let182 () Int (- let181))
(define-fun let183 () Int (+ let182 let91))
(define-fun let184 () Int (* let183 let180))
(define-fun let185 () Int (+ let184 let179))
(define-fun let186 () Int fresh_pf14_shift_bit12)
(define-fun let187 () Int (* let186 let97))
(define-fun let188 () Int fresh_pf13_shift_bit11)
(define-fun let189 () Int (* let188 let100))
(define-fun let190 () Int fresh_pf12_shift_bit10)
(define-fun let191 () Int (* let190 let103))
(define-fun let192 () Int fresh_pf11_shift_bit9)
(define-fun let193 () Int (* let192 let106))
(define-fun let194 () Int fresh_pf10_shift_bit8)
(define-fun let195 () Int (* let194 let109))
(define-fun let196 () Int fresh_pf9_shift_bit7)
(define-fun let197 () Int (* let196 let112))
(define-fun let198 () Int fresh_pf8_shift_bit6)
(define-fun let199 () Int (* let198 let115))
(define-fun let200 () Int (* let27 let0))
(define-fun let201 () Int (* let25 let3))
(define-fun let202 () Int (* let23 let6))
(define-fun let203 () Int (* let21 let9))
(define-fun let204 () Int (* let19 let12))
(define-fun let205 () Int (+ let17 let204 let203 let202 let201 let200 let199 let197 let195 let193 let191 let189 let187))
(define-fun let206 () Bool (= (mod (- let205 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let186 let186))
(define-fun let208 () Bool (= (mod (- let207 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let188 let188))
(define-fun let210 () Bool (= (mod (- let209 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let190 let190))
(define-fun let212 () Bool (= (mod (- let211 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let192 let192))
(define-fun let214 () Bool (= (mod (- let213 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let194 let194))
(define-fun let216 () Bool (= (mod (- let215 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let196 let196))
(define-fun let218 () Bool (= (mod (- let217 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let198 let198))
(define-fun let220 () Bool (= (mod (- let219 let198) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let27 let27))
(define-fun let222 () Bool (= (mod (- let221 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let25 let25))
(define-fun let224 () Bool (= (mod (- let223 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let23 let23))
(define-fun let226 () Bool (= (mod (- let225 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let21 let21))
(define-fun let228 () Bool (= (mod (- let227 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let19 let19))
(define-fun let230 () Bool (= (mod (- let229 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let17 let17))
(define-fun let232 () Bool (= (mod (- let231 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (+ let37 let34 let31))
(define-fun let234 () Int (* let181 let233))
(define-fun let235 () Bool (= (mod (- let234 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let236 () Int fresh_pf0_is_zero_inv)
(define-fun let237 () Int (* let236 let233))
(define-fun let238 () Bool (= (mod (- let237 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Bool (and let238 let235 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206))
(define-fun let240 () Bool (and let239 let158 let68))
(define-fun let241 () Bool (=> let240 let29))
(define-fun let242 () Bool (not let241))
(define-fun let236!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let233!p () (Poly Int) (PAdd (PAdd let37!p let34!p) let31!p))
(define-fun let237!p () (Poly Int) (PMul let236!p let233!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let182!p () (Poly Int) (PNeg let181!p))
(define-fun let91!p () (Poly Int) (PConst 1))
(define-fun let183!p () (Poly Int) (PAdd let182!p let91!p))
(define-fun let234!p () (Poly Int) (PMul let181!p let233!p))
(define-fun let151!p () (Poly Int) (PConst 0))
(define-fun let17!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let231!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let229!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let227!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let225!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let223!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let221!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let198!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let219!p () (Poly Int) (PMul let198!p let198!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let217!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let215!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let213!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let211!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let209!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let207!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let12!p () (Poly Int) (PConst 2))
(define-fun let204!p () (Poly Int) (PMul let19!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 4))
(define-fun let203!p () (Poly Int) (PMul let21!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 8))
(define-fun let202!p () (Poly Int) (PMul let23!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 16))
(define-fun let201!p () (Poly Int) (PMul let25!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let200!p () (Poly Int) (PMul let27!p let0!p))
(define-fun let115!p () (Poly Int) (PConst 64))
(define-fun let199!p () (Poly Int) (PMul let198!p let115!p))
(define-fun let112!p () (Poly Int) (PConst 128))
(define-fun let197!p () (Poly Int) (PMul let196!p let112!p))
(define-fun let109!p () (Poly Int) (PConst 256))
(define-fun let195!p () (Poly Int) (PMul let194!p let109!p))
(define-fun let106!p () (Poly Int) (PConst 512))
(define-fun let193!p () (Poly Int) (PMul let192!p let106!p))
(define-fun let103!p () (Poly Int) (PConst 1024))
(define-fun let191!p () (Poly Int) (PMul let190!p let103!p))
(define-fun let100!p () (Poly Int) (PConst 2048))
(define-fun let189!p () (Poly Int) (PMul let188!p let100!p))
(define-fun let97!p () (Poly Int) (PConst 4096))
(define-fun let187!p () (Poly Int) (PMul let186!p let97!p))
(define-fun let205!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let17!p let204!p) let203!p) let202!p) let201!p) let200!p) let199!p) let197!p) let195!p) let193!p) let191!p) let189!p) let187!p))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let163!p () (Poly Int) (PMul let53!p let12!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let162!p () (Poly Int) (PMul let56!p let9!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let161!p () (Poly Int) (PMul let59!p let6!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let160!p () (Poly Int) (PMul let62!p let3!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let159!p () (Poly Int) (PMul let65!p let0!p))
(define-fun let164!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let50!p let163!p) let162!p) let161!p) let160!p) let159!p))
(define-fun let166!p () (Poly Int) (PMul let164!p let12!p))
(define-fun let165!p () (Poly Int) (PNeg let164!p))
(define-fun let167!p () (Poly Int) (PAdd let166!p let165!p))
(define-fun let168!p () (Poly Int) (PMul let46!p let167!p))
(define-fun let169!p () (Poly Int) (PAdd let168!p let164!p))
(define-fun let171!p () (Poly Int) (PMul let169!p let9!p))
(define-fun let170!p () (Poly Int) (PNeg let169!p))
(define-fun let172!p () (Poly Int) (PAdd let171!p let170!p))
(define-fun let173!p () (Poly Int) (PMul let43!p let172!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let169!p))
(define-fun let176!p () (Poly Int) (PMul let174!p let3!p))
(define-fun let175!p () (Poly Int) (PNeg let174!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let175!p))
(define-fun let178!p () (Poly Int) (PMul let40!p let177!p))
(define-fun let179!p () (Poly Int) (PAdd let178!p let174!p))
(define-fun let180!p () (Poly Int) (PNeg let179!p))
(define-fun let184!p () (Poly Int) (PMul let183!p let180!p))
(define-fun let185!p () (Poly Int) (PAdd let184!p let179!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf15_is_zero_inv))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let152!p () (Poly Int) (PAdd (PAdd let36!p let33!p) let30!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let152!p))
(define-fun let92!p () (Poly Int) (PConst fresh_pf16_is_zero))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let91!p))
(define-fun let153!p () (Poly Int) (PMul let92!p let152!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf17_shift_bit0))
(define-fun let149!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf18_shift_bit1))
(define-fun let147!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf19_shift_bit2))
(define-fun let145!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf20_shift_bit3))
(define-fun let143!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf21_shift_bit4))
(define-fun let141!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf22_shift_bit5))
(define-fun let139!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf23_shift_bit6))
(define-fun let137!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf24_shift_bit7))
(define-fun let135!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf25_shift_bit8))
(define-fun let133!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf26_shift_bit9))
(define-fun let131!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf27_shift_bit10))
(define-fun let129!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let101!p () (Poly Int) (PConst fresh_pf28_shift_bit11))
(define-fun let127!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let98!p () (Poly Int) (PConst fresh_pf29_shift_bit12))
(define-fun let125!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let122!p () (Poly Int) (PMul let4!p let12!p))
(define-fun let121!p () (Poly Int) (PMul let7!p let9!p))
(define-fun let120!p () (Poly Int) (PMul let10!p let6!p))
(define-fun let119!p () (Poly Int) (PMul let13!p let3!p))
(define-fun let118!p () (Poly Int) (PMul let15!p let0!p))
(define-fun let117!p () (Poly Int) (PMul let116!p let115!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let112!p))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let106!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let103!p))
(define-fun let102!p () (Poly Int) (PMul let101!p let100!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let123!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let122!p) let121!p) let120!p) let119!p) let118!p) let117!p) let114!p) let111!p) let108!p) let105!p) let102!p) let99!p))
(define-fun let39!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let42!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let73!p () (Poly Int) (PMul let52!p let12!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let72!p () (Poly Int) (PMul let55!p let9!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let71!p () (Poly Int) (PMul let58!p let6!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let70!p () (Poly Int) (PMul let61!p let3!p))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let69!p () (Poly Int) (PMul let64!p let0!p))
(define-fun let74!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let49!p let73!p) let72!p) let71!p) let70!p) let69!p))
(define-fun let76!p () (Poly Int) (PMul let74!p let12!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let75!p))
(define-fun let78!p () (Poly Int) (PMul let45!p let77!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let74!p))
(define-fun let81!p () (Poly Int) (PMul let79!p let9!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let80!p))
(define-fun let83!p () (Poly Int) (PMul let42!p let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let79!p))
(define-fun let86!p () (Poly Int) (PMul let84!p let3!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let85!p))
(define-fun let88!p () (Poly Int) (PMul let39!p let87!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let84!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let90!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let89!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let12!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let9!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let6!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let3!p))
(define-fun let18!p () (Poly Int) (PMul let17!p let0!p))
(define-fun let28!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let27!p let26!p) let24!p) let22!p) let20!p) let18!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let16!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let15!p let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf17_shift_bit0 0)) ; native 0
(assert (< fresh_pf17_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf18_shift_bit1 0)) ; native 2
(assert (< fresh_pf18_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf19_shift_bit2 0)) ; native 4
(assert (< fresh_pf19_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf20_shift_bit3 0)) ; native 6
(assert (< fresh_pf20_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf21_shift_bit4 0)) ; native 8
(assert (< fresh_pf21_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf22_shift_bit5 0)) ; native 10
(assert (< fresh_pf22_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf2_shift_bit0 0)) ; native 12
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_shift_bit1 0)) ; native 14
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf4_shift_bit2 0)) ; native 16
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_shift_bit3 0)) ; native 18
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_shift_bit4 0)) ; native 20
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf7_shift_bit5 0)) ; native 22
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit5 0)) ; native 24
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit5 0)) ; native 26
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit4 0)) ; native 28
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit4 0)) ; native 30
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit3 0)) ; native 32
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit3 0)) ; native 34
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit2 0)) ; native 36
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit2 0)) ; native 38
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit1 0)) ; native 40
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit1 0)) ; native 42
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit0 0)) ; native 44
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit0 0)) ; native 46
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit5 0)) ; native 48
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit5 0)) ; native 50
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit4 0)) ; native 52
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit4 0)) ; native 54
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit3 0)) ; native 56
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit3 0)) ; native 58
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit2 0)) ; native 60
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit2 0)) ; native 62
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit1 0)) ; native 64
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit1 0)) ; native 66
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit0 0)) ; native 68
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit0 0)) ; native 70
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf16_is_zero 0)) ; native 72
(assert (< fresh_pf16_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf29_shift_bit12 0)) ; native 74
(assert (< fresh_pf29_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf28_shift_bit11 0)) ; native 76
(assert (< fresh_pf28_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf27_shift_bit10 0)) ; native 78
(assert (< fresh_pf27_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf26_shift_bit9 0)) ; native 80
(assert (< fresh_pf26_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf25_shift_bit8 0)) ; native 82
(assert (< fresh_pf25_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf24_shift_bit7 0)) ; native 84
(assert (< fresh_pf24_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf23_shift_bit6 0)) ; native 86
(assert (< fresh_pf23_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf15_is_zero_inv 0)) ; native 88
(assert (< fresh_pf15_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf1_is_zero 0)) ; native 90
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf14_shift_bit12 0)) ; native 92
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf13_shift_bit11 0)) ; native 94
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf12_shift_bit10 0)) ; native 96
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf11_shift_bit9 0)) ; native 98
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf10_shift_bit8 0)) ; native 100
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf9_shift_bit7 0)) ; native 102
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= fresh_pf8_shift_bit6 0)) ; native 104
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 106
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert let238) ; native 108
(assert let235) ; native 109
(assert let232) ; native 110
(assert let230) ; native 111
(assert let228) ; native 112
(assert let226) ; native 113
(assert let224) ; native 114
(assert let222) ; native 115
(assert let220) ; native 116
(assert let218) ; native 117
(assert let216) ; native 118
(assert let214) ; native 119
(assert let212) ; native 120
(assert let210) ; native 121
(assert let208) ; native 122
(assert let206) ; native 123
(assert let157) ; native 124
(assert let154) ; native 125
(assert let150) ; native 126
(assert let148) ; native 127
(assert let146) ; native 128
(assert let144) ; native 129
(assert let142) ; native 130
(assert let140) ; native 131
(assert let138) ; native 132
(assert let136) ; native 133
(assert let134) ; native 134
(assert let132) ; native 135
(assert let130) ; native 136
(assert let128) ; native 137
(assert let126) ; native 138
(assert let124) ; native 139
(assert let66) ; native 140
(assert let63) ; native 141
(assert let60) ; native 142
(assert let57) ; native 143
(assert let54) ; native 144
(assert let51) ; native 145
(assert let47) ; native 146
(assert let44) ; native 147
(assert let41) ; native 148
(assert let38) ; native 149
(assert let35) ; native 150
(assert let32) ; native 151
(assert (not let29)) ; native 152
; algebraic part
(assert (eqmodP1 let237!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let234!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let231!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let229!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let227!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let225!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let223!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let221!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let219!p let198!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let217!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let215!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let213!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let211!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let209!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let207!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let205!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let156!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let153!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let149!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let147!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let145!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let143!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let141!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let139!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let137!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let135!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let133!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let131!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let129!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let127!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let125!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let123!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (not (eqmodP1 let28!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 152
(check-sat)
(exit)
