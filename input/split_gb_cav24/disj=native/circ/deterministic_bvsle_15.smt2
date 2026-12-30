; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsle_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 64/64/64/64 disj 0/0/0/0 neg 1/1/1/1 other 184/0/184/0; selectors 0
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
(declare-fun fresh_pf31_cmp_bit15 () Int)
(declare-fun fresh_pf15_cmp_bit15 () Int)
(declare-fun b_def_2_bit14 () Int)
(declare-fun b_def_1_bit14 () Int)
(declare-fun b_def_2_bit13 () Int)
(declare-fun b_def_1_bit13 () Int)
(declare-fun b_def_2_bit12 () Int)
(declare-fun b_def_1_bit12 () Int)
(declare-fun b_def_2_bit11 () Int)
(declare-fun b_def_1_bit11 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun b_def_1_bit10 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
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
(declare-fun a_def_2_bit14 () Int)
(declare-fun a_def_1_bit14 () Int)
(declare-fun a_def_2_bit13 () Int)
(declare-fun a_def_1_bit13 () Int)
(declare-fun a_def_2_bit12 () Int)
(declare-fun a_def_1_bit12 () Int)
(declare-fun a_def_2_bit11 () Int)
(declare-fun a_def_1_bit11 () Int)
(declare-fun a_def_2_bit10 () Int)
(declare-fun a_def_1_bit10 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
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
(declare-fun fresh_pf30_cmp_bit14 () Int)
(declare-fun fresh_pf29_cmp_bit13 () Int)
(declare-fun fresh_pf28_cmp_bit12 () Int)
(declare-fun fresh_pf27_cmp_bit11 () Int)
(declare-fun fresh_pf26_cmp_bit10 () Int)
(declare-fun fresh_pf25_cmp_bit9 () Int)
(declare-fun fresh_pf24_cmp_bit8 () Int)
(declare-fun fresh_pf23_cmp_bit7 () Int)
(declare-fun fresh_pf22_cmp_bit6 () Int)
(declare-fun fresh_pf21_cmp_bit5 () Int)
(declare-fun fresh_pf20_cmp_bit4 () Int)
(declare-fun fresh_pf19_cmp_bit3 () Int)
(declare-fun fresh_pf18_cmp_bit2 () Int)
(declare-fun fresh_pf17_cmp_bit1 () Int)
(declare-fun fresh_pf16_cmp_bit0 () Int)
(declare-fun fresh_pf14_cmp_bit14 () Int)
(declare-fun fresh_pf13_cmp_bit13 () Int)
(declare-fun fresh_pf12_cmp_bit12 () Int)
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
(define-fun let0 () Int fresh_pf31_cmp_bit15)
(define-fun let1 () Int fresh_pf15_cmp_bit15)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit14)
(define-fun let4 () Int b_def_1_bit14)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit13)
(define-fun let7 () Int b_def_1_bit13)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit12)
(define-fun let10 () Int b_def_1_bit12)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit11)
(define-fun let13 () Int b_def_1_bit11)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit10)
(define-fun let16 () Int b_def_1_bit10)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit9)
(define-fun let19 () Int b_def_1_bit9)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit8)
(define-fun let22 () Int b_def_1_bit8)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit7)
(define-fun let25 () Int b_def_1_bit7)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit6)
(define-fun let28 () Int b_def_1_bit6)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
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
(define-fun let48 () Bool (and let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let49 () Int a_def_2_bit14)
(define-fun let50 () Int a_def_1_bit14)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit13)
(define-fun let53 () Int a_def_1_bit13)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit12)
(define-fun let56 () Int a_def_1_bit12)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit11)
(define-fun let59 () Int a_def_1_bit11)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit10)
(define-fun let62 () Int a_def_1_bit10)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit9)
(define-fun let65 () Int a_def_1_bit9)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int a_def_2_bit8)
(define-fun let68 () Int a_def_1_bit8)
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int a_def_2_bit7)
(define-fun let71 () Int a_def_1_bit7)
(define-fun let72 () Bool (= (mod (- let71 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int a_def_2_bit6)
(define-fun let74 () Int a_def_1_bit6)
(define-fun let75 () Bool (= (mod (- let74 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int a_def_2_bit5)
(define-fun let77 () Int a_def_1_bit5)
(define-fun let78 () Bool (= (mod (- let77 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int a_def_2_bit4)
(define-fun let80 () Int a_def_1_bit4)
(define-fun let81 () Bool (= (mod (- let80 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int a_def_2_bit3)
(define-fun let83 () Int a_def_1_bit3)
(define-fun let84 () Bool (= (mod (- let83 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int a_def_2_bit2)
(define-fun let86 () Int a_def_1_bit2)
(define-fun let87 () Bool (= (mod (- let86 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int a_def_2_bit1)
(define-fun let89 () Int a_def_1_bit1)
(define-fun let90 () Bool (= (mod (- let89 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int a_def_2_bit0)
(define-fun let92 () Int a_def_1_bit0)
(define-fun let93 () Bool (= (mod (- let92 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Bool (and let93 let90 let87 let84 let81 let78 let75 let72 let69 let66 let63 let60 let57 let54 let51))
(define-fun let95 () Bool (and let94 let48))
(define-fun let96 () Int 32768)
(define-fun let97 () Int 52435875175126190479447740508185965837690552500527637822603658699938581168129)
(define-fun let98 () Int (* let49 let97))
(define-fun let99 () Int 8192)
(define-fun let100 () Int (* let52 let99))
(define-fun let101 () Int 4096)
(define-fun let102 () Int (* let55 let101))
(define-fun let103 () Int 2048)
(define-fun let104 () Int (* let58 let103))
(define-fun let105 () Int 1024)
(define-fun let106 () Int (* let61 let105))
(define-fun let107 () Int 512)
(define-fun let108 () Int (* let64 let107))
(define-fun let109 () Int 256)
(define-fun let110 () Int (* let67 let109))
(define-fun let111 () Int 128)
(define-fun let112 () Int (* let70 let111))
(define-fun let113 () Int 64)
(define-fun let114 () Int (* let73 let113))
(define-fun let115 () Int 32)
(define-fun let116 () Int (* let76 let115))
(define-fun let117 () Int 16)
(define-fun let118 () Int (* let79 let117))
(define-fun let119 () Int 8)
(define-fun let120 () Int (* let82 let119))
(define-fun let121 () Int 4)
(define-fun let122 () Int (* let85 let121))
(define-fun let123 () Int 2)
(define-fun let124 () Int (* let88 let123))
(define-fun let125 () Int (+ let91 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106 let104 let102 let100 let98))
(define-fun let126 () Int (- let125))
(define-fun let127 () Int (* let3 let97))
(define-fun let128 () Int (* let6 let99))
(define-fun let129 () Int (* let9 let101))
(define-fun let130 () Int (* let12 let103))
(define-fun let131 () Int (* let15 let105))
(define-fun let132 () Int (* let18 let107))
(define-fun let133 () Int (* let21 let109))
(define-fun let134 () Int (* let24 let111))
(define-fun let135 () Int (* let27 let113))
(define-fun let136 () Int (* let30 let115))
(define-fun let137 () Int (* let33 let117))
(define-fun let138 () Int (* let36 let119))
(define-fun let139 () Int (* let39 let121))
(define-fun let140 () Int (* let42 let123))
(define-fun let141 () Int (+ let45 let140 let139 let138 let137 let136 let135 let134 let133 let132 let131 let130 let129 let128 let127))
(define-fun let142 () Int (+ let141 let126 let96))
(define-fun let143 () Int (* let0 let96))
(define-fun let144 () Int 16384)
(define-fun let145 () Int fresh_pf30_cmp_bit14)
(define-fun let146 () Int (* let145 let144))
(define-fun let147 () Int fresh_pf29_cmp_bit13)
(define-fun let148 () Int (* let147 let99))
(define-fun let149 () Int fresh_pf28_cmp_bit12)
(define-fun let150 () Int (* let149 let101))
(define-fun let151 () Int fresh_pf27_cmp_bit11)
(define-fun let152 () Int (* let151 let103))
(define-fun let153 () Int fresh_pf26_cmp_bit10)
(define-fun let154 () Int (* let153 let105))
(define-fun let155 () Int fresh_pf25_cmp_bit9)
(define-fun let156 () Int (* let155 let107))
(define-fun let157 () Int fresh_pf24_cmp_bit8)
(define-fun let158 () Int (* let157 let109))
(define-fun let159 () Int fresh_pf23_cmp_bit7)
(define-fun let160 () Int (* let159 let111))
(define-fun let161 () Int fresh_pf22_cmp_bit6)
(define-fun let162 () Int (* let161 let113))
(define-fun let163 () Int fresh_pf21_cmp_bit5)
(define-fun let164 () Int (* let163 let115))
(define-fun let165 () Int fresh_pf20_cmp_bit4)
(define-fun let166 () Int (* let165 let117))
(define-fun let167 () Int fresh_pf19_cmp_bit3)
(define-fun let168 () Int (* let167 let119))
(define-fun let169 () Int fresh_pf18_cmp_bit2)
(define-fun let170 () Int (* let169 let121))
(define-fun let171 () Int fresh_pf17_cmp_bit1)
(define-fun let172 () Int (* let171 let123))
(define-fun let173 () Int fresh_pf16_cmp_bit0)
(define-fun let174 () Int (+ let173 let172 let170 let168 let166 let164 let162 let160 let158 let156 let154 let152 let150 let148 let146 let143))
(define-fun let175 () Bool (= (mod (- let174 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let0 let0))
(define-fun let177 () Bool (= (mod (- let176 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let145 let145))
(define-fun let179 () Bool (= (mod (- let178 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let147 let147))
(define-fun let181 () Bool (= (mod (- let180 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let149 let149))
(define-fun let183 () Bool (= (mod (- let182 let149) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let151 let151))
(define-fun let185 () Bool (= (mod (- let184 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let153 let153))
(define-fun let187 () Bool (= (mod (- let186 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let155 let155))
(define-fun let189 () Bool (= (mod (- let188 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let157 let157))
(define-fun let191 () Bool (= (mod (- let190 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let159 let159))
(define-fun let193 () Bool (= (mod (- let192 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let161 let161))
(define-fun let195 () Bool (= (mod (- let194 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let163 let163))
(define-fun let197 () Bool (= (mod (- let196 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let165 let165))
(define-fun let199 () Bool (= (mod (- let198 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let167 let167))
(define-fun let201 () Bool (= (mod (- let200 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let169 let169))
(define-fun let203 () Bool (= (mod (- let202 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let171 let171))
(define-fun let205 () Bool (= (mod (- let204 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let173 let173))
(define-fun let207 () Bool (= (mod (- let206 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Bool (and let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175))
(define-fun let209 () Int (* let50 let97))
(define-fun let210 () Int (* let53 let99))
(define-fun let211 () Int (* let56 let101))
(define-fun let212 () Int (* let59 let103))
(define-fun let213 () Int (* let62 let105))
(define-fun let214 () Int (* let65 let107))
(define-fun let215 () Int (* let68 let109))
(define-fun let216 () Int (* let71 let111))
(define-fun let217 () Int (* let74 let113))
(define-fun let218 () Int (* let77 let115))
(define-fun let219 () Int (* let80 let117))
(define-fun let220 () Int (* let83 let119))
(define-fun let221 () Int (* let86 let121))
(define-fun let222 () Int (* let89 let123))
(define-fun let223 () Int (+ let92 let222 let221 let220 let219 let218 let217 let216 let215 let214 let213 let212 let211 let210 let209))
(define-fun let224 () Int (- let223))
(define-fun let225 () Int (* let4 let97))
(define-fun let226 () Int (* let7 let99))
(define-fun let227 () Int (* let10 let101))
(define-fun let228 () Int (* let13 let103))
(define-fun let229 () Int (* let16 let105))
(define-fun let230 () Int (* let19 let107))
(define-fun let231 () Int (* let22 let109))
(define-fun let232 () Int (* let25 let111))
(define-fun let233 () Int (* let28 let113))
(define-fun let234 () Int (* let31 let115))
(define-fun let235 () Int (* let34 let117))
(define-fun let236 () Int (* let37 let119))
(define-fun let237 () Int (* let40 let121))
(define-fun let238 () Int (* let43 let123))
(define-fun let239 () Int (+ let46 let238 let237 let236 let235 let234 let233 let232 let231 let230 let229 let228 let227 let226 let225))
(define-fun let240 () Int (+ let239 let224 let96))
(define-fun let241 () Int (* let1 let96))
(define-fun let242 () Int fresh_pf14_cmp_bit14)
(define-fun let243 () Int (* let242 let144))
(define-fun let244 () Int fresh_pf13_cmp_bit13)
(define-fun let245 () Int (* let244 let99))
(define-fun let246 () Int fresh_pf12_cmp_bit12)
(define-fun let247 () Int (* let246 let101))
(define-fun let248 () Int fresh_pf11_cmp_bit11)
(define-fun let249 () Int (* let248 let103))
(define-fun let250 () Int fresh_pf10_cmp_bit10)
(define-fun let251 () Int (* let250 let105))
(define-fun let252 () Int fresh_pf9_cmp_bit9)
(define-fun let253 () Int (* let252 let107))
(define-fun let254 () Int fresh_pf8_cmp_bit8)
(define-fun let255 () Int (* let254 let109))
(define-fun let256 () Int fresh_pf7_cmp_bit7)
(define-fun let257 () Int (* let256 let111))
(define-fun let258 () Int fresh_pf6_cmp_bit6)
(define-fun let259 () Int (* let258 let113))
(define-fun let260 () Int fresh_pf5_cmp_bit5)
(define-fun let261 () Int (* let260 let115))
(define-fun let262 () Int fresh_pf4_cmp_bit4)
(define-fun let263 () Int (* let262 let117))
(define-fun let264 () Int fresh_pf3_cmp_bit3)
(define-fun let265 () Int (* let264 let119))
(define-fun let266 () Int fresh_pf2_cmp_bit2)
(define-fun let267 () Int (* let266 let121))
(define-fun let268 () Int fresh_pf1_cmp_bit1)
(define-fun let269 () Int (* let268 let123))
(define-fun let270 () Int fresh_pf0_cmp_bit0)
(define-fun let271 () Int (+ let270 let269 let267 let265 let263 let261 let259 let257 let255 let253 let251 let249 let247 let245 let243 let241))
(define-fun let272 () Bool (= (mod (- let271 let240) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let273 () Int (* let1 let1))
(define-fun let274 () Bool (= (mod (- let273 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let275 () Int (* let242 let242))
(define-fun let276 () Bool (= (mod (- let275 let242) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let277 () Int (* let244 let244))
(define-fun let278 () Bool (= (mod (- let277 let244) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let279 () Int (* let246 let246))
(define-fun let280 () Bool (= (mod (- let279 let246) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let281 () Int (* let248 let248))
(define-fun let282 () Bool (= (mod (- let281 let248) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let283 () Int (* let250 let250))
(define-fun let284 () Bool (= (mod (- let283 let250) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let285 () Int (* let252 let252))
(define-fun let286 () Bool (= (mod (- let285 let252) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let287 () Int (* let254 let254))
(define-fun let288 () Bool (= (mod (- let287 let254) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let289 () Int (* let256 let256))
(define-fun let290 () Bool (= (mod (- let289 let256) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let291 () Int (* let258 let258))
(define-fun let292 () Bool (= (mod (- let291 let258) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let293 () Int (* let260 let260))
(define-fun let294 () Bool (= (mod (- let293 let260) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let295 () Int (* let262 let262))
(define-fun let296 () Bool (= (mod (- let295 let262) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let297 () Int (* let264 let264))
(define-fun let298 () Bool (= (mod (- let297 let264) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let299 () Int (* let266 let266))
(define-fun let300 () Bool (= (mod (- let299 let266) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let301 () Int (* let268 let268))
(define-fun let302 () Bool (= (mod (- let301 let268) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let303 () Int (* let270 let270))
(define-fun let304 () Bool (= (mod (- let303 let270) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let305 () Bool (and let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272))
(define-fun let306 () Bool (and let305 let208 let95))
(define-fun let307 () Bool (=> let306 let2))
(define-fun let308 () Bool (not let307))
(define-fun let270!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let303!p () (Poly Int) (PMul let270!p let270!p))
(define-fun let268!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let301!p () (Poly Int) (PMul let268!p let268!p))
(define-fun let266!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let299!p () (Poly Int) (PMul let266!p let266!p))
(define-fun let264!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let297!p () (Poly Int) (PMul let264!p let264!p))
(define-fun let262!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let295!p () (Poly Int) (PMul let262!p let262!p))
(define-fun let260!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let293!p () (Poly Int) (PMul let260!p let260!p))
(define-fun let258!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let291!p () (Poly Int) (PMul let258!p let258!p))
(define-fun let256!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let289!p () (Poly Int) (PMul let256!p let256!p))
(define-fun let254!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let287!p () (Poly Int) (PMul let254!p let254!p))
(define-fun let252!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let285!p () (Poly Int) (PMul let252!p let252!p))
(define-fun let250!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let283!p () (Poly Int) (PMul let250!p let250!p))
(define-fun let248!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let281!p () (Poly Int) (PMul let248!p let248!p))
(define-fun let246!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let279!p () (Poly Int) (PMul let246!p let246!p))
(define-fun let244!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let277!p () (Poly Int) (PMul let244!p let244!p))
(define-fun let242!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let275!p () (Poly Int) (PMul let242!p let242!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let273!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let123!p () (Poly Int) (PConst 2))
(define-fun let269!p () (Poly Int) (PMul let268!p let123!p))
(define-fun let121!p () (Poly Int) (PConst 4))
(define-fun let267!p () (Poly Int) (PMul let266!p let121!p))
(define-fun let119!p () (Poly Int) (PConst 8))
(define-fun let265!p () (Poly Int) (PMul let264!p let119!p))
(define-fun let117!p () (Poly Int) (PConst 16))
(define-fun let263!p () (Poly Int) (PMul let262!p let117!p))
(define-fun let115!p () (Poly Int) (PConst 32))
(define-fun let261!p () (Poly Int) (PMul let260!p let115!p))
(define-fun let113!p () (Poly Int) (PConst 64))
(define-fun let259!p () (Poly Int) (PMul let258!p let113!p))
(define-fun let111!p () (Poly Int) (PConst 128))
(define-fun let257!p () (Poly Int) (PMul let256!p let111!p))
(define-fun let109!p () (Poly Int) (PConst 256))
(define-fun let255!p () (Poly Int) (PMul let254!p let109!p))
(define-fun let107!p () (Poly Int) (PConst 512))
(define-fun let253!p () (Poly Int) (PMul let252!p let107!p))
(define-fun let105!p () (Poly Int) (PConst 1024))
(define-fun let251!p () (Poly Int) (PMul let250!p let105!p))
(define-fun let103!p () (Poly Int) (PConst 2048))
(define-fun let249!p () (Poly Int) (PMul let248!p let103!p))
(define-fun let101!p () (Poly Int) (PConst 4096))
(define-fun let247!p () (Poly Int) (PMul let246!p let101!p))
(define-fun let99!p () (Poly Int) (PConst 8192))
(define-fun let245!p () (Poly Int) (PMul let244!p let99!p))
(define-fun let144!p () (Poly Int) (PConst 16384))
(define-fun let243!p () (Poly Int) (PMul let242!p let144!p))
(define-fun let96!p () (Poly Int) (PConst 32768))
(define-fun let241!p () (Poly Int) (PMul let1!p let96!p))
(define-fun let271!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let270!p let269!p) let267!p) let265!p) let263!p) let261!p) let259!p) let257!p) let255!p) let253!p) let251!p) let249!p) let247!p) let245!p) let243!p) let241!p))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let238!p () (Poly Int) (PMul let43!p let123!p))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let237!p () (Poly Int) (PMul let40!p let121!p))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let236!p () (Poly Int) (PMul let37!p let119!p))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let235!p () (Poly Int) (PMul let34!p let117!p))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let234!p () (Poly Int) (PMul let31!p let115!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let233!p () (Poly Int) (PMul let28!p let113!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let232!p () (Poly Int) (PMul let25!p let111!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let231!p () (Poly Int) (PMul let22!p let109!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let230!p () (Poly Int) (PMul let19!p let107!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let229!p () (Poly Int) (PMul let16!p let105!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let228!p () (Poly Int) (PMul let13!p let103!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let227!p () (Poly Int) (PMul let10!p let101!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let226!p () (Poly Int) (PMul let7!p let99!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let97!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581168129))
(define-fun let225!p () (Poly Int) (PMul let4!p let97!p))
(define-fun let239!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let46!p let238!p) let237!p) let236!p) let235!p) let234!p) let233!p) let232!p) let231!p) let230!p) let229!p) let228!p) let227!p) let226!p) let225!p))
(define-fun let92!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let89!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let222!p () (Poly Int) (PMul let89!p let123!p))
(define-fun let86!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let221!p () (Poly Int) (PMul let86!p let121!p))
(define-fun let83!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let220!p () (Poly Int) (PMul let83!p let119!p))
(define-fun let80!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let219!p () (Poly Int) (PMul let80!p let117!p))
(define-fun let77!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let218!p () (Poly Int) (PMul let77!p let115!p))
(define-fun let74!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let217!p () (Poly Int) (PMul let74!p let113!p))
(define-fun let71!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let216!p () (Poly Int) (PMul let71!p let111!p))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let215!p () (Poly Int) (PMul let68!p let109!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let214!p () (Poly Int) (PMul let65!p let107!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let213!p () (Poly Int) (PMul let62!p let105!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let212!p () (Poly Int) (PMul let59!p let103!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let211!p () (Poly Int) (PMul let56!p let101!p))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let210!p () (Poly Int) (PMul let53!p let99!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let209!p () (Poly Int) (PMul let50!p let97!p))
(define-fun let223!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let92!p let222!p) let221!p) let220!p) let219!p) let218!p) let217!p) let216!p) let215!p) let214!p) let213!p) let212!p) let211!p) let210!p) let209!p))
(define-fun let224!p () (Poly Int) (PNeg let223!p))
(define-fun let240!p () (Poly Int) (PAdd (PAdd let239!p let224!p) let96!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf16_cmp_bit0))
(define-fun let206!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf17_cmp_bit1))
(define-fun let204!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf18_cmp_bit2))
(define-fun let202!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf19_cmp_bit3))
(define-fun let200!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf20_cmp_bit4))
(define-fun let198!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf21_cmp_bit5))
(define-fun let196!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf22_cmp_bit6))
(define-fun let194!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf23_cmp_bit7))
(define-fun let192!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf24_cmp_bit8))
(define-fun let190!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf25_cmp_bit9))
(define-fun let188!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf26_cmp_bit10))
(define-fun let186!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let151!p () (Poly Int) (PConst fresh_pf27_cmp_bit11))
(define-fun let184!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let149!p () (Poly Int) (PConst fresh_pf28_cmp_bit12))
(define-fun let182!p () (Poly Int) (PMul let149!p let149!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf29_cmp_bit13))
(define-fun let180!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf30_cmp_bit14))
(define-fun let178!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf31_cmp_bit15))
(define-fun let176!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let123!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let121!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let119!p))
(define-fun let166!p () (Poly Int) (PMul let165!p let117!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let115!p))
(define-fun let162!p () (Poly Int) (PMul let161!p let113!p))
(define-fun let160!p () (Poly Int) (PMul let159!p let111!p))
(define-fun let158!p () (Poly Int) (PMul let157!p let109!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let107!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let105!p))
(define-fun let152!p () (Poly Int) (PMul let151!p let103!p))
(define-fun let150!p () (Poly Int) (PMul let149!p let101!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let99!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let144!p))
(define-fun let143!p () (Poly Int) (PMul let0!p let96!p))
(define-fun let174!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let173!p let172!p) let170!p) let168!p) let166!p) let164!p) let162!p) let160!p) let158!p) let156!p) let154!p) let152!p) let150!p) let148!p) let146!p) let143!p))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let42!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let140!p () (Poly Int) (PMul let42!p let123!p))
(define-fun let39!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let139!p () (Poly Int) (PMul let39!p let121!p))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let138!p () (Poly Int) (PMul let36!p let119!p))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let137!p () (Poly Int) (PMul let33!p let117!p))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let136!p () (Poly Int) (PMul let30!p let115!p))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let135!p () (Poly Int) (PMul let27!p let113!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let134!p () (Poly Int) (PMul let24!p let111!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let133!p () (Poly Int) (PMul let21!p let109!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let132!p () (Poly Int) (PMul let18!p let107!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let131!p () (Poly Int) (PMul let15!p let105!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let130!p () (Poly Int) (PMul let12!p let103!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let129!p () (Poly Int) (PMul let9!p let101!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let128!p () (Poly Int) (PMul let6!p let99!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let127!p () (Poly Int) (PMul let3!p let97!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let45!p let140!p) let139!p) let138!p) let137!p) let136!p) let135!p) let134!p) let133!p) let132!p) let131!p) let130!p) let129!p) let128!p) let127!p))
(define-fun let91!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let88!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let124!p () (Poly Int) (PMul let88!p let123!p))
(define-fun let85!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let122!p () (Poly Int) (PMul let85!p let121!p))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let120!p () (Poly Int) (PMul let82!p let119!p))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let118!p () (Poly Int) (PMul let79!p let117!p))
(define-fun let76!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let116!p () (Poly Int) (PMul let76!p let115!p))
(define-fun let73!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let114!p () (Poly Int) (PMul let73!p let113!p))
(define-fun let70!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let112!p () (Poly Int) (PMul let70!p let111!p))
(define-fun let67!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let110!p () (Poly Int) (PMul let67!p let109!p))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let108!p () (Poly Int) (PMul let64!p let107!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let106!p () (Poly Int) (PMul let61!p let105!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let104!p () (Poly Int) (PMul let58!p let103!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let102!p () (Poly Int) (PMul let55!p let101!p))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let100!p () (Poly Int) (PMul let52!p let99!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let98!p () (Poly Int) (PMul let49!p let97!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let91!p let124!p) let122!p) let120!p) let118!p) let116!p) let114!p) let112!p) let110!p) let108!p) let106!p) let104!p) let102!p) let100!p) let98!p))
(define-fun let126!p () (Poly Int) (PNeg let125!p))
(define-fun let142!p () (Poly Int) (PAdd (PAdd let141!p let126!p) let96!p))
; native part
(assert (>= fresh_pf31_cmp_bit15 0)) ; native 0
(assert (< fresh_pf31_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 2
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit14 0)) ; native 4
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit14 0)) ; native 6
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit13 0)) ; native 8
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit13 0)) ; native 10
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit12 0)) ; native 12
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit12 0)) ; native 14
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit11 0)) ; native 16
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit11 0)) ; native 18
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit10 0)) ; native 20
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit10 0)) ; native 22
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit9 0)) ; native 24
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit9 0)) ; native 26
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit8 0)) ; native 28
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit8 0)) ; native 30
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit7 0)) ; native 32
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit7 0)) ; native 34
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit6 0)) ; native 36
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit6 0)) ; native 38
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit5 0)) ; native 40
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit5 0)) ; native 42
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit4 0)) ; native 44
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit4 0)) ; native 46
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit3 0)) ; native 48
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit3 0)) ; native 50
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit2 0)) ; native 52
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit2 0)) ; native 54
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit1 0)) ; native 56
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit1 0)) ; native 58
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_2_bit0 0)) ; native 60
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit0 0)) ; native 62
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit14 0)) ; native 64
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit14 0)) ; native 66
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit13 0)) ; native 68
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit13 0)) ; native 70
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit12 0)) ; native 72
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit12 0)) ; native 74
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit11 0)) ; native 76
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit11 0)) ; native 78
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit10 0)) ; native 80
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit10 0)) ; native 82
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit9 0)) ; native 84
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit9 0)) ; native 86
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit8 0)) ; native 88
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit8 0)) ; native 90
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_2_bit7 0)) ; native 92
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit7 0)) ; native 94
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_2_bit6 0)) ; native 96
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit6 0)) ; native 98
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_2_bit5 0)) ; native 100
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit5 0)) ; native 102
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_2_bit4 0)) ; native 104
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit4 0)) ; native 106
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_2_bit3 0)) ; native 108
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit3 0)) ; native 110
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_2_bit2 0)) ; native 112
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= a_def_1_bit2 0)) ; native 114
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= a_def_2_bit1 0)) ; native 116
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= a_def_1_bit1 0)) ; native 118
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_2_bit0 0)) ; native 120
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= a_def_1_bit0 0)) ; native 122
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf30_cmp_bit14 0)) ; native 124
(assert (< fresh_pf30_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf29_cmp_bit13 0)) ; native 126
(assert (< fresh_pf29_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf28_cmp_bit12 0)) ; native 128
(assert (< fresh_pf28_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf27_cmp_bit11 0)) ; native 130
(assert (< fresh_pf27_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf26_cmp_bit10 0)) ; native 132
(assert (< fresh_pf26_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf25_cmp_bit9 0)) ; native 134
(assert (< fresh_pf25_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= fresh_pf24_cmp_bit8 0)) ; native 136
(assert (< fresh_pf24_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= fresh_pf23_cmp_bit7 0)) ; native 138
(assert (< fresh_pf23_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= fresh_pf22_cmp_bit6 0)) ; native 140
(assert (< fresh_pf22_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= fresh_pf21_cmp_bit5 0)) ; native 142
(assert (< fresh_pf21_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= fresh_pf20_cmp_bit4 0)) ; native 144
(assert (< fresh_pf20_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= fresh_pf19_cmp_bit3 0)) ; native 146
(assert (< fresh_pf19_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= fresh_pf18_cmp_bit2 0)) ; native 148
(assert (< fresh_pf18_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= fresh_pf17_cmp_bit1 0)) ; native 150
(assert (< fresh_pf17_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= fresh_pf16_cmp_bit0 0)) ; native 152
(assert (< fresh_pf16_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 154
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 156
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 158
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 160
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 162
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 164
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 166
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 168
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 170
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 172
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 173
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 174
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 175
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 176
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 177
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 178
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 179
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 180
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 181
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 182
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 183
(assert let304) ; native 184
(assert let302) ; native 185
(assert let300) ; native 186
(assert let298) ; native 187
(assert let296) ; native 188
(assert let294) ; native 189
(assert let292) ; native 190
(assert let290) ; native 191
(assert let288) ; native 192
(assert let286) ; native 193
(assert let284) ; native 194
(assert let282) ; native 195
(assert let280) ; native 196
(assert let278) ; native 197
(assert let276) ; native 198
(assert let274) ; native 199
(assert let272) ; native 200
(assert let207) ; native 201
(assert let205) ; native 202
(assert let203) ; native 203
(assert let201) ; native 204
(assert let199) ; native 205
(assert let197) ; native 206
(assert let195) ; native 207
(assert let193) ; native 208
(assert let191) ; native 209
(assert let189) ; native 210
(assert let187) ; native 211
(assert let185) ; native 212
(assert let183) ; native 213
(assert let181) ; native 214
(assert let179) ; native 215
(assert let177) ; native 216
(assert let175) ; native 217
(assert let93) ; native 218
(assert let90) ; native 219
(assert let87) ; native 220
(assert let84) ; native 221
(assert let81) ; native 222
(assert let78) ; native 223
(assert let75) ; native 224
(assert let72) ; native 225
(assert let69) ; native 226
(assert let66) ; native 227
(assert let63) ; native 228
(assert let60) ; native 229
(assert let57) ; native 230
(assert let54) ; native 231
(assert let51) ; native 232
(assert let47) ; native 233
(assert let44) ; native 234
(assert let41) ; native 235
(assert let38) ; native 236
(assert let35) ; native 237
(assert let32) ; native 238
(assert let29) ; native 239
(assert let26) ; native 240
(assert let23) ; native 241
(assert let20) ; native 242
(assert let17) ; native 243
(assert let14) ; native 244
(assert let11) ; native 245
(assert let8) ; native 246
(assert let5) ; native 247
(assert (not let2)) ; native 248
; algebraic part
(assert (eqmodP1 let303!p let270!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let301!p let268!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let299!p let266!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let297!p let264!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let295!p let262!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let293!p let260!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let291!p let258!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let289!p let256!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let287!p let254!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let285!p let252!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let283!p let250!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let281!p let248!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let279!p let246!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let277!p let244!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let275!p let242!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let273!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let271!p let240!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let206!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let204!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let202!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let200!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let198!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let196!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let194!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let192!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let190!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let188!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let186!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let184!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let182!p let149!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let180!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let178!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let176!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let174!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let92!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let89!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (eqmodP1 let86!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 220
(assert (eqmodP1 let83!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 221
(assert (eqmodP1 let80!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 222
(assert (eqmodP1 let77!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 223
(assert (eqmodP1 let74!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let71!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 232
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 233
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 234
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 235
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 236
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 237
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 238
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 239
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 240
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 241
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 242
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 243
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 244
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 245
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 246
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 247
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 248
(check-sat)
(exit)
