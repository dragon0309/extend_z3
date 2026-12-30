; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvslt_17.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 72/72/72/72 disj 0/0/0/0 neg 1/1/1/1 other 208/0/208/0; selectors 0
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
(declare-fun fresh_pf35_cmp_bit17 () Int)
(declare-fun fresh_pf17_cmp_bit17 () Int)
(declare-fun b_def_2_bit16 () Int)
(declare-fun b_def_1_bit16 () Int)
(declare-fun b_def_2_bit15 () Int)
(declare-fun b_def_1_bit15 () Int)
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
(declare-fun a_def_2_bit16 () Int)
(declare-fun a_def_1_bit16 () Int)
(declare-fun a_def_2_bit15 () Int)
(declare-fun a_def_1_bit15 () Int)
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
(declare-fun fresh_pf34_cmp_bit16 () Int)
(declare-fun fresh_pf33_cmp_bit15 () Int)
(declare-fun fresh_pf32_cmp_bit14 () Int)
(declare-fun fresh_pf31_cmp_bit13 () Int)
(declare-fun fresh_pf30_cmp_bit12 () Int)
(declare-fun fresh_pf29_cmp_bit11 () Int)
(declare-fun fresh_pf28_cmp_bit10 () Int)
(declare-fun fresh_pf27_cmp_bit9 () Int)
(declare-fun fresh_pf26_cmp_bit8 () Int)
(declare-fun fresh_pf25_cmp_bit7 () Int)
(declare-fun fresh_pf24_cmp_bit6 () Int)
(declare-fun fresh_pf23_cmp_bit5 () Int)
(declare-fun fresh_pf22_cmp_bit4 () Int)
(declare-fun fresh_pf21_cmp_bit3 () Int)
(declare-fun fresh_pf20_cmp_bit2 () Int)
(declare-fun fresh_pf19_cmp_bit1 () Int)
(declare-fun fresh_pf18_cmp_bit0 () Int)
(declare-fun fresh_pf16_cmp_bit16 () Int)
(declare-fun fresh_pf15_cmp_bit15 () Int)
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
(define-fun let0 () Int fresh_pf35_cmp_bit17)
(define-fun let1 () Int fresh_pf17_cmp_bit17)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit16)
(define-fun let4 () Int b_def_1_bit16)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit15)
(define-fun let7 () Int b_def_1_bit15)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit14)
(define-fun let10 () Int b_def_1_bit14)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit13)
(define-fun let13 () Int b_def_1_bit13)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit12)
(define-fun let16 () Int b_def_1_bit12)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit11)
(define-fun let19 () Int b_def_1_bit11)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit10)
(define-fun let22 () Int b_def_1_bit10)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit9)
(define-fun let25 () Int b_def_1_bit9)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit8)
(define-fun let28 () Int b_def_1_bit8)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit7)
(define-fun let31 () Int b_def_1_bit7)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int b_def_2_bit6)
(define-fun let34 () Int b_def_1_bit6)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int b_def_2_bit5)
(define-fun let37 () Int b_def_1_bit5)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int b_def_2_bit4)
(define-fun let40 () Int b_def_1_bit4)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int b_def_2_bit3)
(define-fun let43 () Int b_def_1_bit3)
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_def_2_bit2)
(define-fun let46 () Int b_def_1_bit2)
(define-fun let47 () Bool (= (mod (- let46 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int b_def_2_bit1)
(define-fun let49 () Int b_def_1_bit1)
(define-fun let50 () Bool (= (mod (- let49 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int b_def_2_bit0)
(define-fun let52 () Int b_def_1_bit0)
(define-fun let53 () Bool (= (mod (- let52 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (and let53 let50 let47 let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let55 () Int a_def_2_bit16)
(define-fun let56 () Int a_def_1_bit16)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit15)
(define-fun let59 () Int a_def_1_bit15)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit14)
(define-fun let62 () Int a_def_1_bit14)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit13)
(define-fun let65 () Int a_def_1_bit13)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int a_def_2_bit12)
(define-fun let68 () Int a_def_1_bit12)
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int a_def_2_bit11)
(define-fun let71 () Int a_def_1_bit11)
(define-fun let72 () Bool (= (mod (- let71 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int a_def_2_bit10)
(define-fun let74 () Int a_def_1_bit10)
(define-fun let75 () Bool (= (mod (- let74 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int a_def_2_bit9)
(define-fun let77 () Int a_def_1_bit9)
(define-fun let78 () Bool (= (mod (- let77 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int a_def_2_bit8)
(define-fun let80 () Int a_def_1_bit8)
(define-fun let81 () Bool (= (mod (- let80 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int a_def_2_bit7)
(define-fun let83 () Int a_def_1_bit7)
(define-fun let84 () Bool (= (mod (- let83 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int a_def_2_bit6)
(define-fun let86 () Int a_def_1_bit6)
(define-fun let87 () Bool (= (mod (- let86 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int a_def_2_bit5)
(define-fun let89 () Int a_def_1_bit5)
(define-fun let90 () Bool (= (mod (- let89 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int a_def_2_bit4)
(define-fun let92 () Int a_def_1_bit4)
(define-fun let93 () Bool (= (mod (- let92 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int a_def_2_bit3)
(define-fun let95 () Int a_def_1_bit3)
(define-fun let96 () Bool (= (mod (- let95 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int a_def_2_bit2)
(define-fun let98 () Int a_def_1_bit2)
(define-fun let99 () Bool (= (mod (- let98 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int a_def_2_bit1)
(define-fun let101 () Int a_def_1_bit1)
(define-fun let102 () Bool (= (mod (- let101 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int a_def_2_bit0)
(define-fun let104 () Int a_def_1_bit0)
(define-fun let105 () Bool (= (mod (- let104 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (and let105 let102 let99 let96 let93 let90 let87 let84 let81 let78 let75 let72 let69 let66 let63 let60 let57))
(define-fun let107 () Bool (and let106 let54))
(define-fun let108 () Int 131071)
(define-fun let109 () Int 52435875175126190479447740508185965837690552500527637822603658699938581118977)
(define-fun let110 () Int (* let55 let109))
(define-fun let111 () Int 32768)
(define-fun let112 () Int (* let58 let111))
(define-fun let113 () Int 16384)
(define-fun let114 () Int (* let61 let113))
(define-fun let115 () Int 8192)
(define-fun let116 () Int (* let64 let115))
(define-fun let117 () Int 4096)
(define-fun let118 () Int (* let67 let117))
(define-fun let119 () Int 2048)
(define-fun let120 () Int (* let70 let119))
(define-fun let121 () Int 1024)
(define-fun let122 () Int (* let73 let121))
(define-fun let123 () Int 512)
(define-fun let124 () Int (* let76 let123))
(define-fun let125 () Int 256)
(define-fun let126 () Int (* let79 let125))
(define-fun let127 () Int 128)
(define-fun let128 () Int (* let82 let127))
(define-fun let129 () Int 64)
(define-fun let130 () Int (* let85 let129))
(define-fun let131 () Int 32)
(define-fun let132 () Int (* let88 let131))
(define-fun let133 () Int 16)
(define-fun let134 () Int (* let91 let133))
(define-fun let135 () Int 8)
(define-fun let136 () Int (* let94 let135))
(define-fun let137 () Int 4)
(define-fun let138 () Int (* let97 let137))
(define-fun let139 () Int 2)
(define-fun let140 () Int (* let100 let139))
(define-fun let141 () Int (+ let103 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110))
(define-fun let142 () Int (- let141))
(define-fun let143 () Int (* let3 let109))
(define-fun let144 () Int (* let6 let111))
(define-fun let145 () Int (* let9 let113))
(define-fun let146 () Int (* let12 let115))
(define-fun let147 () Int (* let15 let117))
(define-fun let148 () Int (* let18 let119))
(define-fun let149 () Int (* let21 let121))
(define-fun let150 () Int (* let24 let123))
(define-fun let151 () Int (* let27 let125))
(define-fun let152 () Int (* let30 let127))
(define-fun let153 () Int (* let33 let129))
(define-fun let154 () Int (* let36 let131))
(define-fun let155 () Int (* let39 let133))
(define-fun let156 () Int (* let42 let135))
(define-fun let157 () Int (* let45 let137))
(define-fun let158 () Int (* let48 let139))
(define-fun let159 () Int (+ let51 let158 let157 let156 let155 let154 let153 let152 let151 let150 let149 let148 let147 let146 let145 let144 let143))
(define-fun let160 () Int (+ let159 let142 let108))
(define-fun let161 () Int 131072)
(define-fun let162 () Int (* let0 let161))
(define-fun let163 () Int 65536)
(define-fun let164 () Int fresh_pf34_cmp_bit16)
(define-fun let165 () Int (* let164 let163))
(define-fun let166 () Int fresh_pf33_cmp_bit15)
(define-fun let167 () Int (* let166 let111))
(define-fun let168 () Int fresh_pf32_cmp_bit14)
(define-fun let169 () Int (* let168 let113))
(define-fun let170 () Int fresh_pf31_cmp_bit13)
(define-fun let171 () Int (* let170 let115))
(define-fun let172 () Int fresh_pf30_cmp_bit12)
(define-fun let173 () Int (* let172 let117))
(define-fun let174 () Int fresh_pf29_cmp_bit11)
(define-fun let175 () Int (* let174 let119))
(define-fun let176 () Int fresh_pf28_cmp_bit10)
(define-fun let177 () Int (* let176 let121))
(define-fun let178 () Int fresh_pf27_cmp_bit9)
(define-fun let179 () Int (* let178 let123))
(define-fun let180 () Int fresh_pf26_cmp_bit8)
(define-fun let181 () Int (* let180 let125))
(define-fun let182 () Int fresh_pf25_cmp_bit7)
(define-fun let183 () Int (* let182 let127))
(define-fun let184 () Int fresh_pf24_cmp_bit6)
(define-fun let185 () Int (* let184 let129))
(define-fun let186 () Int fresh_pf23_cmp_bit5)
(define-fun let187 () Int (* let186 let131))
(define-fun let188 () Int fresh_pf22_cmp_bit4)
(define-fun let189 () Int (* let188 let133))
(define-fun let190 () Int fresh_pf21_cmp_bit3)
(define-fun let191 () Int (* let190 let135))
(define-fun let192 () Int fresh_pf20_cmp_bit2)
(define-fun let193 () Int (* let192 let137))
(define-fun let194 () Int fresh_pf19_cmp_bit1)
(define-fun let195 () Int (* let194 let139))
(define-fun let196 () Int fresh_pf18_cmp_bit0)
(define-fun let197 () Int (+ let196 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let162))
(define-fun let198 () Bool (= (mod (- let197 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let0 let0))
(define-fun let200 () Bool (= (mod (- let199 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let164 let164))
(define-fun let202 () Bool (= (mod (- let201 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let166 let166))
(define-fun let204 () Bool (= (mod (- let203 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let168 let168))
(define-fun let206 () Bool (= (mod (- let205 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let170 let170))
(define-fun let208 () Bool (= (mod (- let207 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let172 let172))
(define-fun let210 () Bool (= (mod (- let209 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let174 let174))
(define-fun let212 () Bool (= (mod (- let211 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let176 let176))
(define-fun let214 () Bool (= (mod (- let213 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let178 let178))
(define-fun let216 () Bool (= (mod (- let215 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let180 let180))
(define-fun let218 () Bool (= (mod (- let217 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let182 let182))
(define-fun let220 () Bool (= (mod (- let219 let182) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let184 let184))
(define-fun let222 () Bool (= (mod (- let221 let184) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let186 let186))
(define-fun let224 () Bool (= (mod (- let223 let186) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let188 let188))
(define-fun let226 () Bool (= (mod (- let225 let188) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let190 let190))
(define-fun let228 () Bool (= (mod (- let227 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let192 let192))
(define-fun let230 () Bool (= (mod (- let229 let192) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let194 let194))
(define-fun let232 () Bool (= (mod (- let231 let194) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let196 let196))
(define-fun let234 () Bool (= (mod (- let233 let196) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Bool (and let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198))
(define-fun let236 () Int (* let56 let109))
(define-fun let237 () Int (* let59 let111))
(define-fun let238 () Int (* let62 let113))
(define-fun let239 () Int (* let65 let115))
(define-fun let240 () Int (* let68 let117))
(define-fun let241 () Int (* let71 let119))
(define-fun let242 () Int (* let74 let121))
(define-fun let243 () Int (* let77 let123))
(define-fun let244 () Int (* let80 let125))
(define-fun let245 () Int (* let83 let127))
(define-fun let246 () Int (* let86 let129))
(define-fun let247 () Int (* let89 let131))
(define-fun let248 () Int (* let92 let133))
(define-fun let249 () Int (* let95 let135))
(define-fun let250 () Int (* let98 let137))
(define-fun let251 () Int (* let101 let139))
(define-fun let252 () Int (+ let104 let251 let250 let249 let248 let247 let246 let245 let244 let243 let242 let241 let240 let239 let238 let237 let236))
(define-fun let253 () Int (- let252))
(define-fun let254 () Int (* let4 let109))
(define-fun let255 () Int (* let7 let111))
(define-fun let256 () Int (* let10 let113))
(define-fun let257 () Int (* let13 let115))
(define-fun let258 () Int (* let16 let117))
(define-fun let259 () Int (* let19 let119))
(define-fun let260 () Int (* let22 let121))
(define-fun let261 () Int (* let25 let123))
(define-fun let262 () Int (* let28 let125))
(define-fun let263 () Int (* let31 let127))
(define-fun let264 () Int (* let34 let129))
(define-fun let265 () Int (* let37 let131))
(define-fun let266 () Int (* let40 let133))
(define-fun let267 () Int (* let43 let135))
(define-fun let268 () Int (* let46 let137))
(define-fun let269 () Int (* let49 let139))
(define-fun let270 () Int (+ let52 let269 let268 let267 let266 let265 let264 let263 let262 let261 let260 let259 let258 let257 let256 let255 let254))
(define-fun let271 () Int (+ let270 let253 let108))
(define-fun let272 () Int (* let1 let161))
(define-fun let273 () Int fresh_pf16_cmp_bit16)
(define-fun let274 () Int (* let273 let163))
(define-fun let275 () Int fresh_pf15_cmp_bit15)
(define-fun let276 () Int (* let275 let111))
(define-fun let277 () Int fresh_pf14_cmp_bit14)
(define-fun let278 () Int (* let277 let113))
(define-fun let279 () Int fresh_pf13_cmp_bit13)
(define-fun let280 () Int (* let279 let115))
(define-fun let281 () Int fresh_pf12_cmp_bit12)
(define-fun let282 () Int (* let281 let117))
(define-fun let283 () Int fresh_pf11_cmp_bit11)
(define-fun let284 () Int (* let283 let119))
(define-fun let285 () Int fresh_pf10_cmp_bit10)
(define-fun let286 () Int (* let285 let121))
(define-fun let287 () Int fresh_pf9_cmp_bit9)
(define-fun let288 () Int (* let287 let123))
(define-fun let289 () Int fresh_pf8_cmp_bit8)
(define-fun let290 () Int (* let289 let125))
(define-fun let291 () Int fresh_pf7_cmp_bit7)
(define-fun let292 () Int (* let291 let127))
(define-fun let293 () Int fresh_pf6_cmp_bit6)
(define-fun let294 () Int (* let293 let129))
(define-fun let295 () Int fresh_pf5_cmp_bit5)
(define-fun let296 () Int (* let295 let131))
(define-fun let297 () Int fresh_pf4_cmp_bit4)
(define-fun let298 () Int (* let297 let133))
(define-fun let299 () Int fresh_pf3_cmp_bit3)
(define-fun let300 () Int (* let299 let135))
(define-fun let301 () Int fresh_pf2_cmp_bit2)
(define-fun let302 () Int (* let301 let137))
(define-fun let303 () Int fresh_pf1_cmp_bit1)
(define-fun let304 () Int (* let303 let139))
(define-fun let305 () Int fresh_pf0_cmp_bit0)
(define-fun let306 () Int (+ let305 let304 let302 let300 let298 let296 let294 let292 let290 let288 let286 let284 let282 let280 let278 let276 let274 let272))
(define-fun let307 () Bool (= (mod (- let306 let271) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let308 () Int (* let1 let1))
(define-fun let309 () Bool (= (mod (- let308 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let310 () Int (* let273 let273))
(define-fun let311 () Bool (= (mod (- let310 let273) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let312 () Int (* let275 let275))
(define-fun let313 () Bool (= (mod (- let312 let275) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let314 () Int (* let277 let277))
(define-fun let315 () Bool (= (mod (- let314 let277) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let316 () Int (* let279 let279))
(define-fun let317 () Bool (= (mod (- let316 let279) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let318 () Int (* let281 let281))
(define-fun let319 () Bool (= (mod (- let318 let281) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let320 () Int (* let283 let283))
(define-fun let321 () Bool (= (mod (- let320 let283) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let322 () Int (* let285 let285))
(define-fun let323 () Bool (= (mod (- let322 let285) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let324 () Int (* let287 let287))
(define-fun let325 () Bool (= (mod (- let324 let287) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let326 () Int (* let289 let289))
(define-fun let327 () Bool (= (mod (- let326 let289) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let328 () Int (* let291 let291))
(define-fun let329 () Bool (= (mod (- let328 let291) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let330 () Int (* let293 let293))
(define-fun let331 () Bool (= (mod (- let330 let293) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let332 () Int (* let295 let295))
(define-fun let333 () Bool (= (mod (- let332 let295) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let334 () Int (* let297 let297))
(define-fun let335 () Bool (= (mod (- let334 let297) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let336 () Int (* let299 let299))
(define-fun let337 () Bool (= (mod (- let336 let299) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let338 () Int (* let301 let301))
(define-fun let339 () Bool (= (mod (- let338 let301) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let340 () Int (* let303 let303))
(define-fun let341 () Bool (= (mod (- let340 let303) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let342 () Int (* let305 let305))
(define-fun let343 () Bool (= (mod (- let342 let305) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let344 () Bool (and let343 let341 let339 let337 let335 let333 let331 let329 let327 let325 let323 let321 let319 let317 let315 let313 let311 let309 let307))
(define-fun let345 () Bool (and let344 let235 let107))
(define-fun let346 () Bool (=> let345 let2))
(define-fun let347 () Bool (not let346))
(define-fun let305!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let342!p () (Poly Int) (PMul let305!p let305!p))
(define-fun let303!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let340!p () (Poly Int) (PMul let303!p let303!p))
(define-fun let301!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let338!p () (Poly Int) (PMul let301!p let301!p))
(define-fun let299!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let336!p () (Poly Int) (PMul let299!p let299!p))
(define-fun let297!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let334!p () (Poly Int) (PMul let297!p let297!p))
(define-fun let295!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let332!p () (Poly Int) (PMul let295!p let295!p))
(define-fun let293!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let330!p () (Poly Int) (PMul let293!p let293!p))
(define-fun let291!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let328!p () (Poly Int) (PMul let291!p let291!p))
(define-fun let289!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let326!p () (Poly Int) (PMul let289!p let289!p))
(define-fun let287!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let324!p () (Poly Int) (PMul let287!p let287!p))
(define-fun let285!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let322!p () (Poly Int) (PMul let285!p let285!p))
(define-fun let283!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let320!p () (Poly Int) (PMul let283!p let283!p))
(define-fun let281!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let318!p () (Poly Int) (PMul let281!p let281!p))
(define-fun let279!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let316!p () (Poly Int) (PMul let279!p let279!p))
(define-fun let277!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let314!p () (Poly Int) (PMul let277!p let277!p))
(define-fun let275!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let312!p () (Poly Int) (PMul let275!p let275!p))
(define-fun let273!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let310!p () (Poly Int) (PMul let273!p let273!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let308!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let139!p () (Poly Int) (PConst 2))
(define-fun let304!p () (Poly Int) (PMul let303!p let139!p))
(define-fun let137!p () (Poly Int) (PConst 4))
(define-fun let302!p () (Poly Int) (PMul let301!p let137!p))
(define-fun let135!p () (Poly Int) (PConst 8))
(define-fun let300!p () (Poly Int) (PMul let299!p let135!p))
(define-fun let133!p () (Poly Int) (PConst 16))
(define-fun let298!p () (Poly Int) (PMul let297!p let133!p))
(define-fun let131!p () (Poly Int) (PConst 32))
(define-fun let296!p () (Poly Int) (PMul let295!p let131!p))
(define-fun let129!p () (Poly Int) (PConst 64))
(define-fun let294!p () (Poly Int) (PMul let293!p let129!p))
(define-fun let127!p () (Poly Int) (PConst 128))
(define-fun let292!p () (Poly Int) (PMul let291!p let127!p))
(define-fun let125!p () (Poly Int) (PConst 256))
(define-fun let290!p () (Poly Int) (PMul let289!p let125!p))
(define-fun let123!p () (Poly Int) (PConst 512))
(define-fun let288!p () (Poly Int) (PMul let287!p let123!p))
(define-fun let121!p () (Poly Int) (PConst 1024))
(define-fun let286!p () (Poly Int) (PMul let285!p let121!p))
(define-fun let119!p () (Poly Int) (PConst 2048))
(define-fun let284!p () (Poly Int) (PMul let283!p let119!p))
(define-fun let117!p () (Poly Int) (PConst 4096))
(define-fun let282!p () (Poly Int) (PMul let281!p let117!p))
(define-fun let115!p () (Poly Int) (PConst 8192))
(define-fun let280!p () (Poly Int) (PMul let279!p let115!p))
(define-fun let113!p () (Poly Int) (PConst 16384))
(define-fun let278!p () (Poly Int) (PMul let277!p let113!p))
(define-fun let111!p () (Poly Int) (PConst 32768))
(define-fun let276!p () (Poly Int) (PMul let275!p let111!p))
(define-fun let163!p () (Poly Int) (PConst 65536))
(define-fun let274!p () (Poly Int) (PMul let273!p let163!p))
(define-fun let161!p () (Poly Int) (PConst 131072))
(define-fun let272!p () (Poly Int) (PMul let1!p let161!p))
(define-fun let306!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let305!p let304!p) let302!p) let300!p) let298!p) let296!p) let294!p) let292!p) let290!p) let288!p) let286!p) let284!p) let282!p) let280!p) let278!p) let276!p) let274!p) let272!p))
(define-fun let52!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let49!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let269!p () (Poly Int) (PMul let49!p let139!p))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let268!p () (Poly Int) (PMul let46!p let137!p))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let267!p () (Poly Int) (PMul let43!p let135!p))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let266!p () (Poly Int) (PMul let40!p let133!p))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let265!p () (Poly Int) (PMul let37!p let131!p))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let264!p () (Poly Int) (PMul let34!p let129!p))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let263!p () (Poly Int) (PMul let31!p let127!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let262!p () (Poly Int) (PMul let28!p let125!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let261!p () (Poly Int) (PMul let25!p let123!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let260!p () (Poly Int) (PMul let22!p let121!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let259!p () (Poly Int) (PMul let19!p let119!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let258!p () (Poly Int) (PMul let16!p let117!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let257!p () (Poly Int) (PMul let13!p let115!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let256!p () (Poly Int) (PMul let10!p let113!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let255!p () (Poly Int) (PMul let7!p let111!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit16))
(define-fun let109!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581118977))
(define-fun let254!p () (Poly Int) (PMul let4!p let109!p))
(define-fun let270!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let269!p) let268!p) let267!p) let266!p) let265!p) let264!p) let263!p) let262!p) let261!p) let260!p) let259!p) let258!p) let257!p) let256!p) let255!p) let254!p))
(define-fun let104!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let101!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let251!p () (Poly Int) (PMul let101!p let139!p))
(define-fun let98!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let250!p () (Poly Int) (PMul let98!p let137!p))
(define-fun let95!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let249!p () (Poly Int) (PMul let95!p let135!p))
(define-fun let92!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let248!p () (Poly Int) (PMul let92!p let133!p))
(define-fun let89!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let247!p () (Poly Int) (PMul let89!p let131!p))
(define-fun let86!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let246!p () (Poly Int) (PMul let86!p let129!p))
(define-fun let83!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let245!p () (Poly Int) (PMul let83!p let127!p))
(define-fun let80!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let244!p () (Poly Int) (PMul let80!p let125!p))
(define-fun let77!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let243!p () (Poly Int) (PMul let77!p let123!p))
(define-fun let74!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let242!p () (Poly Int) (PMul let74!p let121!p))
(define-fun let71!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let241!p () (Poly Int) (PMul let71!p let119!p))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let240!p () (Poly Int) (PMul let68!p let117!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let239!p () (Poly Int) (PMul let65!p let115!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let238!p () (Poly Int) (PMul let62!p let113!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let237!p () (Poly Int) (PMul let59!p let111!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit16))
(define-fun let236!p () (Poly Int) (PMul let56!p let109!p))
(define-fun let252!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let104!p let251!p) let250!p) let249!p) let248!p) let247!p) let246!p) let245!p) let244!p) let243!p) let242!p) let241!p) let240!p) let239!p) let238!p) let237!p) let236!p))
(define-fun let253!p () (Poly Int) (PNeg let252!p))
(define-fun let108!p () (Poly Int) (PConst 131071))
(define-fun let271!p () (Poly Int) (PAdd (PAdd let270!p let253!p) let108!p))
(define-fun let196!p () (Poly Int) (PConst fresh_pf18_cmp_bit0))
(define-fun let233!p () (Poly Int) (PMul let196!p let196!p))
(define-fun let194!p () (Poly Int) (PConst fresh_pf19_cmp_bit1))
(define-fun let231!p () (Poly Int) (PMul let194!p let194!p))
(define-fun let192!p () (Poly Int) (PConst fresh_pf20_cmp_bit2))
(define-fun let229!p () (Poly Int) (PMul let192!p let192!p))
(define-fun let190!p () (Poly Int) (PConst fresh_pf21_cmp_bit3))
(define-fun let227!p () (Poly Int) (PMul let190!p let190!p))
(define-fun let188!p () (Poly Int) (PConst fresh_pf22_cmp_bit4))
(define-fun let225!p () (Poly Int) (PMul let188!p let188!p))
(define-fun let186!p () (Poly Int) (PConst fresh_pf23_cmp_bit5))
(define-fun let223!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let184!p () (Poly Int) (PConst fresh_pf24_cmp_bit6))
(define-fun let221!p () (Poly Int) (PMul let184!p let184!p))
(define-fun let182!p () (Poly Int) (PConst fresh_pf25_cmp_bit7))
(define-fun let219!p () (Poly Int) (PMul let182!p let182!p))
(define-fun let180!p () (Poly Int) (PConst fresh_pf26_cmp_bit8))
(define-fun let217!p () (Poly Int) (PMul let180!p let180!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf27_cmp_bit9))
(define-fun let215!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf28_cmp_bit10))
(define-fun let213!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf29_cmp_bit11))
(define-fun let211!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf30_cmp_bit12))
(define-fun let209!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf31_cmp_bit13))
(define-fun let207!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf32_cmp_bit14))
(define-fun let205!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf33_cmp_bit15))
(define-fun let203!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf34_cmp_bit16))
(define-fun let201!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf35_cmp_bit17))
(define-fun let199!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let195!p () (Poly Int) (PMul let194!p let139!p))
(define-fun let193!p () (Poly Int) (PMul let192!p let137!p))
(define-fun let191!p () (Poly Int) (PMul let190!p let135!p))
(define-fun let189!p () (Poly Int) (PMul let188!p let133!p))
(define-fun let187!p () (Poly Int) (PMul let186!p let131!p))
(define-fun let185!p () (Poly Int) (PMul let184!p let129!p))
(define-fun let183!p () (Poly Int) (PMul let182!p let127!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let125!p))
(define-fun let179!p () (Poly Int) (PMul let178!p let123!p))
(define-fun let177!p () (Poly Int) (PMul let176!p let121!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let119!p))
(define-fun let173!p () (Poly Int) (PMul let172!p let117!p))
(define-fun let171!p () (Poly Int) (PMul let170!p let115!p))
(define-fun let169!p () (Poly Int) (PMul let168!p let113!p))
(define-fun let167!p () (Poly Int) (PMul let166!p let111!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let163!p))
(define-fun let162!p () (Poly Int) (PMul let0!p let161!p))
(define-fun let197!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let196!p let195!p) let193!p) let191!p) let189!p) let187!p) let185!p) let183!p) let181!p) let179!p) let177!p) let175!p) let173!p) let171!p) let169!p) let167!p) let165!p) let162!p))
(define-fun let51!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let48!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let158!p () (Poly Int) (PMul let48!p let139!p))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let157!p () (Poly Int) (PMul let45!p let137!p))
(define-fun let42!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let156!p () (Poly Int) (PMul let42!p let135!p))
(define-fun let39!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let155!p () (Poly Int) (PMul let39!p let133!p))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let154!p () (Poly Int) (PMul let36!p let131!p))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let153!p () (Poly Int) (PMul let33!p let129!p))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let152!p () (Poly Int) (PMul let30!p let127!p))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let151!p () (Poly Int) (PMul let27!p let125!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let150!p () (Poly Int) (PMul let24!p let123!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let149!p () (Poly Int) (PMul let21!p let121!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let148!p () (Poly Int) (PMul let18!p let119!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let147!p () (Poly Int) (PMul let15!p let117!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let146!p () (Poly Int) (PMul let12!p let115!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit14))
(define-fun let145!p () (Poly Int) (PMul let9!p let113!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit15))
(define-fun let144!p () (Poly Int) (PMul let6!p let111!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit16))
(define-fun let143!p () (Poly Int) (PMul let3!p let109!p))
(define-fun let159!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let158!p) let157!p) let156!p) let155!p) let154!p) let153!p) let152!p) let151!p) let150!p) let149!p) let148!p) let147!p) let146!p) let145!p) let144!p) let143!p))
(define-fun let103!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let100!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let140!p () (Poly Int) (PMul let100!p let139!p))
(define-fun let97!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let138!p () (Poly Int) (PMul let97!p let137!p))
(define-fun let94!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let136!p () (Poly Int) (PMul let94!p let135!p))
(define-fun let91!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let134!p () (Poly Int) (PMul let91!p let133!p))
(define-fun let88!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let132!p () (Poly Int) (PMul let88!p let131!p))
(define-fun let85!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let130!p () (Poly Int) (PMul let85!p let129!p))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let128!p () (Poly Int) (PMul let82!p let127!p))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let126!p () (Poly Int) (PMul let79!p let125!p))
(define-fun let76!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let124!p () (Poly Int) (PMul let76!p let123!p))
(define-fun let73!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let122!p () (Poly Int) (PMul let73!p let121!p))
(define-fun let70!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let120!p () (Poly Int) (PMul let70!p let119!p))
(define-fun let67!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let118!p () (Poly Int) (PMul let67!p let117!p))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let116!p () (Poly Int) (PMul let64!p let115!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit14))
(define-fun let114!p () (Poly Int) (PMul let61!p let113!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit15))
(define-fun let112!p () (Poly Int) (PMul let58!p let111!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit16))
(define-fun let110!p () (Poly Int) (PMul let55!p let109!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let103!p let140!p) let138!p) let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let124!p) let122!p) let120!p) let118!p) let116!p) let114!p) let112!p) let110!p))
(define-fun let142!p () (Poly Int) (PNeg let141!p))
(define-fun let160!p () (Poly Int) (PAdd (PAdd let159!p let142!p) let108!p))
; native part
(assert (>= fresh_pf35_cmp_bit17 0)) ; native 0
(assert (< fresh_pf35_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 2
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit16 0)) ; native 4
(assert (< b_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit16 0)) ; native 6
(assert (< b_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit15 0)) ; native 8
(assert (< b_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit15 0)) ; native 10
(assert (< b_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit14 0)) ; native 12
(assert (< b_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit14 0)) ; native 14
(assert (< b_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit13 0)) ; native 16
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit13 0)) ; native 18
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit12 0)) ; native 20
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit12 0)) ; native 22
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit11 0)) ; native 24
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit11 0)) ; native 26
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit10 0)) ; native 28
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit10 0)) ; native 30
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit9 0)) ; native 32
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit9 0)) ; native 34
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit8 0)) ; native 36
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit8 0)) ; native 38
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit7 0)) ; native 40
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit7 0)) ; native 42
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit6 0)) ; native 44
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit6 0)) ; native 46
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit5 0)) ; native 48
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit5 0)) ; native 50
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit4 0)) ; native 52
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit4 0)) ; native 54
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit3 0)) ; native 56
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit3 0)) ; native 58
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_2_bit2 0)) ; native 60
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit2 0)) ; native 62
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_2_bit1 0)) ; native 64
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit1 0)) ; native 66
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_2_bit0 0)) ; native 68
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit0 0)) ; native 70
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit16 0)) ; native 72
(assert (< a_def_2_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit16 0)) ; native 74
(assert (< a_def_1_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit15 0)) ; native 76
(assert (< a_def_2_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit15 0)) ; native 78
(assert (< a_def_1_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit14 0)) ; native 80
(assert (< a_def_2_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit14 0)) ; native 82
(assert (< a_def_1_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit13 0)) ; native 84
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit13 0)) ; native 86
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit12 0)) ; native 88
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit12 0)) ; native 90
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_2_bit11 0)) ; native 92
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit11 0)) ; native 94
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_2_bit10 0)) ; native 96
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit10 0)) ; native 98
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_2_bit9 0)) ; native 100
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit9 0)) ; native 102
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_2_bit8 0)) ; native 104
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit8 0)) ; native 106
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_2_bit7 0)) ; native 108
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit7 0)) ; native 110
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_2_bit6 0)) ; native 112
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= a_def_1_bit6 0)) ; native 114
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= a_def_2_bit5 0)) ; native 116
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= a_def_1_bit5 0)) ; native 118
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= a_def_2_bit4 0)) ; native 120
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= a_def_1_bit4 0)) ; native 122
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= a_def_2_bit3 0)) ; native 124
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= a_def_1_bit3 0)) ; native 126
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= a_def_2_bit2 0)) ; native 128
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= a_def_1_bit2 0)) ; native 130
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= a_def_2_bit1 0)) ; native 132
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= a_def_1_bit1 0)) ; native 134
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= a_def_2_bit0 0)) ; native 136
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= a_def_1_bit0 0)) ; native 138
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= fresh_pf34_cmp_bit16 0)) ; native 140
(assert (< fresh_pf34_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= fresh_pf33_cmp_bit15 0)) ; native 142
(assert (< fresh_pf33_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= fresh_pf32_cmp_bit14 0)) ; native 144
(assert (< fresh_pf32_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= fresh_pf31_cmp_bit13 0)) ; native 146
(assert (< fresh_pf31_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= fresh_pf30_cmp_bit12 0)) ; native 148
(assert (< fresh_pf30_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= fresh_pf29_cmp_bit11 0)) ; native 150
(assert (< fresh_pf29_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= fresh_pf28_cmp_bit10 0)) ; native 152
(assert (< fresh_pf28_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= fresh_pf27_cmp_bit9 0)) ; native 154
(assert (< fresh_pf27_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= fresh_pf26_cmp_bit8 0)) ; native 156
(assert (< fresh_pf26_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= fresh_pf25_cmp_bit7 0)) ; native 158
(assert (< fresh_pf25_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= fresh_pf24_cmp_bit6 0)) ; native 160
(assert (< fresh_pf24_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= fresh_pf23_cmp_bit5 0)) ; native 162
(assert (< fresh_pf23_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= fresh_pf22_cmp_bit4 0)) ; native 164
(assert (< fresh_pf22_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= fresh_pf21_cmp_bit3 0)) ; native 166
(assert (< fresh_pf21_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= fresh_pf20_cmp_bit2 0)) ; native 168
(assert (< fresh_pf20_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= fresh_pf19_cmp_bit1 0)) ; native 170
(assert (< fresh_pf19_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert (>= fresh_pf18_cmp_bit0 0)) ; native 172
(assert (< fresh_pf18_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 173
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 174
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 175
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 176
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 177
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 178
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 179
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 180
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 181
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 182
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 183
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 184
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 185
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 186
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 187
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 188
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 189
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 190
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 191
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 192
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 193
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 194
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 195
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 196
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 197
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 198
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 199
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 200
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 201
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 202
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 203
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 204
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 205
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 206
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 207
(assert let343) ; native 208
(assert let341) ; native 209
(assert let339) ; native 210
(assert let337) ; native 211
(assert let335) ; native 212
(assert let333) ; native 213
(assert let331) ; native 214
(assert let329) ; native 215
(assert let327) ; native 216
(assert let325) ; native 217
(assert let323) ; native 218
(assert let321) ; native 219
(assert let319) ; native 220
(assert let317) ; native 221
(assert let315) ; native 222
(assert let313) ; native 223
(assert let311) ; native 224
(assert let309) ; native 225
(assert let307) ; native 226
(assert let234) ; native 227
(assert let232) ; native 228
(assert let230) ; native 229
(assert let228) ; native 230
(assert let226) ; native 231
(assert let224) ; native 232
(assert let222) ; native 233
(assert let220) ; native 234
(assert let218) ; native 235
(assert let216) ; native 236
(assert let214) ; native 237
(assert let212) ; native 238
(assert let210) ; native 239
(assert let208) ; native 240
(assert let206) ; native 241
(assert let204) ; native 242
(assert let202) ; native 243
(assert let200) ; native 244
(assert let198) ; native 245
(assert let105) ; native 246
(assert let102) ; native 247
(assert let99) ; native 248
(assert let96) ; native 249
(assert let93) ; native 250
(assert let90) ; native 251
(assert let87) ; native 252
(assert let84) ; native 253
(assert let81) ; native 254
(assert let78) ; native 255
(assert let75) ; native 256
(assert let72) ; native 257
(assert let69) ; native 258
(assert let66) ; native 259
(assert let63) ; native 260
(assert let60) ; native 261
(assert let57) ; native 262
(assert let53) ; native 263
(assert let50) ; native 264
(assert let47) ; native 265
(assert let44) ; native 266
(assert let41) ; native 267
(assert let38) ; native 268
(assert let35) ; native 269
(assert let32) ; native 270
(assert let29) ; native 271
(assert let26) ; native 272
(assert let23) ; native 273
(assert let20) ; native 274
(assert let17) ; native 275
(assert let14) ; native 276
(assert let11) ; native 277
(assert let8) ; native 278
(assert let5) ; native 279
(assert (not let2)) ; native 280
; algebraic part
(assert (eqmodP1 let342!p let305!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let340!p let303!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let338!p let301!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let336!p let299!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let334!p let297!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let332!p let295!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let330!p let293!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let328!p let291!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let326!p let289!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let324!p let287!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let322!p let285!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let320!p let283!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (eqmodP1 let318!p let281!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 220
(assert (eqmodP1 let316!p let279!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 221
(assert (eqmodP1 let314!p let277!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 222
(assert (eqmodP1 let312!p let275!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 223
(assert (eqmodP1 let310!p let273!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let308!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let306!p let271!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let233!p let196!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let231!p let194!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let229!p let192!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let227!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let225!p let188!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (eqmodP1 let223!p let186!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 232
(assert (eqmodP1 let221!p let184!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 233
(assert (eqmodP1 let219!p let182!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 234
(assert (eqmodP1 let217!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 235
(assert (eqmodP1 let215!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 236
(assert (eqmodP1 let213!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 237
(assert (eqmodP1 let211!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 238
(assert (eqmodP1 let209!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 239
(assert (eqmodP1 let207!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 240
(assert (eqmodP1 let205!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 241
(assert (eqmodP1 let203!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 242
(assert (eqmodP1 let201!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 243
(assert (eqmodP1 let199!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 244
(assert (eqmodP1 let197!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 245
(assert (eqmodP1 let104!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 246
(assert (eqmodP1 let101!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 247
(assert (eqmodP1 let98!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 248
(assert (eqmodP1 let95!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 249
(assert (eqmodP1 let92!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 250
(assert (eqmodP1 let89!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 251
(assert (eqmodP1 let86!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 252
(assert (eqmodP1 let83!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 253
(assert (eqmodP1 let80!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 254
(assert (eqmodP1 let77!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 255
(assert (eqmodP1 let74!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 256
(assert (eqmodP1 let71!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 257
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 258
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 259
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 260
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 261
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 262
(assert (eqmodP1 let52!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 263
(assert (eqmodP1 let49!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 264
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 265
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 266
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 267
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 268
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 269
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 270
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 271
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 272
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 273
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 274
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 275
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 276
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 277
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 278
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 279
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 280
(check-sat)
(exit)
