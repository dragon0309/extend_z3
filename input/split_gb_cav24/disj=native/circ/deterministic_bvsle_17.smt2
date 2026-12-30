; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsle_17.smt2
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
(define-fun let108 () Int 131072)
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
(define-fun let161 () Int (* let0 let108))
(define-fun let162 () Int 65536)
(define-fun let163 () Int fresh_pf34_cmp_bit16)
(define-fun let164 () Int (* let163 let162))
(define-fun let165 () Int fresh_pf33_cmp_bit15)
(define-fun let166 () Int (* let165 let111))
(define-fun let167 () Int fresh_pf32_cmp_bit14)
(define-fun let168 () Int (* let167 let113))
(define-fun let169 () Int fresh_pf31_cmp_bit13)
(define-fun let170 () Int (* let169 let115))
(define-fun let171 () Int fresh_pf30_cmp_bit12)
(define-fun let172 () Int (* let171 let117))
(define-fun let173 () Int fresh_pf29_cmp_bit11)
(define-fun let174 () Int (* let173 let119))
(define-fun let175 () Int fresh_pf28_cmp_bit10)
(define-fun let176 () Int (* let175 let121))
(define-fun let177 () Int fresh_pf27_cmp_bit9)
(define-fun let178 () Int (* let177 let123))
(define-fun let179 () Int fresh_pf26_cmp_bit8)
(define-fun let180 () Int (* let179 let125))
(define-fun let181 () Int fresh_pf25_cmp_bit7)
(define-fun let182 () Int (* let181 let127))
(define-fun let183 () Int fresh_pf24_cmp_bit6)
(define-fun let184 () Int (* let183 let129))
(define-fun let185 () Int fresh_pf23_cmp_bit5)
(define-fun let186 () Int (* let185 let131))
(define-fun let187 () Int fresh_pf22_cmp_bit4)
(define-fun let188 () Int (* let187 let133))
(define-fun let189 () Int fresh_pf21_cmp_bit3)
(define-fun let190 () Int (* let189 let135))
(define-fun let191 () Int fresh_pf20_cmp_bit2)
(define-fun let192 () Int (* let191 let137))
(define-fun let193 () Int fresh_pf19_cmp_bit1)
(define-fun let194 () Int (* let193 let139))
(define-fun let195 () Int fresh_pf18_cmp_bit0)
(define-fun let196 () Int (+ let195 let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let161))
(define-fun let197 () Bool (= (mod (- let196 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let0 let0))
(define-fun let199 () Bool (= (mod (- let198 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let163 let163))
(define-fun let201 () Bool (= (mod (- let200 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let165 let165))
(define-fun let203 () Bool (= (mod (- let202 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let167 let167))
(define-fun let205 () Bool (= (mod (- let204 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let169 let169))
(define-fun let207 () Bool (= (mod (- let206 let169) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let171 let171))
(define-fun let209 () Bool (= (mod (- let208 let171) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let173 let173))
(define-fun let211 () Bool (= (mod (- let210 let173) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let175 let175))
(define-fun let213 () Bool (= (mod (- let212 let175) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let177 let177))
(define-fun let215 () Bool (= (mod (- let214 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let179 let179))
(define-fun let217 () Bool (= (mod (- let216 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let181 let181))
(define-fun let219 () Bool (= (mod (- let218 let181) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let183 let183))
(define-fun let221 () Bool (= (mod (- let220 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let185 let185))
(define-fun let223 () Bool (= (mod (- let222 let185) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let187 let187))
(define-fun let225 () Bool (= (mod (- let224 let187) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let189 let189))
(define-fun let227 () Bool (= (mod (- let226 let189) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let191 let191))
(define-fun let229 () Bool (= (mod (- let228 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Int (* let193 let193))
(define-fun let231 () Bool (= (mod (- let230 let193) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Int (* let195 let195))
(define-fun let233 () Bool (= (mod (- let232 let195) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let234 () Bool (and let233 let231 let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197))
(define-fun let235 () Int (* let56 let109))
(define-fun let236 () Int (* let59 let111))
(define-fun let237 () Int (* let62 let113))
(define-fun let238 () Int (* let65 let115))
(define-fun let239 () Int (* let68 let117))
(define-fun let240 () Int (* let71 let119))
(define-fun let241 () Int (* let74 let121))
(define-fun let242 () Int (* let77 let123))
(define-fun let243 () Int (* let80 let125))
(define-fun let244 () Int (* let83 let127))
(define-fun let245 () Int (* let86 let129))
(define-fun let246 () Int (* let89 let131))
(define-fun let247 () Int (* let92 let133))
(define-fun let248 () Int (* let95 let135))
(define-fun let249 () Int (* let98 let137))
(define-fun let250 () Int (* let101 let139))
(define-fun let251 () Int (+ let104 let250 let249 let248 let247 let246 let245 let244 let243 let242 let241 let240 let239 let238 let237 let236 let235))
(define-fun let252 () Int (- let251))
(define-fun let253 () Int (* let4 let109))
(define-fun let254 () Int (* let7 let111))
(define-fun let255 () Int (* let10 let113))
(define-fun let256 () Int (* let13 let115))
(define-fun let257 () Int (* let16 let117))
(define-fun let258 () Int (* let19 let119))
(define-fun let259 () Int (* let22 let121))
(define-fun let260 () Int (* let25 let123))
(define-fun let261 () Int (* let28 let125))
(define-fun let262 () Int (* let31 let127))
(define-fun let263 () Int (* let34 let129))
(define-fun let264 () Int (* let37 let131))
(define-fun let265 () Int (* let40 let133))
(define-fun let266 () Int (* let43 let135))
(define-fun let267 () Int (* let46 let137))
(define-fun let268 () Int (* let49 let139))
(define-fun let269 () Int (+ let52 let268 let267 let266 let265 let264 let263 let262 let261 let260 let259 let258 let257 let256 let255 let254 let253))
(define-fun let270 () Int (+ let269 let252 let108))
(define-fun let271 () Int (* let1 let108))
(define-fun let272 () Int fresh_pf16_cmp_bit16)
(define-fun let273 () Int (* let272 let162))
(define-fun let274 () Int fresh_pf15_cmp_bit15)
(define-fun let275 () Int (* let274 let111))
(define-fun let276 () Int fresh_pf14_cmp_bit14)
(define-fun let277 () Int (* let276 let113))
(define-fun let278 () Int fresh_pf13_cmp_bit13)
(define-fun let279 () Int (* let278 let115))
(define-fun let280 () Int fresh_pf12_cmp_bit12)
(define-fun let281 () Int (* let280 let117))
(define-fun let282 () Int fresh_pf11_cmp_bit11)
(define-fun let283 () Int (* let282 let119))
(define-fun let284 () Int fresh_pf10_cmp_bit10)
(define-fun let285 () Int (* let284 let121))
(define-fun let286 () Int fresh_pf9_cmp_bit9)
(define-fun let287 () Int (* let286 let123))
(define-fun let288 () Int fresh_pf8_cmp_bit8)
(define-fun let289 () Int (* let288 let125))
(define-fun let290 () Int fresh_pf7_cmp_bit7)
(define-fun let291 () Int (* let290 let127))
(define-fun let292 () Int fresh_pf6_cmp_bit6)
(define-fun let293 () Int (* let292 let129))
(define-fun let294 () Int fresh_pf5_cmp_bit5)
(define-fun let295 () Int (* let294 let131))
(define-fun let296 () Int fresh_pf4_cmp_bit4)
(define-fun let297 () Int (* let296 let133))
(define-fun let298 () Int fresh_pf3_cmp_bit3)
(define-fun let299 () Int (* let298 let135))
(define-fun let300 () Int fresh_pf2_cmp_bit2)
(define-fun let301 () Int (* let300 let137))
(define-fun let302 () Int fresh_pf1_cmp_bit1)
(define-fun let303 () Int (* let302 let139))
(define-fun let304 () Int fresh_pf0_cmp_bit0)
(define-fun let305 () Int (+ let304 let303 let301 let299 let297 let295 let293 let291 let289 let287 let285 let283 let281 let279 let277 let275 let273 let271))
(define-fun let306 () Bool (= (mod (- let305 let270) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let307 () Int (* let1 let1))
(define-fun let308 () Bool (= (mod (- let307 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let309 () Int (* let272 let272))
(define-fun let310 () Bool (= (mod (- let309 let272) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let311 () Int (* let274 let274))
(define-fun let312 () Bool (= (mod (- let311 let274) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let313 () Int (* let276 let276))
(define-fun let314 () Bool (= (mod (- let313 let276) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let315 () Int (* let278 let278))
(define-fun let316 () Bool (= (mod (- let315 let278) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let317 () Int (* let280 let280))
(define-fun let318 () Bool (= (mod (- let317 let280) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let319 () Int (* let282 let282))
(define-fun let320 () Bool (= (mod (- let319 let282) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let321 () Int (* let284 let284))
(define-fun let322 () Bool (= (mod (- let321 let284) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let323 () Int (* let286 let286))
(define-fun let324 () Bool (= (mod (- let323 let286) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let325 () Int (* let288 let288))
(define-fun let326 () Bool (= (mod (- let325 let288) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let327 () Int (* let290 let290))
(define-fun let328 () Bool (= (mod (- let327 let290) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let329 () Int (* let292 let292))
(define-fun let330 () Bool (= (mod (- let329 let292) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let331 () Int (* let294 let294))
(define-fun let332 () Bool (= (mod (- let331 let294) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let333 () Int (* let296 let296))
(define-fun let334 () Bool (= (mod (- let333 let296) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let335 () Int (* let298 let298))
(define-fun let336 () Bool (= (mod (- let335 let298) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let337 () Int (* let300 let300))
(define-fun let338 () Bool (= (mod (- let337 let300) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let339 () Int (* let302 let302))
(define-fun let340 () Bool (= (mod (- let339 let302) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let341 () Int (* let304 let304))
(define-fun let342 () Bool (= (mod (- let341 let304) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let343 () Bool (and let342 let340 let338 let336 let334 let332 let330 let328 let326 let324 let322 let320 let318 let316 let314 let312 let310 let308 let306))
(define-fun let344 () Bool (and let343 let234 let107))
(define-fun let345 () Bool (=> let344 let2))
(define-fun let346 () Bool (not let345))
(define-fun let304!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let341!p () (Poly Int) (PMul let304!p let304!p))
(define-fun let302!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let339!p () (Poly Int) (PMul let302!p let302!p))
(define-fun let300!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let337!p () (Poly Int) (PMul let300!p let300!p))
(define-fun let298!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let335!p () (Poly Int) (PMul let298!p let298!p))
(define-fun let296!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let333!p () (Poly Int) (PMul let296!p let296!p))
(define-fun let294!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let331!p () (Poly Int) (PMul let294!p let294!p))
(define-fun let292!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let329!p () (Poly Int) (PMul let292!p let292!p))
(define-fun let290!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let327!p () (Poly Int) (PMul let290!p let290!p))
(define-fun let288!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let325!p () (Poly Int) (PMul let288!p let288!p))
(define-fun let286!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let323!p () (Poly Int) (PMul let286!p let286!p))
(define-fun let284!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let321!p () (Poly Int) (PMul let284!p let284!p))
(define-fun let282!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let319!p () (Poly Int) (PMul let282!p let282!p))
(define-fun let280!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let317!p () (Poly Int) (PMul let280!p let280!p))
(define-fun let278!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let315!p () (Poly Int) (PMul let278!p let278!p))
(define-fun let276!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let313!p () (Poly Int) (PMul let276!p let276!p))
(define-fun let274!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let311!p () (Poly Int) (PMul let274!p let274!p))
(define-fun let272!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let309!p () (Poly Int) (PMul let272!p let272!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let307!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let139!p () (Poly Int) (PConst 2))
(define-fun let303!p () (Poly Int) (PMul let302!p let139!p))
(define-fun let137!p () (Poly Int) (PConst 4))
(define-fun let301!p () (Poly Int) (PMul let300!p let137!p))
(define-fun let135!p () (Poly Int) (PConst 8))
(define-fun let299!p () (Poly Int) (PMul let298!p let135!p))
(define-fun let133!p () (Poly Int) (PConst 16))
(define-fun let297!p () (Poly Int) (PMul let296!p let133!p))
(define-fun let131!p () (Poly Int) (PConst 32))
(define-fun let295!p () (Poly Int) (PMul let294!p let131!p))
(define-fun let129!p () (Poly Int) (PConst 64))
(define-fun let293!p () (Poly Int) (PMul let292!p let129!p))
(define-fun let127!p () (Poly Int) (PConst 128))
(define-fun let291!p () (Poly Int) (PMul let290!p let127!p))
(define-fun let125!p () (Poly Int) (PConst 256))
(define-fun let289!p () (Poly Int) (PMul let288!p let125!p))
(define-fun let123!p () (Poly Int) (PConst 512))
(define-fun let287!p () (Poly Int) (PMul let286!p let123!p))
(define-fun let121!p () (Poly Int) (PConst 1024))
(define-fun let285!p () (Poly Int) (PMul let284!p let121!p))
(define-fun let119!p () (Poly Int) (PConst 2048))
(define-fun let283!p () (Poly Int) (PMul let282!p let119!p))
(define-fun let117!p () (Poly Int) (PConst 4096))
(define-fun let281!p () (Poly Int) (PMul let280!p let117!p))
(define-fun let115!p () (Poly Int) (PConst 8192))
(define-fun let279!p () (Poly Int) (PMul let278!p let115!p))
(define-fun let113!p () (Poly Int) (PConst 16384))
(define-fun let277!p () (Poly Int) (PMul let276!p let113!p))
(define-fun let111!p () (Poly Int) (PConst 32768))
(define-fun let275!p () (Poly Int) (PMul let274!p let111!p))
(define-fun let162!p () (Poly Int) (PConst 65536))
(define-fun let273!p () (Poly Int) (PMul let272!p let162!p))
(define-fun let108!p () (Poly Int) (PConst 131072))
(define-fun let271!p () (Poly Int) (PMul let1!p let108!p))
(define-fun let305!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let304!p let303!p) let301!p) let299!p) let297!p) let295!p) let293!p) let291!p) let289!p) let287!p) let285!p) let283!p) let281!p) let279!p) let277!p) let275!p) let273!p) let271!p))
(define-fun let52!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let49!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let268!p () (Poly Int) (PMul let49!p let139!p))
(define-fun let46!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let267!p () (Poly Int) (PMul let46!p let137!p))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let266!p () (Poly Int) (PMul let43!p let135!p))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let265!p () (Poly Int) (PMul let40!p let133!p))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let264!p () (Poly Int) (PMul let37!p let131!p))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let263!p () (Poly Int) (PMul let34!p let129!p))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let262!p () (Poly Int) (PMul let31!p let127!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let261!p () (Poly Int) (PMul let28!p let125!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let260!p () (Poly Int) (PMul let25!p let123!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let259!p () (Poly Int) (PMul let22!p let121!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let258!p () (Poly Int) (PMul let19!p let119!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let257!p () (Poly Int) (PMul let16!p let117!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let256!p () (Poly Int) (PMul let13!p let115!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit14))
(define-fun let255!p () (Poly Int) (PMul let10!p let113!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit15))
(define-fun let254!p () (Poly Int) (PMul let7!p let111!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit16))
(define-fun let109!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581118977))
(define-fun let253!p () (Poly Int) (PMul let4!p let109!p))
(define-fun let269!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let52!p let268!p) let267!p) let266!p) let265!p) let264!p) let263!p) let262!p) let261!p) let260!p) let259!p) let258!p) let257!p) let256!p) let255!p) let254!p) let253!p))
(define-fun let104!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let101!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let250!p () (Poly Int) (PMul let101!p let139!p))
(define-fun let98!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let249!p () (Poly Int) (PMul let98!p let137!p))
(define-fun let95!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let248!p () (Poly Int) (PMul let95!p let135!p))
(define-fun let92!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let247!p () (Poly Int) (PMul let92!p let133!p))
(define-fun let89!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let246!p () (Poly Int) (PMul let89!p let131!p))
(define-fun let86!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let245!p () (Poly Int) (PMul let86!p let129!p))
(define-fun let83!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let244!p () (Poly Int) (PMul let83!p let127!p))
(define-fun let80!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let243!p () (Poly Int) (PMul let80!p let125!p))
(define-fun let77!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let242!p () (Poly Int) (PMul let77!p let123!p))
(define-fun let74!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let241!p () (Poly Int) (PMul let74!p let121!p))
(define-fun let71!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let240!p () (Poly Int) (PMul let71!p let119!p))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let239!p () (Poly Int) (PMul let68!p let117!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let238!p () (Poly Int) (PMul let65!p let115!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit14))
(define-fun let237!p () (Poly Int) (PMul let62!p let113!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit15))
(define-fun let236!p () (Poly Int) (PMul let59!p let111!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit16))
(define-fun let235!p () (Poly Int) (PMul let56!p let109!p))
(define-fun let251!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let104!p let250!p) let249!p) let248!p) let247!p) let246!p) let245!p) let244!p) let243!p) let242!p) let241!p) let240!p) let239!p) let238!p) let237!p) let236!p) let235!p))
(define-fun let252!p () (Poly Int) (PNeg let251!p))
(define-fun let270!p () (Poly Int) (PAdd (PAdd let269!p let252!p) let108!p))
(define-fun let195!p () (Poly Int) (PConst fresh_pf18_cmp_bit0))
(define-fun let232!p () (Poly Int) (PMul let195!p let195!p))
(define-fun let193!p () (Poly Int) (PConst fresh_pf19_cmp_bit1))
(define-fun let230!p () (Poly Int) (PMul let193!p let193!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf20_cmp_bit2))
(define-fun let228!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let189!p () (Poly Int) (PConst fresh_pf21_cmp_bit3))
(define-fun let226!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let187!p () (Poly Int) (PConst fresh_pf22_cmp_bit4))
(define-fun let224!p () (Poly Int) (PMul let187!p let187!p))
(define-fun let185!p () (Poly Int) (PConst fresh_pf23_cmp_bit5))
(define-fun let222!p () (Poly Int) (PMul let185!p let185!p))
(define-fun let183!p () (Poly Int) (PConst fresh_pf24_cmp_bit6))
(define-fun let220!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let181!p () (Poly Int) (PConst fresh_pf25_cmp_bit7))
(define-fun let218!p () (Poly Int) (PMul let181!p let181!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf26_cmp_bit8))
(define-fun let216!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let177!p () (Poly Int) (PConst fresh_pf27_cmp_bit9))
(define-fun let214!p () (Poly Int) (PMul let177!p let177!p))
(define-fun let175!p () (Poly Int) (PConst fresh_pf28_cmp_bit10))
(define-fun let212!p () (Poly Int) (PMul let175!p let175!p))
(define-fun let173!p () (Poly Int) (PConst fresh_pf29_cmp_bit11))
(define-fun let210!p () (Poly Int) (PMul let173!p let173!p))
(define-fun let171!p () (Poly Int) (PConst fresh_pf30_cmp_bit12))
(define-fun let208!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let169!p () (Poly Int) (PConst fresh_pf31_cmp_bit13))
(define-fun let206!p () (Poly Int) (PMul let169!p let169!p))
(define-fun let167!p () (Poly Int) (PConst fresh_pf32_cmp_bit14))
(define-fun let204!p () (Poly Int) (PMul let167!p let167!p))
(define-fun let165!p () (Poly Int) (PConst fresh_pf33_cmp_bit15))
(define-fun let202!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf34_cmp_bit16))
(define-fun let200!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf35_cmp_bit17))
(define-fun let198!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let194!p () (Poly Int) (PMul let193!p let139!p))
(define-fun let192!p () (Poly Int) (PMul let191!p let137!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let135!p))
(define-fun let188!p () (Poly Int) (PMul let187!p let133!p))
(define-fun let186!p () (Poly Int) (PMul let185!p let131!p))
(define-fun let184!p () (Poly Int) (PMul let183!p let129!p))
(define-fun let182!p () (Poly Int) (PMul let181!p let127!p))
(define-fun let180!p () (Poly Int) (PMul let179!p let125!p))
(define-fun let178!p () (Poly Int) (PMul let177!p let123!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let121!p))
(define-fun let174!p () (Poly Int) (PMul let173!p let119!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let117!p))
(define-fun let170!p () (Poly Int) (PMul let169!p let115!p))
(define-fun let168!p () (Poly Int) (PMul let167!p let113!p))
(define-fun let166!p () (Poly Int) (PMul let165!p let111!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let162!p))
(define-fun let161!p () (Poly Int) (PMul let0!p let108!p))
(define-fun let196!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let195!p let194!p) let192!p) let190!p) let188!p) let186!p) let184!p) let182!p) let180!p) let178!p) let176!p) let174!p) let172!p) let170!p) let168!p) let166!p) let164!p) let161!p))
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
(assert let342) ; native 208
(assert let340) ; native 209
(assert let338) ; native 210
(assert let336) ; native 211
(assert let334) ; native 212
(assert let332) ; native 213
(assert let330) ; native 214
(assert let328) ; native 215
(assert let326) ; native 216
(assert let324) ; native 217
(assert let322) ; native 218
(assert let320) ; native 219
(assert let318) ; native 220
(assert let316) ; native 221
(assert let314) ; native 222
(assert let312) ; native 223
(assert let310) ; native 224
(assert let308) ; native 225
(assert let306) ; native 226
(assert let233) ; native 227
(assert let231) ; native 228
(assert let229) ; native 229
(assert let227) ; native 230
(assert let225) ; native 231
(assert let223) ; native 232
(assert let221) ; native 233
(assert let219) ; native 234
(assert let217) ; native 235
(assert let215) ; native 236
(assert let213) ; native 237
(assert let211) ; native 238
(assert let209) ; native 239
(assert let207) ; native 240
(assert let205) ; native 241
(assert let203) ; native 242
(assert let201) ; native 243
(assert let199) ; native 244
(assert let197) ; native 245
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
(assert (eqmodP1 let341!p let304!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let339!p let302!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let337!p let300!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let335!p let298!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let333!p let296!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let331!p let294!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let329!p let292!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let327!p let290!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let325!p let288!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let323!p let286!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let321!p let284!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let319!p let282!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (eqmodP1 let317!p let280!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 220
(assert (eqmodP1 let315!p let278!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 221
(assert (eqmodP1 let313!p let276!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 222
(assert (eqmodP1 let311!p let274!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 223
(assert (eqmodP1 let309!p let272!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let307!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let305!p let270!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let232!p let195!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let230!p let193!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let228!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let226!p let189!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let224!p let187!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (eqmodP1 let222!p let185!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 232
(assert (eqmodP1 let220!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 233
(assert (eqmodP1 let218!p let181!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 234
(assert (eqmodP1 let216!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 235
(assert (eqmodP1 let214!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 236
(assert (eqmodP1 let212!p let175!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 237
(assert (eqmodP1 let210!p let173!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 238
(assert (eqmodP1 let208!p let171!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 239
(assert (eqmodP1 let206!p let169!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 240
(assert (eqmodP1 let204!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 241
(assert (eqmodP1 let202!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 242
(assert (eqmodP1 let200!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 243
(assert (eqmodP1 let198!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 244
(assert (eqmodP1 let196!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 245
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
