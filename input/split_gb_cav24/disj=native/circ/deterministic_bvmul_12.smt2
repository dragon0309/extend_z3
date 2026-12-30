; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 52/52/52/52 disj 0/0/0/0 neg 1/1/1/1 other 104/0/104/0; selectors 0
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
(declare-fun fresh_pf35_sum_bit11 () Int)
(declare-fun fresh_pf34_sum_bit10 () Int)
(declare-fun fresh_pf33_sum_bit9 () Int)
(declare-fun fresh_pf32_sum_bit8 () Int)
(declare-fun fresh_pf31_sum_bit7 () Int)
(declare-fun fresh_pf30_sum_bit6 () Int)
(declare-fun fresh_pf29_sum_bit5 () Int)
(declare-fun fresh_pf28_sum_bit4 () Int)
(declare-fun fresh_pf27_sum_bit3 () Int)
(declare-fun fresh_pf26_sum_bit2 () Int)
(declare-fun fresh_pf25_sum_bit1 () Int)
(declare-fun fresh_pf24_sum_bit0 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf47_sum_bit23 () Int)
(declare-fun fresh_pf46_sum_bit22 () Int)
(declare-fun fresh_pf45_sum_bit21 () Int)
(declare-fun fresh_pf44_sum_bit20 () Int)
(declare-fun fresh_pf43_sum_bit19 () Int)
(declare-fun fresh_pf42_sum_bit18 () Int)
(declare-fun fresh_pf41_sum_bit17 () Int)
(declare-fun fresh_pf40_sum_bit16 () Int)
(declare-fun fresh_pf39_sum_bit15 () Int)
(declare-fun fresh_pf38_sum_bit14 () Int)
(declare-fun fresh_pf37_sum_bit13 () Int)
(declare-fun fresh_pf36_sum_bit12 () Int)
(declare-fun fresh_pf23_sum_bit23 () Int)
(declare-fun fresh_pf22_sum_bit22 () Int)
(declare-fun fresh_pf21_sum_bit21 () Int)
(declare-fun fresh_pf20_sum_bit20 () Int)
(declare-fun fresh_pf19_sum_bit19 () Int)
(declare-fun fresh_pf18_sum_bit18 () Int)
(declare-fun fresh_pf17_sum_bit17 () Int)
(declare-fun fresh_pf16_sum_bit16 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(define-fun let0 () Int 2048)
(define-fun let1 () Int fresh_pf35_sum_bit11)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 1024)
(define-fun let4 () Int fresh_pf34_sum_bit10)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 512)
(define-fun let7 () Int fresh_pf33_sum_bit9)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 256)
(define-fun let10 () Int fresh_pf32_sum_bit8)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 128)
(define-fun let13 () Int fresh_pf31_sum_bit7)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 64)
(define-fun let16 () Int fresh_pf30_sum_bit6)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 32)
(define-fun let19 () Int fresh_pf29_sum_bit5)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 16)
(define-fun let22 () Int fresh_pf28_sum_bit4)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int 8)
(define-fun let25 () Int fresh_pf27_sum_bit3)
(define-fun let26 () Int (* let25 let24))
(define-fun let27 () Int 4)
(define-fun let28 () Int fresh_pf26_sum_bit2)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Int 2)
(define-fun let31 () Int fresh_pf25_sum_bit1)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int fresh_pf24_sum_bit0)
(define-fun let34 () Int (+ let33 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let35 () Int fresh_pf11_sum_bit11)
(define-fun let36 () Int (* let35 let0))
(define-fun let37 () Int fresh_pf10_sum_bit10)
(define-fun let38 () Int (* let37 let3))
(define-fun let39 () Int fresh_pf9_sum_bit9)
(define-fun let40 () Int (* let39 let6))
(define-fun let41 () Int fresh_pf8_sum_bit8)
(define-fun let42 () Int (* let41 let9))
(define-fun let43 () Int fresh_pf7_sum_bit7)
(define-fun let44 () Int (* let43 let12))
(define-fun let45 () Int fresh_pf6_sum_bit6)
(define-fun let46 () Int (* let45 let15))
(define-fun let47 () Int fresh_pf5_sum_bit5)
(define-fun let48 () Int (* let47 let18))
(define-fun let49 () Int fresh_pf4_sum_bit4)
(define-fun let50 () Int (* let49 let21))
(define-fun let51 () Int fresh_pf3_sum_bit3)
(define-fun let52 () Int (* let51 let24))
(define-fun let53 () Int fresh_pf2_sum_bit2)
(define-fun let54 () Int (* let53 let27))
(define-fun let55 () Int fresh_pf1_sum_bit1)
(define-fun let56 () Int (* let55 let30))
(define-fun let57 () Int fresh_pf0_sum_bit0)
(define-fun let58 () Int (+ let57 let56 let54 let52 let50 let48 let46 let44 let42 let40 let38 let36))
(define-fun let59 () Bool (= (mod (- let58 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int b_def_2_uint)
(define-fun let61 () Int b_def_1_uint)
(define-fun let62 () Bool (= (mod (- let61 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int a_def_2_uint)
(define-fun let64 () Int a_def_1_uint)
(define-fun let65 () Bool (= (mod (- let64 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (and let65 let62))
(define-fun let67 () Int (* let63 let60))
(define-fun let68 () Int 8388608)
(define-fun let69 () Int fresh_pf47_sum_bit23)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 4194304)
(define-fun let72 () Int fresh_pf46_sum_bit22)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 2097152)
(define-fun let75 () Int fresh_pf45_sum_bit21)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int 1048576)
(define-fun let78 () Int fresh_pf44_sum_bit20)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Int 524288)
(define-fun let81 () Int fresh_pf43_sum_bit19)
(define-fun let82 () Int (* let81 let80))
(define-fun let83 () Int 262144)
(define-fun let84 () Int fresh_pf42_sum_bit18)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Int 131072)
(define-fun let87 () Int fresh_pf41_sum_bit17)
(define-fun let88 () Int (* let87 let86))
(define-fun let89 () Int 65536)
(define-fun let90 () Int fresh_pf40_sum_bit16)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int 32768)
(define-fun let93 () Int fresh_pf39_sum_bit15)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Int 16384)
(define-fun let96 () Int fresh_pf38_sum_bit14)
(define-fun let97 () Int (* let96 let95))
(define-fun let98 () Int 8192)
(define-fun let99 () Int fresh_pf37_sum_bit13)
(define-fun let100 () Int (* let99 let98))
(define-fun let101 () Int 4096)
(define-fun let102 () Int fresh_pf36_sum_bit12)
(define-fun let103 () Int (* let102 let101))
(define-fun let104 () Int (+ let33 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5 let2 let103 let100 let97 let94 let91 let88 let85 let82 let79 let76 let73 let70))
(define-fun let105 () Bool (= (mod (- let104 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let69 let69))
(define-fun let107 () Bool (= (mod (- let106 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let72 let72))
(define-fun let109 () Bool (= (mod (- let108 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let75 let75))
(define-fun let111 () Bool (= (mod (- let110 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let78 let78))
(define-fun let113 () Bool (= (mod (- let112 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let81 let81))
(define-fun let115 () Bool (= (mod (- let114 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let84 let84))
(define-fun let117 () Bool (= (mod (- let116 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let87 let87))
(define-fun let119 () Bool (= (mod (- let118 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let90 let90))
(define-fun let121 () Bool (= (mod (- let120 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let93 let93))
(define-fun let123 () Bool (= (mod (- let122 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let96 let96))
(define-fun let125 () Bool (= (mod (- let124 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let99 let99))
(define-fun let127 () Bool (= (mod (- let126 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let102 let102))
(define-fun let129 () Bool (= (mod (- let128 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let1 let1))
(define-fun let131 () Bool (= (mod (- let130 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let4 let4))
(define-fun let133 () Bool (= (mod (- let132 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let7 let7))
(define-fun let135 () Bool (= (mod (- let134 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (* let10 let10))
(define-fun let137 () Bool (= (mod (- let136 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let13 let13))
(define-fun let139 () Bool (= (mod (- let138 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let16 let16))
(define-fun let141 () Bool (= (mod (- let140 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let19 let19))
(define-fun let143 () Bool (= (mod (- let142 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let22 let22))
(define-fun let145 () Bool (= (mod (- let144 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let25 let25))
(define-fun let147 () Bool (= (mod (- let146 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let28 let28))
(define-fun let149 () Bool (= (mod (- let148 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let31 let31))
(define-fun let151 () Bool (= (mod (- let150 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let33 let33))
(define-fun let153 () Bool (= (mod (- let152 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Bool (and let153 let151 let149 let147 let145 let143 let141 let139 let137 let135 let133 let131 let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105))
(define-fun let155 () Int (* let64 let61))
(define-fun let156 () Int fresh_pf23_sum_bit23)
(define-fun let157 () Int (* let156 let68))
(define-fun let158 () Int fresh_pf22_sum_bit22)
(define-fun let159 () Int (* let158 let71))
(define-fun let160 () Int fresh_pf21_sum_bit21)
(define-fun let161 () Int (* let160 let74))
(define-fun let162 () Int fresh_pf20_sum_bit20)
(define-fun let163 () Int (* let162 let77))
(define-fun let164 () Int fresh_pf19_sum_bit19)
(define-fun let165 () Int (* let164 let80))
(define-fun let166 () Int fresh_pf18_sum_bit18)
(define-fun let167 () Int (* let166 let83))
(define-fun let168 () Int fresh_pf17_sum_bit17)
(define-fun let169 () Int (* let168 let86))
(define-fun let170 () Int fresh_pf16_sum_bit16)
(define-fun let171 () Int (* let170 let89))
(define-fun let172 () Int fresh_pf15_sum_bit15)
(define-fun let173 () Int (* let172 let92))
(define-fun let174 () Int fresh_pf14_sum_bit14)
(define-fun let175 () Int (* let174 let95))
(define-fun let176 () Int fresh_pf13_sum_bit13)
(define-fun let177 () Int (* let176 let98))
(define-fun let178 () Int fresh_pf12_sum_bit12)
(define-fun let179 () Int (* let178 let101))
(define-fun let180 () Int (+ let57 let56 let54 let52 let50 let48 let46 let44 let42 let40 let38 let36 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let159 let157))
(define-fun let181 () Bool (= (mod (- let180 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let156 let156))
(define-fun let183 () Bool (= (mod (- let182 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let158 let158))
(define-fun let185 () Bool (= (mod (- let184 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let160 let160))
(define-fun let187 () Bool (= (mod (- let186 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let162 let162))
(define-fun let189 () Bool (= (mod (- let188 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let164 let164))
(define-fun let191 () Bool (= (mod (- let190 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let166 let166))
(define-fun let193 () Bool (= (mod (- let192 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let168 let168))
(define-fun let195 () Bool (= (mod (- let194 let168) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let170 let170))
(define-fun let197 () Bool (= (mod (- let196 let170) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let172 let172))
(define-fun let199 () Bool (= (mod (- let198 let172) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let174 let174))
(define-fun let201 () Bool (= (mod (- let200 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let176 let176))
(define-fun let203 () Bool (= (mod (- let202 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let178 let178))
(define-fun let205 () Bool (= (mod (- let204 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let35 let35))
(define-fun let207 () Bool (= (mod (- let206 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let37 let37))
(define-fun let209 () Bool (= (mod (- let208 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let39 let39))
(define-fun let211 () Bool (= (mod (- let210 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let41 let41))
(define-fun let213 () Bool (= (mod (- let212 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let43 let43))
(define-fun let215 () Bool (= (mod (- let214 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let45 let45))
(define-fun let217 () Bool (= (mod (- let216 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let47 let47))
(define-fun let219 () Bool (= (mod (- let218 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let49 let49))
(define-fun let221 () Bool (= (mod (- let220 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let51 let51))
(define-fun let223 () Bool (= (mod (- let222 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let53 let53))
(define-fun let225 () Bool (= (mod (- let224 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Int (* let55 let55))
(define-fun let227 () Bool (= (mod (- let226 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Int (* let57 let57))
(define-fun let229 () Bool (= (mod (- let228 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Bool (and let229 let227 let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181))
(define-fun let231 () Bool (and let230 let154 let66))
(define-fun let232 () Bool (=> let231 let59))
(define-fun let233 () Bool (not let232))
(define-fun let57!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let228!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let226!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let53!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let224!p () (Poly Int) (PMul let53!p let53!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let222!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let220!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let218!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let216!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let43!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let214!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let212!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let210!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let37!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let208!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let35!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let206!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let204!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let176!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let202!p () (Poly Int) (PMul let176!p let176!p))
(define-fun let174!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let200!p () (Poly Int) (PMul let174!p let174!p))
(define-fun let172!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let198!p () (Poly Int) (PMul let172!p let172!p))
(define-fun let170!p () (Poly Int) (PConst fresh_pf16_sum_bit16))
(define-fun let196!p () (Poly Int) (PMul let170!p let170!p))
(define-fun let168!p () (Poly Int) (PConst fresh_pf17_sum_bit17))
(define-fun let194!p () (Poly Int) (PMul let168!p let168!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf18_sum_bit18))
(define-fun let192!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let164!p () (Poly Int) (PConst fresh_pf19_sum_bit19))
(define-fun let190!p () (Poly Int) (PMul let164!p let164!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf20_sum_bit20))
(define-fun let188!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf21_sum_bit21))
(define-fun let186!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf22_sum_bit22))
(define-fun let184!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf23_sum_bit23))
(define-fun let182!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let30!p () (Poly Int) (PConst 2))
(define-fun let56!p () (Poly Int) (PMul let55!p let30!p))
(define-fun let27!p () (Poly Int) (PConst 4))
(define-fun let54!p () (Poly Int) (PMul let53!p let27!p))
(define-fun let24!p () (Poly Int) (PConst 8))
(define-fun let52!p () (Poly Int) (PMul let51!p let24!p))
(define-fun let21!p () (Poly Int) (PConst 16))
(define-fun let50!p () (Poly Int) (PMul let49!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 32))
(define-fun let48!p () (Poly Int) (PMul let47!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 64))
(define-fun let46!p () (Poly Int) (PMul let45!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 128))
(define-fun let44!p () (Poly Int) (PMul let43!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 256))
(define-fun let42!p () (Poly Int) (PMul let41!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 512))
(define-fun let40!p () (Poly Int) (PMul let39!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 1024))
(define-fun let38!p () (Poly Int) (PMul let37!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 2048))
(define-fun let36!p () (Poly Int) (PMul let35!p let0!p))
(define-fun let101!p () (Poly Int) (PConst 4096))
(define-fun let179!p () (Poly Int) (PMul let178!p let101!p))
(define-fun let98!p () (Poly Int) (PConst 8192))
(define-fun let177!p () (Poly Int) (PMul let176!p let98!p))
(define-fun let95!p () (Poly Int) (PConst 16384))
(define-fun let175!p () (Poly Int) (PMul let174!p let95!p))
(define-fun let92!p () (Poly Int) (PConst 32768))
(define-fun let173!p () (Poly Int) (PMul let172!p let92!p))
(define-fun let89!p () (Poly Int) (PConst 65536))
(define-fun let171!p () (Poly Int) (PMul let170!p let89!p))
(define-fun let86!p () (Poly Int) (PConst 131072))
(define-fun let169!p () (Poly Int) (PMul let168!p let86!p))
(define-fun let83!p () (Poly Int) (PConst 262144))
(define-fun let167!p () (Poly Int) (PMul let166!p let83!p))
(define-fun let80!p () (Poly Int) (PConst 524288))
(define-fun let165!p () (Poly Int) (PMul let164!p let80!p))
(define-fun let77!p () (Poly Int) (PConst 1048576))
(define-fun let163!p () (Poly Int) (PMul let162!p let77!p))
(define-fun let74!p () (Poly Int) (PConst 2097152))
(define-fun let161!p () (Poly Int) (PMul let160!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 4194304))
(define-fun let159!p () (Poly Int) (PMul let158!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 8388608))
(define-fun let157!p () (Poly Int) (PMul let156!p let68!p))
(define-fun let180!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let57!p let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p) let40!p) let38!p) let36!p) let179!p) let177!p) let175!p) let173!p) let171!p) let169!p) let167!p) let165!p) let163!p) let161!p) let159!p) let157!p))
(define-fun let64!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let61!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let155!p () (Poly Int) (PMul let64!p let61!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf24_sum_bit0))
(define-fun let152!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf25_sum_bit1))
(define-fun let150!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf26_sum_bit2))
(define-fun let148!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let25!p () (Poly Int) (PConst fresh_pf27_sum_bit3))
(define-fun let146!p () (Poly Int) (PMul let25!p let25!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf28_sum_bit4))
(define-fun let144!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf29_sum_bit5))
(define-fun let142!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf30_sum_bit6))
(define-fun let140!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf31_sum_bit7))
(define-fun let138!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf32_sum_bit8))
(define-fun let136!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf33_sum_bit9))
(define-fun let134!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf34_sum_bit10))
(define-fun let132!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf35_sum_bit11))
(define-fun let130!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let102!p () (Poly Int) (PConst fresh_pf36_sum_bit12))
(define-fun let128!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let99!p () (Poly Int) (PConst fresh_pf37_sum_bit13))
(define-fun let126!p () (Poly Int) (PMul let99!p let99!p))
(define-fun let96!p () (Poly Int) (PConst fresh_pf38_sum_bit14))
(define-fun let124!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let93!p () (Poly Int) (PConst fresh_pf39_sum_bit15))
(define-fun let122!p () (Poly Int) (PMul let93!p let93!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf40_sum_bit16))
(define-fun let120!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf41_sum_bit17))
(define-fun let118!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf42_sum_bit18))
(define-fun let116!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf43_sum_bit19))
(define-fun let114!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf44_sum_bit20))
(define-fun let112!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf45_sum_bit21))
(define-fun let110!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf46_sum_bit22))
(define-fun let108!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf47_sum_bit23))
(define-fun let106!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let24!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let98!p))
(define-fun let97!p () (Poly Int) (PMul let96!p let95!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let86!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let80!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let77!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let33!p let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let103!p) let100!p) let97!p) let94!p) let91!p) let88!p) let85!p) let82!p) let79!p) let76!p) let73!p) let70!p))
(define-fun let63!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let60!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let67!p () (Poly Int) (PMul let63!p let60!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let57!p let56!p) let54!p) let52!p) let50!p) let48!p) let46!p) let44!p) let42!p) let40!p) let38!p) let36!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let33!p let32!p) let29!p) let26!p) let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf35_sum_bit11 0)) ; native 0
(assert (< fresh_pf35_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf34_sum_bit10 0)) ; native 2
(assert (< fresh_pf34_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf33_sum_bit9 0)) ; native 4
(assert (< fresh_pf33_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf32_sum_bit8 0)) ; native 6
(assert (< fresh_pf32_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf31_sum_bit7 0)) ; native 8
(assert (< fresh_pf31_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf30_sum_bit6 0)) ; native 10
(assert (< fresh_pf30_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf29_sum_bit5 0)) ; native 12
(assert (< fresh_pf29_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf28_sum_bit4 0)) ; native 14
(assert (< fresh_pf28_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf27_sum_bit3 0)) ; native 16
(assert (< fresh_pf27_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf26_sum_bit2 0)) ; native 18
(assert (< fresh_pf26_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf25_sum_bit1 0)) ; native 20
(assert (< fresh_pf25_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf24_sum_bit0 0)) ; native 22
(assert (< fresh_pf24_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf11_sum_bit11 0)) ; native 24
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf10_sum_bit10 0)) ; native 26
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf9_sum_bit9 0)) ; native 28
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf8_sum_bit8 0)) ; native 30
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf7_sum_bit7 0)) ; native 32
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf6_sum_bit6 0)) ; native 34
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf5_sum_bit5 0)) ; native 36
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf4_sum_bit4 0)) ; native 38
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf3_sum_bit3 0)) ; native 40
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf2_sum_bit2 0)) ; native 42
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf1_sum_bit1 0)) ; native 44
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf0_sum_bit0 0)) ; native 46
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_uint 0)) ; native 48
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_uint 0)) ; native 50
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_uint 0)) ; native 52
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_uint 0)) ; native 54
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf47_sum_bit23 0)) ; native 56
(assert (< fresh_pf47_sum_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf46_sum_bit22 0)) ; native 58
(assert (< fresh_pf46_sum_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf45_sum_bit21 0)) ; native 60
(assert (< fresh_pf45_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf44_sum_bit20 0)) ; native 62
(assert (< fresh_pf44_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf43_sum_bit19 0)) ; native 64
(assert (< fresh_pf43_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf42_sum_bit18 0)) ; native 66
(assert (< fresh_pf42_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf41_sum_bit17 0)) ; native 68
(assert (< fresh_pf41_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf40_sum_bit16 0)) ; native 70
(assert (< fresh_pf40_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf39_sum_bit15 0)) ; native 72
(assert (< fresh_pf39_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf38_sum_bit14 0)) ; native 74
(assert (< fresh_pf38_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf37_sum_bit13 0)) ; native 76
(assert (< fresh_pf37_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf36_sum_bit12 0)) ; native 78
(assert (< fresh_pf36_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf23_sum_bit23 0)) ; native 80
(assert (< fresh_pf23_sum_bit23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf22_sum_bit22 0)) ; native 82
(assert (< fresh_pf22_sum_bit22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf21_sum_bit21 0)) ; native 84
(assert (< fresh_pf21_sum_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf20_sum_bit20 0)) ; native 86
(assert (< fresh_pf20_sum_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf19_sum_bit19 0)) ; native 88
(assert (< fresh_pf19_sum_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf18_sum_bit18 0)) ; native 90
(assert (< fresh_pf18_sum_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf17_sum_bit17 0)) ; native 92
(assert (< fresh_pf17_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf16_sum_bit16 0)) ; native 94
(assert (< fresh_pf16_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= fresh_pf15_sum_bit15 0)) ; native 96
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= fresh_pf14_sum_bit14 0)) ; native 98
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= fresh_pf13_sum_bit13 0)) ; native 100
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= fresh_pf12_sum_bit12 0)) ; native 102
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert let229) ; native 104
(assert let227) ; native 105
(assert let225) ; native 106
(assert let223) ; native 107
(assert let221) ; native 108
(assert let219) ; native 109
(assert let217) ; native 110
(assert let215) ; native 111
(assert let213) ; native 112
(assert let211) ; native 113
(assert let209) ; native 114
(assert let207) ; native 115
(assert let205) ; native 116
(assert let203) ; native 117
(assert let201) ; native 118
(assert let199) ; native 119
(assert let197) ; native 120
(assert let195) ; native 121
(assert let193) ; native 122
(assert let191) ; native 123
(assert let189) ; native 124
(assert let187) ; native 125
(assert let185) ; native 126
(assert let183) ; native 127
(assert let181) ; native 128
(assert let153) ; native 129
(assert let151) ; native 130
(assert let149) ; native 131
(assert let147) ; native 132
(assert let145) ; native 133
(assert let143) ; native 134
(assert let141) ; native 135
(assert let139) ; native 136
(assert let137) ; native 137
(assert let135) ; native 138
(assert let133) ; native 139
(assert let131) ; native 140
(assert let129) ; native 141
(assert let127) ; native 142
(assert let125) ; native 143
(assert let123) ; native 144
(assert let121) ; native 145
(assert let119) ; native 146
(assert let117) ; native 147
(assert let115) ; native 148
(assert let113) ; native 149
(assert let111) ; native 150
(assert let109) ; native 151
(assert let107) ; native 152
(assert let105) ; native 153
(assert let65) ; native 154
(assert let62) ; native 155
(assert (not let59)) ; native 156
; algebraic part
(assert (eqmodP1 let228!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let226!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let224!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let222!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let220!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let218!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let216!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let214!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let212!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let210!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let208!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let206!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let204!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let202!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let200!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let198!p let172!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let196!p let170!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let194!p let168!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let192!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let190!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let188!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let186!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let184!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let182!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let180!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let152!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let150!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let148!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let146!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let144!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let142!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let140!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let138!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let136!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let134!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let132!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let130!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let128!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let126!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let124!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (eqmodP1 let122!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 144
(assert (eqmodP1 let120!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 145
(assert (eqmodP1 let118!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 146
(assert (eqmodP1 let116!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 147
(assert (eqmodP1 let114!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 148
(assert (eqmodP1 let112!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 149
(assert (eqmodP1 let110!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 150
(assert (eqmodP1 let108!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 151
(assert (eqmodP1 let106!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 152
(assert (eqmodP1 let104!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 153
(assert (eqmodP1 let64!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 154
(assert (eqmodP1 let61!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 155
(assert (not (eqmodP1 let58!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 156
(check-sat)
(exit)
