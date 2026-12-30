; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvuge_21.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 96/0/96/0; selectors 0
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
(declare-fun fresh_pf43_cmp_bit21 () Int)
(declare-fun fresh_pf21_cmp_bit21 () Int)
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
(declare-fun fresh_pf42_cmp_bit20 () Int)
(declare-fun fresh_pf41_cmp_bit19 () Int)
(declare-fun fresh_pf40_cmp_bit18 () Int)
(declare-fun fresh_pf39_cmp_bit17 () Int)
(declare-fun fresh_pf38_cmp_bit16 () Int)
(declare-fun fresh_pf37_cmp_bit15 () Int)
(declare-fun fresh_pf36_cmp_bit14 () Int)
(declare-fun fresh_pf35_cmp_bit13 () Int)
(declare-fun fresh_pf34_cmp_bit12 () Int)
(declare-fun fresh_pf33_cmp_bit11 () Int)
(declare-fun fresh_pf32_cmp_bit10 () Int)
(declare-fun fresh_pf31_cmp_bit9 () Int)
(declare-fun fresh_pf30_cmp_bit8 () Int)
(declare-fun fresh_pf29_cmp_bit7 () Int)
(declare-fun fresh_pf28_cmp_bit6 () Int)
(declare-fun fresh_pf27_cmp_bit5 () Int)
(declare-fun fresh_pf26_cmp_bit4 () Int)
(declare-fun fresh_pf25_cmp_bit3 () Int)
(declare-fun fresh_pf24_cmp_bit2 () Int)
(declare-fun fresh_pf23_cmp_bit1 () Int)
(declare-fun fresh_pf22_cmp_bit0 () Int)
(declare-fun fresh_pf20_cmp_bit20 () Int)
(declare-fun fresh_pf19_cmp_bit19 () Int)
(declare-fun fresh_pf18_cmp_bit18 () Int)
(declare-fun fresh_pf17_cmp_bit17 () Int)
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
(define-fun let0 () Int fresh_pf43_cmp_bit21)
(define-fun let1 () Int fresh_pf21_cmp_bit21)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 2097152)
(define-fun let11 () Int (- let3))
(define-fun let12 () Int (+ let6 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 1048576)
(define-fun let15 () Int fresh_pf42_cmp_bit20)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 524288)
(define-fun let18 () Int fresh_pf41_cmp_bit19)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 262144)
(define-fun let21 () Int fresh_pf40_cmp_bit18)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 131072)
(define-fun let24 () Int fresh_pf39_cmp_bit17)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 65536)
(define-fun let27 () Int fresh_pf38_cmp_bit16)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 32768)
(define-fun let30 () Int fresh_pf37_cmp_bit15)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 16384)
(define-fun let33 () Int fresh_pf36_cmp_bit14)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 8192)
(define-fun let36 () Int fresh_pf35_cmp_bit13)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 4096)
(define-fun let39 () Int fresh_pf34_cmp_bit12)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 2048)
(define-fun let42 () Int fresh_pf33_cmp_bit11)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 1024)
(define-fun let45 () Int fresh_pf32_cmp_bit10)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int 512)
(define-fun let48 () Int fresh_pf31_cmp_bit9)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int 256)
(define-fun let51 () Int fresh_pf30_cmp_bit8)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Int 128)
(define-fun let54 () Int fresh_pf29_cmp_bit7)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 64)
(define-fun let57 () Int fresh_pf28_cmp_bit6)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 32)
(define-fun let60 () Int fresh_pf27_cmp_bit5)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int 16)
(define-fun let63 () Int fresh_pf26_cmp_bit4)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Int 8)
(define-fun let66 () Int fresh_pf25_cmp_bit3)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Int 4)
(define-fun let69 () Int fresh_pf24_cmp_bit2)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 2)
(define-fun let72 () Int fresh_pf23_cmp_bit1)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int fresh_pf22_cmp_bit0)
(define-fun let75 () Int (+ let74 let73 let70 let67 let64 let61 let58 let55 let52 let49 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let76 () Bool (= (mod (- let75 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let0 let0))
(define-fun let78 () Bool (= (mod (- let77 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let15 let15))
(define-fun let80 () Bool (= (mod (- let79 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let18 let18))
(define-fun let82 () Bool (= (mod (- let81 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let21 let21))
(define-fun let84 () Bool (= (mod (- let83 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let24 let24))
(define-fun let86 () Bool (= (mod (- let85 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let27 let27))
(define-fun let88 () Bool (= (mod (- let87 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let30 let30))
(define-fun let90 () Bool (= (mod (- let89 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let33 let33))
(define-fun let92 () Bool (= (mod (- let91 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let36 let36))
(define-fun let94 () Bool (= (mod (- let93 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let39 let39))
(define-fun let96 () Bool (= (mod (- let95 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let42 let42))
(define-fun let98 () Bool (= (mod (- let97 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let45 let45))
(define-fun let100 () Bool (= (mod (- let99 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let48 let48))
(define-fun let102 () Bool (= (mod (- let101 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let51 let51))
(define-fun let104 () Bool (= (mod (- let103 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let54 let54))
(define-fun let106 () Bool (= (mod (- let105 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let57 let57))
(define-fun let108 () Bool (= (mod (- let107 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let60 let60))
(define-fun let110 () Bool (= (mod (- let109 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let63 let63))
(define-fun let112 () Bool (= (mod (- let111 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let66 let66))
(define-fun let114 () Bool (= (mod (- let113 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let69 let69))
(define-fun let116 () Bool (= (mod (- let115 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let72 let72))
(define-fun let118 () Bool (= (mod (- let117 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let74 let74))
(define-fun let120 () Bool (= (mod (- let119 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (and let120 let118 let116 let114 let112 let110 let108 let106 let104 let102 let100 let98 let96 let94 let92 let90 let88 let86 let84 let82 let80 let78 let76))
(define-fun let122 () Int (- let4))
(define-fun let123 () Int (+ let7 let122 let10))
(define-fun let124 () Int (* let1 let10))
(define-fun let125 () Int fresh_pf20_cmp_bit20)
(define-fun let126 () Int (* let125 let14))
(define-fun let127 () Int fresh_pf19_cmp_bit19)
(define-fun let128 () Int (* let127 let17))
(define-fun let129 () Int fresh_pf18_cmp_bit18)
(define-fun let130 () Int (* let129 let20))
(define-fun let131 () Int fresh_pf17_cmp_bit17)
(define-fun let132 () Int (* let131 let23))
(define-fun let133 () Int fresh_pf16_cmp_bit16)
(define-fun let134 () Int (* let133 let26))
(define-fun let135 () Int fresh_pf15_cmp_bit15)
(define-fun let136 () Int (* let135 let29))
(define-fun let137 () Int fresh_pf14_cmp_bit14)
(define-fun let138 () Int (* let137 let32))
(define-fun let139 () Int fresh_pf13_cmp_bit13)
(define-fun let140 () Int (* let139 let35))
(define-fun let141 () Int fresh_pf12_cmp_bit12)
(define-fun let142 () Int (* let141 let38))
(define-fun let143 () Int fresh_pf11_cmp_bit11)
(define-fun let144 () Int (* let143 let41))
(define-fun let145 () Int fresh_pf10_cmp_bit10)
(define-fun let146 () Int (* let145 let44))
(define-fun let147 () Int fresh_pf9_cmp_bit9)
(define-fun let148 () Int (* let147 let47))
(define-fun let149 () Int fresh_pf8_cmp_bit8)
(define-fun let150 () Int (* let149 let50))
(define-fun let151 () Int fresh_pf7_cmp_bit7)
(define-fun let152 () Int (* let151 let53))
(define-fun let153 () Int fresh_pf6_cmp_bit6)
(define-fun let154 () Int (* let153 let56))
(define-fun let155 () Int fresh_pf5_cmp_bit5)
(define-fun let156 () Int (* let155 let59))
(define-fun let157 () Int fresh_pf4_cmp_bit4)
(define-fun let158 () Int (* let157 let62))
(define-fun let159 () Int fresh_pf3_cmp_bit3)
(define-fun let160 () Int (* let159 let65))
(define-fun let161 () Int fresh_pf2_cmp_bit2)
(define-fun let162 () Int (* let161 let68))
(define-fun let163 () Int fresh_pf1_cmp_bit1)
(define-fun let164 () Int (* let163 let71))
(define-fun let165 () Int fresh_pf0_cmp_bit0)
(define-fun let166 () Int (+ let165 let164 let162 let160 let158 let156 let154 let152 let150 let148 let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124))
(define-fun let167 () Bool (= (mod (- let166 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let1 let1))
(define-fun let169 () Bool (= (mod (- let168 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let125 let125))
(define-fun let171 () Bool (= (mod (- let170 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let127 let127))
(define-fun let173 () Bool (= (mod (- let172 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let129 let129))
(define-fun let175 () Bool (= (mod (- let174 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let131 let131))
(define-fun let177 () Bool (= (mod (- let176 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let133 let133))
(define-fun let179 () Bool (= (mod (- let178 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let135 let135))
(define-fun let181 () Bool (= (mod (- let180 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let137 let137))
(define-fun let183 () Bool (= (mod (- let182 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let139 let139))
(define-fun let185 () Bool (= (mod (- let184 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let141 let141))
(define-fun let187 () Bool (= (mod (- let186 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let143 let143))
(define-fun let189 () Bool (= (mod (- let188 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let145 let145))
(define-fun let191 () Bool (= (mod (- let190 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let147 let147))
(define-fun let193 () Bool (= (mod (- let192 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let149 let149))
(define-fun let195 () Bool (= (mod (- let194 let149) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let151 let151))
(define-fun let197 () Bool (= (mod (- let196 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let153 let153))
(define-fun let199 () Bool (= (mod (- let198 let153) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let155 let155))
(define-fun let201 () Bool (= (mod (- let200 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let157 let157))
(define-fun let203 () Bool (= (mod (- let202 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let159 let159))
(define-fun let205 () Bool (= (mod (- let204 let159) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let161 let161))
(define-fun let207 () Bool (= (mod (- let206 let161) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let163 let163))
(define-fun let209 () Bool (= (mod (- let208 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let165 let165))
(define-fun let211 () Bool (= (mod (- let210 let165) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Bool (and let211 let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167))
(define-fun let213 () Bool (and let212 let121 let9))
(define-fun let214 () Bool (=> let213 let2))
(define-fun let215 () Bool (not let214))
(define-fun let165!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let210!p () (Poly Int) (PMul let165!p let165!p))
(define-fun let163!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let208!p () (Poly Int) (PMul let163!p let163!p))
(define-fun let161!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let206!p () (Poly Int) (PMul let161!p let161!p))
(define-fun let159!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let204!p () (Poly Int) (PMul let159!p let159!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let202!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let200!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let153!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let198!p () (Poly Int) (PMul let153!p let153!p))
(define-fun let151!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let196!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let149!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let194!p () (Poly Int) (PMul let149!p let149!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let192!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let190!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let188!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let186!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let184!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let137!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let182!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let180!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let178!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let176!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf18_cmp_bit18))
(define-fun let174!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf19_cmp_bit19))
(define-fun let172!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf20_cmp_bit20))
(define-fun let170!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf21_cmp_bit21))
(define-fun let168!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let71!p () (Poly Int) (PConst 2))
(define-fun let164!p () (Poly Int) (PMul let163!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 4))
(define-fun let162!p () (Poly Int) (PMul let161!p let68!p))
(define-fun let65!p () (Poly Int) (PConst 8))
(define-fun let160!p () (Poly Int) (PMul let159!p let65!p))
(define-fun let62!p () (Poly Int) (PConst 16))
(define-fun let158!p () (Poly Int) (PMul let157!p let62!p))
(define-fun let59!p () (Poly Int) (PConst 32))
(define-fun let156!p () (Poly Int) (PMul let155!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 64))
(define-fun let154!p () (Poly Int) (PMul let153!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 128))
(define-fun let152!p () (Poly Int) (PMul let151!p let53!p))
(define-fun let50!p () (Poly Int) (PConst 256))
(define-fun let150!p () (Poly Int) (PMul let149!p let50!p))
(define-fun let47!p () (Poly Int) (PConst 512))
(define-fun let148!p () (Poly Int) (PMul let147!p let47!p))
(define-fun let44!p () (Poly Int) (PConst 1024))
(define-fun let146!p () (Poly Int) (PMul let145!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 2048))
(define-fun let144!p () (Poly Int) (PMul let143!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 4096))
(define-fun let142!p () (Poly Int) (PMul let141!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 8192))
(define-fun let140!p () (Poly Int) (PMul let139!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 16384))
(define-fun let138!p () (Poly Int) (PMul let137!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 32768))
(define-fun let136!p () (Poly Int) (PMul let135!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 65536))
(define-fun let134!p () (Poly Int) (PMul let133!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 131072))
(define-fun let132!p () (Poly Int) (PMul let131!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 262144))
(define-fun let130!p () (Poly Int) (PMul let129!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 524288))
(define-fun let128!p () (Poly Int) (PMul let127!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 1048576))
(define-fun let126!p () (Poly Int) (PMul let125!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 2097152))
(define-fun let124!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let165!p let164!p) let162!p) let160!p) let158!p) let156!p) let154!p) let152!p) let150!p) let148!p) let146!p) let144!p) let142!p) let140!p) let138!p) let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let124!p))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let122!p () (Poly Int) (PNeg let4!p))
(define-fun let123!p () (Poly Int) (PAdd (PAdd let7!p let122!p) let10!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf22_cmp_bit0))
(define-fun let119!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf23_cmp_bit1))
(define-fun let117!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf24_cmp_bit2))
(define-fun let115!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf25_cmp_bit3))
(define-fun let113!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf26_cmp_bit4))
(define-fun let111!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf27_cmp_bit5))
(define-fun let109!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf28_cmp_bit6))
(define-fun let107!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf29_cmp_bit7))
(define-fun let105!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf30_cmp_bit8))
(define-fun let103!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf31_cmp_bit9))
(define-fun let101!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf32_cmp_bit10))
(define-fun let99!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf33_cmp_bit11))
(define-fun let97!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf34_cmp_bit12))
(define-fun let95!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf35_cmp_bit13))
(define-fun let93!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf36_cmp_bit14))
(define-fun let91!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf37_cmp_bit15))
(define-fun let89!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf38_cmp_bit16))
(define-fun let87!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf39_cmp_bit17))
(define-fun let85!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf40_cmp_bit18))
(define-fun let83!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf41_cmp_bit19))
(define-fun let81!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf42_cmp_bit20))
(define-fun let79!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf43_cmp_bit21))
(define-fun let77!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let65!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let59!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let56!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let50!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let47!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let44!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let35!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let13!p () (Poly Int) (PMul let0!p let10!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let74!p let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p) let52!p) let49!p) let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let3!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let6!p let11!p) let10!p))
; native part
(assert (>= fresh_pf43_cmp_bit21 0)) ; native 0
(assert (< fresh_pf43_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf21_cmp_bit21 0)) ; native 2
(assert (< fresh_pf21_cmp_bit21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf42_cmp_bit20 0)) ; native 12
(assert (< fresh_pf42_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf41_cmp_bit19 0)) ; native 14
(assert (< fresh_pf41_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf40_cmp_bit18 0)) ; native 16
(assert (< fresh_pf40_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf39_cmp_bit17 0)) ; native 18
(assert (< fresh_pf39_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf38_cmp_bit16 0)) ; native 20
(assert (< fresh_pf38_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf37_cmp_bit15 0)) ; native 22
(assert (< fresh_pf37_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf36_cmp_bit14 0)) ; native 24
(assert (< fresh_pf36_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf35_cmp_bit13 0)) ; native 26
(assert (< fresh_pf35_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf34_cmp_bit12 0)) ; native 28
(assert (< fresh_pf34_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf33_cmp_bit11 0)) ; native 30
(assert (< fresh_pf33_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf32_cmp_bit10 0)) ; native 32
(assert (< fresh_pf32_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf31_cmp_bit9 0)) ; native 34
(assert (< fresh_pf31_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf30_cmp_bit8 0)) ; native 36
(assert (< fresh_pf30_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf29_cmp_bit7 0)) ; native 38
(assert (< fresh_pf29_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf28_cmp_bit6 0)) ; native 40
(assert (< fresh_pf28_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf27_cmp_bit5 0)) ; native 42
(assert (< fresh_pf27_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf26_cmp_bit4 0)) ; native 44
(assert (< fresh_pf26_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf25_cmp_bit3 0)) ; native 46
(assert (< fresh_pf25_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf24_cmp_bit2 0)) ; native 48
(assert (< fresh_pf24_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf23_cmp_bit1 0)) ; native 50
(assert (< fresh_pf23_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf22_cmp_bit0 0)) ; native 52
(assert (< fresh_pf22_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf20_cmp_bit20 0)) ; native 54
(assert (< fresh_pf20_cmp_bit20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf19_cmp_bit19 0)) ; native 56
(assert (< fresh_pf19_cmp_bit19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf18_cmp_bit18 0)) ; native 58
(assert (< fresh_pf18_cmp_bit18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 60
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 62
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 64
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 66
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 68
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 70
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 72
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 74
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 76
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 78
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 80
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 82
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 84
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 86
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 88
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 90
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 92
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 94
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert let211) ; native 96
(assert let209) ; native 97
(assert let207) ; native 98
(assert let205) ; native 99
(assert let203) ; native 100
(assert let201) ; native 101
(assert let199) ; native 102
(assert let197) ; native 103
(assert let195) ; native 104
(assert let193) ; native 105
(assert let191) ; native 106
(assert let189) ; native 107
(assert let187) ; native 108
(assert let185) ; native 109
(assert let183) ; native 110
(assert let181) ; native 111
(assert let179) ; native 112
(assert let177) ; native 113
(assert let175) ; native 114
(assert let173) ; native 115
(assert let171) ; native 116
(assert let169) ; native 117
(assert let167) ; native 118
(assert let120) ; native 119
(assert let118) ; native 120
(assert let116) ; native 121
(assert let114) ; native 122
(assert let112) ; native 123
(assert let110) ; native 124
(assert let108) ; native 125
(assert let106) ; native 126
(assert let104) ; native 127
(assert let102) ; native 128
(assert let100) ; native 129
(assert let98) ; native 130
(assert let96) ; native 131
(assert let94) ; native 132
(assert let92) ; native 133
(assert let90) ; native 134
(assert let88) ; native 135
(assert let86) ; native 136
(assert let84) ; native 137
(assert let82) ; native 138
(assert let80) ; native 139
(assert let78) ; native 140
(assert let76) ; native 141
(assert let8) ; native 142
(assert let5) ; native 143
(assert (not let2)) ; native 144
; algebraic part
(assert (eqmodP1 let210!p let165!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let208!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let206!p let161!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let204!p let159!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let202!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let200!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let198!p let153!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let196!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let194!p let149!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let192!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let190!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let188!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let186!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let184!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let182!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let180!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let178!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let176!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let174!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let172!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let170!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let168!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let166!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let119!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let117!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let115!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let113!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let111!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let109!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let107!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let105!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let103!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let101!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let99!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let97!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let95!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let93!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let91!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let89!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let87!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let85!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let83!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let81!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let79!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let77!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let75!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 142
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 143
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 144
(check-sat)
(exit)
