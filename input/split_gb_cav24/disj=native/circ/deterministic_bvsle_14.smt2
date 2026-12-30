; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvsle_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 60/60/60/60 disj 0/0/0/0 neg 1/1/1/1 other 172/0/172/0; selectors 0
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
(declare-fun fresh_pf29_cmp_bit14 () Int)
(declare-fun fresh_pf14_cmp_bit14 () Int)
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
(declare-fun fresh_pf28_cmp_bit13 () Int)
(declare-fun fresh_pf27_cmp_bit12 () Int)
(declare-fun fresh_pf26_cmp_bit11 () Int)
(declare-fun fresh_pf25_cmp_bit10 () Int)
(declare-fun fresh_pf24_cmp_bit9 () Int)
(declare-fun fresh_pf23_cmp_bit8 () Int)
(declare-fun fresh_pf22_cmp_bit7 () Int)
(declare-fun fresh_pf21_cmp_bit6 () Int)
(declare-fun fresh_pf20_cmp_bit5 () Int)
(declare-fun fresh_pf19_cmp_bit4 () Int)
(declare-fun fresh_pf18_cmp_bit3 () Int)
(declare-fun fresh_pf17_cmp_bit2 () Int)
(declare-fun fresh_pf16_cmp_bit1 () Int)
(declare-fun fresh_pf15_cmp_bit0 () Int)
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
(define-fun let0 () Int fresh_pf29_cmp_bit14)
(define-fun let1 () Int fresh_pf14_cmp_bit14)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int b_def_2_bit13)
(define-fun let4 () Int b_def_1_bit13)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int b_def_2_bit12)
(define-fun let7 () Int b_def_1_bit12)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int b_def_2_bit11)
(define-fun let10 () Int b_def_1_bit11)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Int b_def_2_bit10)
(define-fun let13 () Int b_def_1_bit10)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int b_def_2_bit9)
(define-fun let16 () Int b_def_1_bit9)
(define-fun let17 () Bool (= (mod (- let16 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int b_def_2_bit8)
(define-fun let19 () Int b_def_1_bit8)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int b_def_2_bit7)
(define-fun let22 () Int b_def_1_bit7)
(define-fun let23 () Bool (= (mod (- let22 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int b_def_2_bit6)
(define-fun let25 () Int b_def_1_bit6)
(define-fun let26 () Bool (= (mod (- let25 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int b_def_2_bit5)
(define-fun let28 () Int b_def_1_bit5)
(define-fun let29 () Bool (= (mod (- let28 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int b_def_2_bit4)
(define-fun let31 () Int b_def_1_bit4)
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int b_def_2_bit3)
(define-fun let34 () Int b_def_1_bit3)
(define-fun let35 () Bool (= (mod (- let34 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int b_def_2_bit2)
(define-fun let37 () Int b_def_1_bit2)
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int b_def_2_bit1)
(define-fun let40 () Int b_def_1_bit1)
(define-fun let41 () Bool (= (mod (- let40 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int b_def_2_bit0)
(define-fun let43 () Int b_def_1_bit0)
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Bool (and let44 let41 let38 let35 let32 let29 let26 let23 let20 let17 let14 let11 let8 let5))
(define-fun let46 () Int a_def_2_bit13)
(define-fun let47 () Int a_def_1_bit13)
(define-fun let48 () Bool (= (mod (- let47 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int a_def_2_bit12)
(define-fun let50 () Int a_def_1_bit12)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int a_def_2_bit11)
(define-fun let53 () Int a_def_1_bit11)
(define-fun let54 () Bool (= (mod (- let53 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int a_def_2_bit10)
(define-fun let56 () Int a_def_1_bit10)
(define-fun let57 () Bool (= (mod (- let56 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int a_def_2_bit9)
(define-fun let59 () Int a_def_1_bit9)
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int a_def_2_bit8)
(define-fun let62 () Int a_def_1_bit8)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int a_def_2_bit7)
(define-fun let65 () Int a_def_1_bit7)
(define-fun let66 () Bool (= (mod (- let65 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int a_def_2_bit6)
(define-fun let68 () Int a_def_1_bit6)
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int a_def_2_bit5)
(define-fun let71 () Int a_def_1_bit5)
(define-fun let72 () Bool (= (mod (- let71 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int a_def_2_bit4)
(define-fun let74 () Int a_def_1_bit4)
(define-fun let75 () Bool (= (mod (- let74 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int a_def_2_bit3)
(define-fun let77 () Int a_def_1_bit3)
(define-fun let78 () Bool (= (mod (- let77 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int a_def_2_bit2)
(define-fun let80 () Int a_def_1_bit2)
(define-fun let81 () Bool (= (mod (- let80 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int a_def_2_bit1)
(define-fun let83 () Int a_def_1_bit1)
(define-fun let84 () Bool (= (mod (- let83 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int a_def_2_bit0)
(define-fun let86 () Int a_def_1_bit0)
(define-fun let87 () Bool (= (mod (- let86 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (and let87 let84 let81 let78 let75 let72 let69 let66 let63 let60 let57 let54 let51 let48))
(define-fun let89 () Bool (and let88 let45))
(define-fun let90 () Int 16384)
(define-fun let91 () Int 52435875175126190479447740508185965837690552500527637822603658699938581176321)
(define-fun let92 () Int (* let46 let91))
(define-fun let93 () Int 4096)
(define-fun let94 () Int (* let49 let93))
(define-fun let95 () Int 2048)
(define-fun let96 () Int (* let52 let95))
(define-fun let97 () Int 1024)
(define-fun let98 () Int (* let55 let97))
(define-fun let99 () Int 512)
(define-fun let100 () Int (* let58 let99))
(define-fun let101 () Int 256)
(define-fun let102 () Int (* let61 let101))
(define-fun let103 () Int 128)
(define-fun let104 () Int (* let64 let103))
(define-fun let105 () Int 64)
(define-fun let106 () Int (* let67 let105))
(define-fun let107 () Int 32)
(define-fun let108 () Int (* let70 let107))
(define-fun let109 () Int 16)
(define-fun let110 () Int (* let73 let109))
(define-fun let111 () Int 8)
(define-fun let112 () Int (* let76 let111))
(define-fun let113 () Int 4)
(define-fun let114 () Int (* let79 let113))
(define-fun let115 () Int 2)
(define-fun let116 () Int (* let82 let115))
(define-fun let117 () Int (+ let85 let116 let114 let112 let110 let108 let106 let104 let102 let100 let98 let96 let94 let92))
(define-fun let118 () Int (- let117))
(define-fun let119 () Int (* let3 let91))
(define-fun let120 () Int (* let6 let93))
(define-fun let121 () Int (* let9 let95))
(define-fun let122 () Int (* let12 let97))
(define-fun let123 () Int (* let15 let99))
(define-fun let124 () Int (* let18 let101))
(define-fun let125 () Int (* let21 let103))
(define-fun let126 () Int (* let24 let105))
(define-fun let127 () Int (* let27 let107))
(define-fun let128 () Int (* let30 let109))
(define-fun let129 () Int (* let33 let111))
(define-fun let130 () Int (* let36 let113))
(define-fun let131 () Int (* let39 let115))
(define-fun let132 () Int (+ let42 let131 let130 let129 let128 let127 let126 let125 let124 let123 let122 let121 let120 let119))
(define-fun let133 () Int (+ let132 let118 let90))
(define-fun let134 () Int (* let0 let90))
(define-fun let135 () Int 8192)
(define-fun let136 () Int fresh_pf28_cmp_bit13)
(define-fun let137 () Int (* let136 let135))
(define-fun let138 () Int fresh_pf27_cmp_bit12)
(define-fun let139 () Int (* let138 let93))
(define-fun let140 () Int fresh_pf26_cmp_bit11)
(define-fun let141 () Int (* let140 let95))
(define-fun let142 () Int fresh_pf25_cmp_bit10)
(define-fun let143 () Int (* let142 let97))
(define-fun let144 () Int fresh_pf24_cmp_bit9)
(define-fun let145 () Int (* let144 let99))
(define-fun let146 () Int fresh_pf23_cmp_bit8)
(define-fun let147 () Int (* let146 let101))
(define-fun let148 () Int fresh_pf22_cmp_bit7)
(define-fun let149 () Int (* let148 let103))
(define-fun let150 () Int fresh_pf21_cmp_bit6)
(define-fun let151 () Int (* let150 let105))
(define-fun let152 () Int fresh_pf20_cmp_bit5)
(define-fun let153 () Int (* let152 let107))
(define-fun let154 () Int fresh_pf19_cmp_bit4)
(define-fun let155 () Int (* let154 let109))
(define-fun let156 () Int fresh_pf18_cmp_bit3)
(define-fun let157 () Int (* let156 let111))
(define-fun let158 () Int fresh_pf17_cmp_bit2)
(define-fun let159 () Int (* let158 let113))
(define-fun let160 () Int fresh_pf16_cmp_bit1)
(define-fun let161 () Int (* let160 let115))
(define-fun let162 () Int fresh_pf15_cmp_bit0)
(define-fun let163 () Int (+ let162 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137 let134))
(define-fun let164 () Bool (= (mod (- let163 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let0 let0))
(define-fun let166 () Bool (= (mod (- let165 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let136 let136))
(define-fun let168 () Bool (= (mod (- let167 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let138 let138))
(define-fun let170 () Bool (= (mod (- let169 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let140 let140))
(define-fun let172 () Bool (= (mod (- let171 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let142 let142))
(define-fun let174 () Bool (= (mod (- let173 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let144 let144))
(define-fun let176 () Bool (= (mod (- let175 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let146 let146))
(define-fun let178 () Bool (= (mod (- let177 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let148 let148))
(define-fun let180 () Bool (= (mod (- let179 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let150 let150))
(define-fun let182 () Bool (= (mod (- let181 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let152 let152))
(define-fun let184 () Bool (= (mod (- let183 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Int (* let154 let154))
(define-fun let186 () Bool (= (mod (- let185 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int (* let156 let156))
(define-fun let188 () Bool (= (mod (- let187 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (* let158 let158))
(define-fun let190 () Bool (= (mod (- let189 let158) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Int (* let160 let160))
(define-fun let192 () Bool (= (mod (- let191 let160) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Int (* let162 let162))
(define-fun let194 () Bool (= (mod (- let193 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (and let194 let192 let190 let188 let186 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164))
(define-fun let196 () Int (* let47 let91))
(define-fun let197 () Int (* let50 let93))
(define-fun let198 () Int (* let53 let95))
(define-fun let199 () Int (* let56 let97))
(define-fun let200 () Int (* let59 let99))
(define-fun let201 () Int (* let62 let101))
(define-fun let202 () Int (* let65 let103))
(define-fun let203 () Int (* let68 let105))
(define-fun let204 () Int (* let71 let107))
(define-fun let205 () Int (* let74 let109))
(define-fun let206 () Int (* let77 let111))
(define-fun let207 () Int (* let80 let113))
(define-fun let208 () Int (* let83 let115))
(define-fun let209 () Int (+ let86 let208 let207 let206 let205 let204 let203 let202 let201 let200 let199 let198 let197 let196))
(define-fun let210 () Int (- let209))
(define-fun let211 () Int (* let4 let91))
(define-fun let212 () Int (* let7 let93))
(define-fun let213 () Int (* let10 let95))
(define-fun let214 () Int (* let13 let97))
(define-fun let215 () Int (* let16 let99))
(define-fun let216 () Int (* let19 let101))
(define-fun let217 () Int (* let22 let103))
(define-fun let218 () Int (* let25 let105))
(define-fun let219 () Int (* let28 let107))
(define-fun let220 () Int (* let31 let109))
(define-fun let221 () Int (* let34 let111))
(define-fun let222 () Int (* let37 let113))
(define-fun let223 () Int (* let40 let115))
(define-fun let224 () Int (+ let43 let223 let222 let221 let220 let219 let218 let217 let216 let215 let214 let213 let212 let211))
(define-fun let225 () Int (+ let224 let210 let90))
(define-fun let226 () Int (* let1 let90))
(define-fun let227 () Int fresh_pf13_cmp_bit13)
(define-fun let228 () Int (* let227 let135))
(define-fun let229 () Int fresh_pf12_cmp_bit12)
(define-fun let230 () Int (* let229 let93))
(define-fun let231 () Int fresh_pf11_cmp_bit11)
(define-fun let232 () Int (* let231 let95))
(define-fun let233 () Int fresh_pf10_cmp_bit10)
(define-fun let234 () Int (* let233 let97))
(define-fun let235 () Int fresh_pf9_cmp_bit9)
(define-fun let236 () Int (* let235 let99))
(define-fun let237 () Int fresh_pf8_cmp_bit8)
(define-fun let238 () Int (* let237 let101))
(define-fun let239 () Int fresh_pf7_cmp_bit7)
(define-fun let240 () Int (* let239 let103))
(define-fun let241 () Int fresh_pf6_cmp_bit6)
(define-fun let242 () Int (* let241 let105))
(define-fun let243 () Int fresh_pf5_cmp_bit5)
(define-fun let244 () Int (* let243 let107))
(define-fun let245 () Int fresh_pf4_cmp_bit4)
(define-fun let246 () Int (* let245 let109))
(define-fun let247 () Int fresh_pf3_cmp_bit3)
(define-fun let248 () Int (* let247 let111))
(define-fun let249 () Int fresh_pf2_cmp_bit2)
(define-fun let250 () Int (* let249 let113))
(define-fun let251 () Int fresh_pf1_cmp_bit1)
(define-fun let252 () Int (* let251 let115))
(define-fun let253 () Int fresh_pf0_cmp_bit0)
(define-fun let254 () Int (+ let253 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234 let232 let230 let228 let226))
(define-fun let255 () Bool (= (mod (- let254 let225) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let256 () Int (* let1 let1))
(define-fun let257 () Bool (= (mod (- let256 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let258 () Int (* let227 let227))
(define-fun let259 () Bool (= (mod (- let258 let227) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let260 () Int (* let229 let229))
(define-fun let261 () Bool (= (mod (- let260 let229) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let262 () Int (* let231 let231))
(define-fun let263 () Bool (= (mod (- let262 let231) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let264 () Int (* let233 let233))
(define-fun let265 () Bool (= (mod (- let264 let233) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let266 () Int (* let235 let235))
(define-fun let267 () Bool (= (mod (- let266 let235) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let268 () Int (* let237 let237))
(define-fun let269 () Bool (= (mod (- let268 let237) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let270 () Int (* let239 let239))
(define-fun let271 () Bool (= (mod (- let270 let239) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let272 () Int (* let241 let241))
(define-fun let273 () Bool (= (mod (- let272 let241) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let274 () Int (* let243 let243))
(define-fun let275 () Bool (= (mod (- let274 let243) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let276 () Int (* let245 let245))
(define-fun let277 () Bool (= (mod (- let276 let245) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let278 () Int (* let247 let247))
(define-fun let279 () Bool (= (mod (- let278 let247) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let280 () Int (* let249 let249))
(define-fun let281 () Bool (= (mod (- let280 let249) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let282 () Int (* let251 let251))
(define-fun let283 () Bool (= (mod (- let282 let251) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let284 () Int (* let253 let253))
(define-fun let285 () Bool (= (mod (- let284 let253) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let286 () Bool (and let285 let283 let281 let279 let277 let275 let273 let271 let269 let267 let265 let263 let261 let259 let257 let255))
(define-fun let287 () Bool (and let286 let195 let89))
(define-fun let288 () Bool (=> let287 let2))
(define-fun let289 () Bool (not let288))
(define-fun let253!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let284!p () (Poly Int) (PMul let253!p let253!p))
(define-fun let251!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let282!p () (Poly Int) (PMul let251!p let251!p))
(define-fun let249!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let280!p () (Poly Int) (PMul let249!p let249!p))
(define-fun let247!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let278!p () (Poly Int) (PMul let247!p let247!p))
(define-fun let245!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let276!p () (Poly Int) (PMul let245!p let245!p))
(define-fun let243!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let274!p () (Poly Int) (PMul let243!p let243!p))
(define-fun let241!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let272!p () (Poly Int) (PMul let241!p let241!p))
(define-fun let239!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let270!p () (Poly Int) (PMul let239!p let239!p))
(define-fun let237!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let268!p () (Poly Int) (PMul let237!p let237!p))
(define-fun let235!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let266!p () (Poly Int) (PMul let235!p let235!p))
(define-fun let233!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let264!p () (Poly Int) (PMul let233!p let233!p))
(define-fun let231!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let262!p () (Poly Int) (PMul let231!p let231!p))
(define-fun let229!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let260!p () (Poly Int) (PMul let229!p let229!p))
(define-fun let227!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let258!p () (Poly Int) (PMul let227!p let227!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let256!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let115!p () (Poly Int) (PConst 2))
(define-fun let252!p () (Poly Int) (PMul let251!p let115!p))
(define-fun let113!p () (Poly Int) (PConst 4))
(define-fun let250!p () (Poly Int) (PMul let249!p let113!p))
(define-fun let111!p () (Poly Int) (PConst 8))
(define-fun let248!p () (Poly Int) (PMul let247!p let111!p))
(define-fun let109!p () (Poly Int) (PConst 16))
(define-fun let246!p () (Poly Int) (PMul let245!p let109!p))
(define-fun let107!p () (Poly Int) (PConst 32))
(define-fun let244!p () (Poly Int) (PMul let243!p let107!p))
(define-fun let105!p () (Poly Int) (PConst 64))
(define-fun let242!p () (Poly Int) (PMul let241!p let105!p))
(define-fun let103!p () (Poly Int) (PConst 128))
(define-fun let240!p () (Poly Int) (PMul let239!p let103!p))
(define-fun let101!p () (Poly Int) (PConst 256))
(define-fun let238!p () (Poly Int) (PMul let237!p let101!p))
(define-fun let99!p () (Poly Int) (PConst 512))
(define-fun let236!p () (Poly Int) (PMul let235!p let99!p))
(define-fun let97!p () (Poly Int) (PConst 1024))
(define-fun let234!p () (Poly Int) (PMul let233!p let97!p))
(define-fun let95!p () (Poly Int) (PConst 2048))
(define-fun let232!p () (Poly Int) (PMul let231!p let95!p))
(define-fun let93!p () (Poly Int) (PConst 4096))
(define-fun let230!p () (Poly Int) (PMul let229!p let93!p))
(define-fun let135!p () (Poly Int) (PConst 8192))
(define-fun let228!p () (Poly Int) (PMul let227!p let135!p))
(define-fun let90!p () (Poly Int) (PConst 16384))
(define-fun let226!p () (Poly Int) (PMul let1!p let90!p))
(define-fun let254!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let253!p let252!p) let250!p) let248!p) let246!p) let244!p) let242!p) let240!p) let238!p) let236!p) let234!p) let232!p) let230!p) let228!p) let226!p))
(define-fun let43!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let40!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let223!p () (Poly Int) (PMul let40!p let115!p))
(define-fun let37!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let222!p () (Poly Int) (PMul let37!p let113!p))
(define-fun let34!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let221!p () (Poly Int) (PMul let34!p let111!p))
(define-fun let31!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let220!p () (Poly Int) (PMul let31!p let109!p))
(define-fun let28!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let219!p () (Poly Int) (PMul let28!p let107!p))
(define-fun let25!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let218!p () (Poly Int) (PMul let25!p let105!p))
(define-fun let22!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let217!p () (Poly Int) (PMul let22!p let103!p))
(define-fun let19!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let216!p () (Poly Int) (PMul let19!p let101!p))
(define-fun let16!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let215!p () (Poly Int) (PMul let16!p let99!p))
(define-fun let13!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let214!p () (Poly Int) (PMul let13!p let97!p))
(define-fun let10!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let213!p () (Poly Int) (PMul let10!p let95!p))
(define-fun let7!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let212!p () (Poly Int) (PMul let7!p let93!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let91!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581176321))
(define-fun let211!p () (Poly Int) (PMul let4!p let91!p))
(define-fun let224!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let43!p let223!p) let222!p) let221!p) let220!p) let219!p) let218!p) let217!p) let216!p) let215!p) let214!p) let213!p) let212!p) let211!p))
(define-fun let86!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let83!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let208!p () (Poly Int) (PMul let83!p let115!p))
(define-fun let80!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let207!p () (Poly Int) (PMul let80!p let113!p))
(define-fun let77!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let206!p () (Poly Int) (PMul let77!p let111!p))
(define-fun let74!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let205!p () (Poly Int) (PMul let74!p let109!p))
(define-fun let71!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let204!p () (Poly Int) (PMul let71!p let107!p))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let203!p () (Poly Int) (PMul let68!p let105!p))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let202!p () (Poly Int) (PMul let65!p let103!p))
(define-fun let62!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let201!p () (Poly Int) (PMul let62!p let101!p))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let200!p () (Poly Int) (PMul let59!p let99!p))
(define-fun let56!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let199!p () (Poly Int) (PMul let56!p let97!p))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let198!p () (Poly Int) (PMul let53!p let95!p))
(define-fun let50!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let197!p () (Poly Int) (PMul let50!p let93!p))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let196!p () (Poly Int) (PMul let47!p let91!p))
(define-fun let209!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let86!p let208!p) let207!p) let206!p) let205!p) let204!p) let203!p) let202!p) let201!p) let200!p) let199!p) let198!p) let197!p) let196!p))
(define-fun let210!p () (Poly Int) (PNeg let209!p))
(define-fun let225!p () (Poly Int) (PAdd (PAdd let224!p let210!p) let90!p))
(define-fun let162!p () (Poly Int) (PConst fresh_pf15_cmp_bit0))
(define-fun let193!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let160!p () (Poly Int) (PConst fresh_pf16_cmp_bit1))
(define-fun let191!p () (Poly Int) (PMul let160!p let160!p))
(define-fun let158!p () (Poly Int) (PConst fresh_pf17_cmp_bit2))
(define-fun let189!p () (Poly Int) (PMul let158!p let158!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf18_cmp_bit3))
(define-fun let187!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf19_cmp_bit4))
(define-fun let185!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf20_cmp_bit5))
(define-fun let183!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf21_cmp_bit6))
(define-fun let181!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf22_cmp_bit7))
(define-fun let179!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf23_cmp_bit8))
(define-fun let177!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf24_cmp_bit9))
(define-fun let175!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf25_cmp_bit10))
(define-fun let173!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let140!p () (Poly Int) (PConst fresh_pf26_cmp_bit11))
(define-fun let171!p () (Poly Int) (PMul let140!p let140!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf27_cmp_bit12))
(define-fun let169!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf28_cmp_bit13))
(define-fun let167!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf29_cmp_bit14))
(define-fun let165!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let115!p))
(define-fun let159!p () (Poly Int) (PMul let158!p let113!p))
(define-fun let157!p () (Poly Int) (PMul let156!p let111!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let109!p))
(define-fun let153!p () (Poly Int) (PMul let152!p let107!p))
(define-fun let151!p () (Poly Int) (PMul let150!p let105!p))
(define-fun let149!p () (Poly Int) (PMul let148!p let103!p))
(define-fun let147!p () (Poly Int) (PMul let146!p let101!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let99!p))
(define-fun let143!p () (Poly Int) (PMul let142!p let97!p))
(define-fun let141!p () (Poly Int) (PMul let140!p let95!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let93!p))
(define-fun let137!p () (Poly Int) (PMul let136!p let135!p))
(define-fun let134!p () (Poly Int) (PMul let0!p let90!p))
(define-fun let163!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let162!p let161!p) let159!p) let157!p) let155!p) let153!p) let151!p) let149!p) let147!p) let145!p) let143!p) let141!p) let139!p) let137!p) let134!p))
(define-fun let42!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let39!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let131!p () (Poly Int) (PMul let39!p let115!p))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let130!p () (Poly Int) (PMul let36!p let113!p))
(define-fun let33!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let129!p () (Poly Int) (PMul let33!p let111!p))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let128!p () (Poly Int) (PMul let30!p let109!p))
(define-fun let27!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let127!p () (Poly Int) (PMul let27!p let107!p))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let126!p () (Poly Int) (PMul let24!p let105!p))
(define-fun let21!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let125!p () (Poly Int) (PMul let21!p let103!p))
(define-fun let18!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let124!p () (Poly Int) (PMul let18!p let101!p))
(define-fun let15!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let123!p () (Poly Int) (PMul let15!p let99!p))
(define-fun let12!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let122!p () (Poly Int) (PMul let12!p let97!p))
(define-fun let9!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let121!p () (Poly Int) (PMul let9!p let95!p))
(define-fun let6!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let120!p () (Poly Int) (PMul let6!p let93!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let119!p () (Poly Int) (PMul let3!p let91!p))
(define-fun let132!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let42!p let131!p) let130!p) let129!p) let128!p) let127!p) let126!p) let125!p) let124!p) let123!p) let122!p) let121!p) let120!p) let119!p))
(define-fun let85!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let116!p () (Poly Int) (PMul let82!p let115!p))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let114!p () (Poly Int) (PMul let79!p let113!p))
(define-fun let76!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let112!p () (Poly Int) (PMul let76!p let111!p))
(define-fun let73!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let110!p () (Poly Int) (PMul let73!p let109!p))
(define-fun let70!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let108!p () (Poly Int) (PMul let70!p let107!p))
(define-fun let67!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let106!p () (Poly Int) (PMul let67!p let105!p))
(define-fun let64!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let104!p () (Poly Int) (PMul let64!p let103!p))
(define-fun let61!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let102!p () (Poly Int) (PMul let61!p let101!p))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let100!p () (Poly Int) (PMul let58!p let99!p))
(define-fun let55!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let98!p () (Poly Int) (PMul let55!p let97!p))
(define-fun let52!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let96!p () (Poly Int) (PMul let52!p let95!p))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let94!p () (Poly Int) (PMul let49!p let93!p))
(define-fun let46!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let92!p () (Poly Int) (PMul let46!p let91!p))
(define-fun let117!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let85!p let116!p) let114!p) let112!p) let110!p) let108!p) let106!p) let104!p) let102!p) let100!p) let98!p) let96!p) let94!p) let92!p))
(define-fun let118!p () (Poly Int) (PNeg let117!p))
(define-fun let133!p () (Poly Int) (PAdd (PAdd let132!p let118!p) let90!p))
; native part
(assert (>= fresh_pf29_cmp_bit14 0)) ; native 0
(assert (< fresh_pf29_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 2
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit13 0)) ; native 4
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_bit13 0)) ; native 6
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit12 0)) ; native 8
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_1_bit12 0)) ; native 10
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit11 0)) ; native 12
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_1_bit11 0)) ; native 14
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit10 0)) ; native 16
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_1_bit10 0)) ; native 18
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit9 0)) ; native 20
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit9 0)) ; native 22
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit8 0)) ; native 24
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit8 0)) ; native 26
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit7 0)) ; native 28
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit7 0)) ; native 30
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit6 0)) ; native 32
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit6 0)) ; native 34
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit5 0)) ; native 36
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit5 0)) ; native 38
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_2_bit4 0)) ; native 40
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit4 0)) ; native 42
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_2_bit3 0)) ; native 44
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit3 0)) ; native 46
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_2_bit2 0)) ; native 48
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit2 0)) ; native 50
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_2_bit1 0)) ; native 52
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit1 0)) ; native 54
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_2_bit0 0)) ; native 56
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit0 0)) ; native 58
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_2_bit13 0)) ; native 60
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit13 0)) ; native 62
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_2_bit12 0)) ; native 64
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit12 0)) ; native 66
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_2_bit11 0)) ; native 68
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit11 0)) ; native 70
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_2_bit10 0)) ; native 72
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit10 0)) ; native 74
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_2_bit9 0)) ; native 76
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit9 0)) ; native 78
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_2_bit8 0)) ; native 80
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= a_def_1_bit8 0)) ; native 82
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_2_bit7 0)) ; native 84
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= a_def_1_bit7 0)) ; native 86
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_2_bit6 0)) ; native 88
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= a_def_1_bit6 0)) ; native 90
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_2_bit5 0)) ; native 92
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= a_def_1_bit5 0)) ; native 94
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_2_bit4 0)) ; native 96
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= a_def_1_bit4 0)) ; native 98
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_2_bit3 0)) ; native 100
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= a_def_1_bit3 0)) ; native 102
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_2_bit2 0)) ; native 104
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= a_def_1_bit2 0)) ; native 106
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_2_bit1 0)) ; native 108
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= a_def_1_bit1 0)) ; native 110
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert (>= a_def_2_bit0 0)) ; native 112
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 113
(assert (>= a_def_1_bit0 0)) ; native 114
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 115
(assert (>= fresh_pf28_cmp_bit13 0)) ; native 116
(assert (< fresh_pf28_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 117
(assert (>= fresh_pf27_cmp_bit12 0)) ; native 118
(assert (< fresh_pf27_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 119
(assert (>= fresh_pf26_cmp_bit11 0)) ; native 120
(assert (< fresh_pf26_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 121
(assert (>= fresh_pf25_cmp_bit10 0)) ; native 122
(assert (< fresh_pf25_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 123
(assert (>= fresh_pf24_cmp_bit9 0)) ; native 124
(assert (< fresh_pf24_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 125
(assert (>= fresh_pf23_cmp_bit8 0)) ; native 126
(assert (< fresh_pf23_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 127
(assert (>= fresh_pf22_cmp_bit7 0)) ; native 128
(assert (< fresh_pf22_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 129
(assert (>= fresh_pf21_cmp_bit6 0)) ; native 130
(assert (< fresh_pf21_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 131
(assert (>= fresh_pf20_cmp_bit5 0)) ; native 132
(assert (< fresh_pf20_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 133
(assert (>= fresh_pf19_cmp_bit4 0)) ; native 134
(assert (< fresh_pf19_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 135
(assert (>= fresh_pf18_cmp_bit3 0)) ; native 136
(assert (< fresh_pf18_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 137
(assert (>= fresh_pf17_cmp_bit2 0)) ; native 138
(assert (< fresh_pf17_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 139
(assert (>= fresh_pf16_cmp_bit1 0)) ; native 140
(assert (< fresh_pf16_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 141
(assert (>= fresh_pf15_cmp_bit0 0)) ; native 142
(assert (< fresh_pf15_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 143
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 144
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 145
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 146
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 147
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 148
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 149
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 150
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 151
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 152
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 153
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 154
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 155
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 156
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 157
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 158
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 159
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 160
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 161
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 162
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 163
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 164
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 165
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 166
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 167
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 168
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 169
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 170
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 171
(assert let285) ; native 172
(assert let283) ; native 173
(assert let281) ; native 174
(assert let279) ; native 175
(assert let277) ; native 176
(assert let275) ; native 177
(assert let273) ; native 178
(assert let271) ; native 179
(assert let269) ; native 180
(assert let267) ; native 181
(assert let265) ; native 182
(assert let263) ; native 183
(assert let261) ; native 184
(assert let259) ; native 185
(assert let257) ; native 186
(assert let255) ; native 187
(assert let194) ; native 188
(assert let192) ; native 189
(assert let190) ; native 190
(assert let188) ; native 191
(assert let186) ; native 192
(assert let184) ; native 193
(assert let182) ; native 194
(assert let180) ; native 195
(assert let178) ; native 196
(assert let176) ; native 197
(assert let174) ; native 198
(assert let172) ; native 199
(assert let170) ; native 200
(assert let168) ; native 201
(assert let166) ; native 202
(assert let164) ; native 203
(assert let87) ; native 204
(assert let84) ; native 205
(assert let81) ; native 206
(assert let78) ; native 207
(assert let75) ; native 208
(assert let72) ; native 209
(assert let69) ; native 210
(assert let66) ; native 211
(assert let63) ; native 212
(assert let60) ; native 213
(assert let57) ; native 214
(assert let54) ; native 215
(assert let51) ; native 216
(assert let48) ; native 217
(assert let44) ; native 218
(assert let41) ; native 219
(assert let38) ; native 220
(assert let35) ; native 221
(assert let32) ; native 222
(assert let29) ; native 223
(assert let26) ; native 224
(assert let23) ; native 225
(assert let20) ; native 226
(assert let17) ; native 227
(assert let14) ; native 228
(assert let11) ; native 229
(assert let8) ; native 230
(assert let5) ; native 231
(assert (not let2)) ; native 232
; algebraic part
(assert (eqmodP1 let284!p let253!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 172
(assert (eqmodP1 let282!p let251!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 173
(assert (eqmodP1 let280!p let249!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 174
(assert (eqmodP1 let278!p let247!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 175
(assert (eqmodP1 let276!p let245!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 176
(assert (eqmodP1 let274!p let243!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 177
(assert (eqmodP1 let272!p let241!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 178
(assert (eqmodP1 let270!p let239!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 179
(assert (eqmodP1 let268!p let237!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 180
(assert (eqmodP1 let266!p let235!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 181
(assert (eqmodP1 let264!p let233!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 182
(assert (eqmodP1 let262!p let231!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 183
(assert (eqmodP1 let260!p let229!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 184
(assert (eqmodP1 let258!p let227!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 185
(assert (eqmodP1 let256!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 186
(assert (eqmodP1 let254!p let225!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 187
(assert (eqmodP1 let193!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 188
(assert (eqmodP1 let191!p let160!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 189
(assert (eqmodP1 let189!p let158!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 190
(assert (eqmodP1 let187!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 191
(assert (eqmodP1 let185!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 192
(assert (eqmodP1 let183!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 193
(assert (eqmodP1 let181!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 194
(assert (eqmodP1 let179!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 195
(assert (eqmodP1 let177!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 196
(assert (eqmodP1 let175!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 197
(assert (eqmodP1 let173!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 198
(assert (eqmodP1 let171!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 199
(assert (eqmodP1 let169!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 200
(assert (eqmodP1 let167!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 201
(assert (eqmodP1 let165!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 202
(assert (eqmodP1 let163!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 203
(assert (eqmodP1 let86!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 204
(assert (eqmodP1 let83!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 205
(assert (eqmodP1 let80!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 206
(assert (eqmodP1 let77!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 207
(assert (eqmodP1 let74!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 208
(assert (eqmodP1 let71!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 209
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 210
(assert (eqmodP1 let65!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 211
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 212
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 213
(assert (eqmodP1 let56!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 214
(assert (eqmodP1 let53!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 215
(assert (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 216
(assert (eqmodP1 let47!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 217
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 218
(assert (eqmodP1 let40!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 219
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 220
(assert (eqmodP1 let34!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 221
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 222
(assert (eqmodP1 let28!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 223
(assert (eqmodP1 let25!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 224
(assert (eqmodP1 let22!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 225
(assert (eqmodP1 let19!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 226
(assert (eqmodP1 let16!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 227
(assert (eqmodP1 let13!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 228
(assert (eqmodP1 let10!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 229
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 230
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 231
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 232
(check-sat)
(exit)
