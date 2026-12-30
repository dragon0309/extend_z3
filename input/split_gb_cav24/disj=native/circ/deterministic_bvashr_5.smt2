; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvashr_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 36/36/36/36 disj 0/0/0/0 neg 1/1/1/1 other 88/0/88/0; selectors 0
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
(declare-fun fresh_pf12_shift_bit0 () Int)
(declare-fun fresh_pf13_shift_bit1 () Int)
(declare-fun fresh_pf14_shift_bit2 () Int)
(declare-fun fresh_pf15_shift_bit3 () Int)
(declare-fun fresh_pf16_shift_bit4 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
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
(declare-fun fresh_pf23_shift_bit11 () Int)
(declare-fun fresh_pf22_shift_bit10 () Int)
(declare-fun fresh_pf21_shift_bit9 () Int)
(declare-fun fresh_pf20_shift_bit8 () Int)
(declare-fun fresh_pf19_shift_bit7 () Int)
(declare-fun fresh_pf18_shift_bit6 () Int)
(declare-fun fresh_pf17_shift_bit5 () Int)
(declare-fun fresh_pf11_shift_bit11 () Int)
(declare-fun fresh_pf10_shift_bit10 () Int)
(declare-fun fresh_pf9_shift_bit9 () Int)
(declare-fun fresh_pf8_shift_bit8 () Int)
(declare-fun fresh_pf7_shift_bit7 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int fresh_pf12_shift_bit0)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf13_shift_bit1)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf14_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf15_shift_bit3)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf16_shift_bit4)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf0_shift_bit0)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf1_shift_bit1)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf2_shift_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf3_shift_bit3)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf4_shift_bit4)
(define-fun let23 () Int (+ let22 let21 let19 let17 let15))
(define-fun let24 () Bool (= (mod (- let23 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int b_def_2_bit4)
(define-fun let26 () Int b_def_1_bit4)
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int b_def_2_bit3)
(define-fun let29 () Int b_def_1_bit3)
(define-fun let30 () Bool (= (mod (- let29 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int b_def_2_bit2)
(define-fun let32 () Int b_def_1_bit2)
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int b_def_2_bit1)
(define-fun let35 () Int b_def_1_bit1)
(define-fun let36 () Bool (= (mod (- let35 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int b_def_2_bit0)
(define-fun let38 () Int b_def_1_bit0)
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Bool (and let39 let36 let33 let30 let27))
(define-fun let41 () Int a_def_2_bit4)
(define-fun let42 () Int a_def_1_bit4)
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int a_def_2_bit3)
(define-fun let45 () Int a_def_1_bit3)
(define-fun let46 () Bool (= (mod (- let45 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int a_def_2_bit2)
(define-fun let48 () Int a_def_1_bit2)
(define-fun let49 () Bool (= (mod (- let48 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int a_def_2_bit1)
(define-fun let51 () Int a_def_1_bit1)
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int a_def_2_bit0)
(define-fun let54 () Int a_def_1_bit0)
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let52 let49 let46 let43))
(define-fun let57 () Bool (and let56 let40))
(define-fun let58 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let59 () Int (- let41))
(define-fun let60 () Int (* let41 let9))
(define-fun let61 () Int (+ let60 let59))
(define-fun let62 () Int (* let37 let61))
(define-fun let63 () Int (+ let62 let41))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (* let63 let6))
(define-fun let66 () Int (+ let65 let64))
(define-fun let67 () Int (* let34 let66))
(define-fun let68 () Int (+ let67 let63))
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (* let68 let0))
(define-fun let71 () Int (+ let70 let69))
(define-fun let72 () Int (* let31 let71))
(define-fun let73 () Int (+ let72 let68))
(define-fun let74 () Int (+ let73 let58))
(define-fun let75 () Int (* let41 let74))
(define-fun let76 () Int (* let53 let0))
(define-fun let77 () Int (* let50 let3))
(define-fun let78 () Int (* let47 let6))
(define-fun let79 () Int (* let44 let9))
(define-fun let80 () Int (+ let41 let79 let78 let77 let76))
(define-fun let81 () Int (- let80))
(define-fun let82 () Int (* let80 let9))
(define-fun let83 () Int (+ let82 let81))
(define-fun let84 () Int (* let37 let83))
(define-fun let85 () Int (+ let84 let80))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (* let85 let6))
(define-fun let88 () Int (+ let87 let86))
(define-fun let89 () Int (* let34 let88))
(define-fun let90 () Int (+ let89 let85))
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (* let90 let0))
(define-fun let93 () Int (+ let92 let91))
(define-fun let94 () Int (* let31 let93))
(define-fun let95 () Int (+ let94 let90))
(define-fun let96 () Int (+ let95 let75))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int 31)
(define-fun let99 () Int (* let41 let98))
(define-fun let100 () Int (+ let99 let97))
(define-fun let101 () Int 1)
(define-fun let102 () Int (- let25))
(define-fun let103 () Int (+ let102 let101))
(define-fun let104 () Int (- let28))
(define-fun let105 () Int (+ let104 let101))
(define-fun let106 () Int (* let105 let103))
(define-fun let107 () Int (- let106))
(define-fun let108 () Int (+ let107 let101))
(define-fun let109 () Int (* let108 let100))
(define-fun let110 () Int (+ let109 let96))
(define-fun let111 () Int 2048)
(define-fun let112 () Int fresh_pf23_shift_bit11)
(define-fun let113 () Int (* let112 let111))
(define-fun let114 () Int 1024)
(define-fun let115 () Int fresh_pf22_shift_bit10)
(define-fun let116 () Int (* let115 let114))
(define-fun let117 () Int 512)
(define-fun let118 () Int fresh_pf21_shift_bit9)
(define-fun let119 () Int (* let118 let117))
(define-fun let120 () Int 256)
(define-fun let121 () Int fresh_pf20_shift_bit8)
(define-fun let122 () Int (* let121 let120))
(define-fun let123 () Int 128)
(define-fun let124 () Int fresh_pf19_shift_bit7)
(define-fun let125 () Int (* let124 let123))
(define-fun let126 () Int 64)
(define-fun let127 () Int fresh_pf18_shift_bit6)
(define-fun let128 () Int (* let127 let126))
(define-fun let129 () Int 32)
(define-fun let130 () Int fresh_pf17_shift_bit5)
(define-fun let131 () Int (* let130 let129))
(define-fun let132 () Int (* let12 let0))
(define-fun let133 () Int (* let10 let3))
(define-fun let134 () Int (* let4 let9))
(define-fun let135 () Int (+ let1 let134 let8 let133 let132 let131 let128 let125 let122 let119 let116 let113))
(define-fun let136 () Bool (= (mod (- let135 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let112 let112))
(define-fun let138 () Bool (= (mod (- let137 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let115 let115))
(define-fun let140 () Bool (= (mod (- let139 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let118 let118))
(define-fun let142 () Bool (= (mod (- let141 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let121 let121))
(define-fun let144 () Bool (= (mod (- let143 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let124 let124))
(define-fun let146 () Bool (= (mod (- let145 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let127 let127))
(define-fun let148 () Bool (= (mod (- let147 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let130 let130))
(define-fun let150 () Bool (= (mod (- let149 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let12 let12))
(define-fun let152 () Bool (= (mod (- let151 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let10 let10))
(define-fun let154 () Bool (= (mod (- let153 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let7 let7))
(define-fun let156 () Bool (= (mod (- let155 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let4 let4))
(define-fun let158 () Bool (= (mod (- let157 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let1 let1))
(define-fun let160 () Bool (= (mod (- let159 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Bool (and let160 let158 let156 let154 let152 let150 let148 let146 let144 let142 let140 let138 let136))
(define-fun let162 () Int (- let42))
(define-fun let163 () Int (* let42 let9))
(define-fun let164 () Int (+ let163 let162))
(define-fun let165 () Int (* let38 let164))
(define-fun let166 () Int (+ let165 let42))
(define-fun let167 () Int (- let166))
(define-fun let168 () Int (* let166 let6))
(define-fun let169 () Int (+ let168 let167))
(define-fun let170 () Int (* let35 let169))
(define-fun let171 () Int (+ let170 let166))
(define-fun let172 () Int (- let171))
(define-fun let173 () Int (* let171 let0))
(define-fun let174 () Int (+ let173 let172))
(define-fun let175 () Int (* let32 let174))
(define-fun let176 () Int (+ let175 let171))
(define-fun let177 () Int (+ let176 let58))
(define-fun let178 () Int (* let42 let177))
(define-fun let179 () Int (* let54 let0))
(define-fun let180 () Int (* let51 let3))
(define-fun let181 () Int (* let48 let6))
(define-fun let182 () Int (* let45 let9))
(define-fun let183 () Int (+ let42 let182 let181 let180 let179))
(define-fun let184 () Int (- let183))
(define-fun let185 () Int (* let183 let9))
(define-fun let186 () Int (+ let185 let184))
(define-fun let187 () Int (* let38 let186))
(define-fun let188 () Int (+ let187 let183))
(define-fun let189 () Int (- let188))
(define-fun let190 () Int (* let188 let6))
(define-fun let191 () Int (+ let190 let189))
(define-fun let192 () Int (* let35 let191))
(define-fun let193 () Int (+ let192 let188))
(define-fun let194 () Int (- let193))
(define-fun let195 () Int (* let193 let0))
(define-fun let196 () Int (+ let195 let194))
(define-fun let197 () Int (* let32 let196))
(define-fun let198 () Int (+ let197 let193))
(define-fun let199 () Int (+ let198 let178))
(define-fun let200 () Int (- let199))
(define-fun let201 () Int (* let42 let98))
(define-fun let202 () Int (+ let201 let200))
(define-fun let203 () Int (- let26))
(define-fun let204 () Int (+ let203 let101))
(define-fun let205 () Int (- let29))
(define-fun let206 () Int (+ let205 let101))
(define-fun let207 () Int (* let206 let204))
(define-fun let208 () Int (- let207))
(define-fun let209 () Int (+ let208 let101))
(define-fun let210 () Int (* let209 let202))
(define-fun let211 () Int (+ let210 let199))
(define-fun let212 () Int fresh_pf11_shift_bit11)
(define-fun let213 () Int (* let212 let111))
(define-fun let214 () Int fresh_pf10_shift_bit10)
(define-fun let215 () Int (* let214 let114))
(define-fun let216 () Int fresh_pf9_shift_bit9)
(define-fun let217 () Int (* let216 let117))
(define-fun let218 () Int fresh_pf8_shift_bit8)
(define-fun let219 () Int (* let218 let120))
(define-fun let220 () Int fresh_pf7_shift_bit7)
(define-fun let221 () Int (* let220 let123))
(define-fun let222 () Int fresh_pf6_shift_bit6)
(define-fun let223 () Int (* let222 let126))
(define-fun let224 () Int fresh_pf5_shift_bit5)
(define-fun let225 () Int (* let224 let129))
(define-fun let226 () Int (* let22 let0))
(define-fun let227 () Int (* let20 let3))
(define-fun let228 () Int (* let16 let9))
(define-fun let229 () Int (+ let14 let228 let19 let227 let226 let225 let223 let221 let219 let217 let215 let213))
(define-fun let230 () Bool (= (mod (- let229 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let212 let212))
(define-fun let232 () Bool (= (mod (- let231 let212) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let214 let214))
(define-fun let234 () Bool (= (mod (- let233 let214) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let216 let216))
(define-fun let236 () Bool (= (mod (- let235 let216) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let218 let218))
(define-fun let238 () Bool (= (mod (- let237 let218) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let220 let220))
(define-fun let240 () Bool (= (mod (- let239 let220) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Int (* let222 let222))
(define-fun let242 () Bool (= (mod (- let241 let222) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let243 () Int (* let224 let224))
(define-fun let244 () Bool (= (mod (- let243 let224) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let245 () Int (* let22 let22))
(define-fun let246 () Bool (= (mod (- let245 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let247 () Int (* let20 let20))
(define-fun let248 () Bool (= (mod (- let247 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let249 () Int (* let18 let18))
(define-fun let250 () Bool (= (mod (- let249 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let251 () Int (* let16 let16))
(define-fun let252 () Bool (= (mod (- let251 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let253 () Int (* let14 let14))
(define-fun let254 () Bool (= (mod (- let253 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let255 () Bool (and let254 let252 let250 let248 let246 let244 let242 let240 let238 let236 let234 let232 let230))
(define-fun let256 () Bool (and let255 let161 let57))
(define-fun let257 () Bool (=> let256 let24))
(define-fun let258 () Bool (not let257))
(define-fun let14!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let253!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let251!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let249!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let247!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let245!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let224!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let243!p () (Poly Int) (PMul let224!p let224!p))
(define-fun let222!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let241!p () (Poly Int) (PMul let222!p let222!p))
(define-fun let220!p () (Poly Int) (PConst fresh_pf7_shift_bit7))
(define-fun let239!p () (Poly Int) (PMul let220!p let220!p))
(define-fun let218!p () (Poly Int) (PConst fresh_pf8_shift_bit8))
(define-fun let237!p () (Poly Int) (PMul let218!p let218!p))
(define-fun let216!p () (Poly Int) (PConst fresh_pf9_shift_bit9))
(define-fun let235!p () (Poly Int) (PMul let216!p let216!p))
(define-fun let214!p () (Poly Int) (PConst fresh_pf10_shift_bit10))
(define-fun let233!p () (Poly Int) (PMul let214!p let214!p))
(define-fun let212!p () (Poly Int) (PConst fresh_pf11_shift_bit11))
(define-fun let231!p () (Poly Int) (PMul let212!p let212!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let228!p () (Poly Int) (PMul let16!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let227!p () (Poly Int) (PMul let20!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let226!p () (Poly Int) (PMul let22!p let0!p))
(define-fun let129!p () (Poly Int) (PConst 32))
(define-fun let225!p () (Poly Int) (PMul let224!p let129!p))
(define-fun let126!p () (Poly Int) (PConst 64))
(define-fun let223!p () (Poly Int) (PMul let222!p let126!p))
(define-fun let123!p () (Poly Int) (PConst 128))
(define-fun let221!p () (Poly Int) (PMul let220!p let123!p))
(define-fun let120!p () (Poly Int) (PConst 256))
(define-fun let219!p () (Poly Int) (PMul let218!p let120!p))
(define-fun let117!p () (Poly Int) (PConst 512))
(define-fun let217!p () (Poly Int) (PMul let216!p let117!p))
(define-fun let114!p () (Poly Int) (PConst 1024))
(define-fun let215!p () (Poly Int) (PMul let214!p let114!p))
(define-fun let111!p () (Poly Int) (PConst 2048))
(define-fun let213!p () (Poly Int) (PMul let212!p let111!p))
(define-fun let229!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let14!p let228!p) let19!p) let227!p) let226!p) let225!p) let223!p) let221!p) let219!p) let217!p) let215!p) let213!p))
(define-fun let29!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let205!p () (Poly Int) (PNeg let29!p))
(define-fun let101!p () (Poly Int) (PConst 1))
(define-fun let206!p () (Poly Int) (PAdd let205!p let101!p))
(define-fun let26!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let203!p () (Poly Int) (PNeg let26!p))
(define-fun let204!p () (Poly Int) (PAdd let203!p let101!p))
(define-fun let207!p () (Poly Int) (PMul let206!p let204!p))
(define-fun let208!p () (Poly Int) (PNeg let207!p))
(define-fun let209!p () (Poly Int) (PAdd let208!p let101!p))
(define-fun let42!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let98!p () (Poly Int) (PConst 31))
(define-fun let201!p () (Poly Int) (PMul let42!p let98!p))
(define-fun let32!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let35!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let38!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let45!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let182!p () (Poly Int) (PMul let45!p let9!p))
(define-fun let48!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let181!p () (Poly Int) (PMul let48!p let6!p))
(define-fun let51!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let180!p () (Poly Int) (PMul let51!p let3!p))
(define-fun let54!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let179!p () (Poly Int) (PMul let54!p let0!p))
(define-fun let183!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let42!p let182!p) let181!p) let180!p) let179!p))
(define-fun let185!p () (Poly Int) (PMul let183!p let9!p))
(define-fun let184!p () (Poly Int) (PNeg let183!p))
(define-fun let186!p () (Poly Int) (PAdd let185!p let184!p))
(define-fun let187!p () (Poly Int) (PMul let38!p let186!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let183!p))
(define-fun let190!p () (Poly Int) (PMul let188!p let6!p))
(define-fun let189!p () (Poly Int) (PNeg let188!p))
(define-fun let191!p () (Poly Int) (PAdd let190!p let189!p))
(define-fun let192!p () (Poly Int) (PMul let35!p let191!p))
(define-fun let193!p () (Poly Int) (PAdd let192!p let188!p))
(define-fun let195!p () (Poly Int) (PMul let193!p let0!p))
(define-fun let194!p () (Poly Int) (PNeg let193!p))
(define-fun let196!p () (Poly Int) (PAdd let195!p let194!p))
(define-fun let197!p () (Poly Int) (PMul let32!p let196!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let193!p))
(define-fun let163!p () (Poly Int) (PMul let42!p let9!p))
(define-fun let162!p () (Poly Int) (PNeg let42!p))
(define-fun let164!p () (Poly Int) (PAdd let163!p let162!p))
(define-fun let165!p () (Poly Int) (PMul let38!p let164!p))
(define-fun let166!p () (Poly Int) (PAdd let165!p let42!p))
(define-fun let168!p () (Poly Int) (PMul let166!p let6!p))
(define-fun let167!p () (Poly Int) (PNeg let166!p))
(define-fun let169!p () (Poly Int) (PAdd let168!p let167!p))
(define-fun let170!p () (Poly Int) (PMul let35!p let169!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let166!p))
(define-fun let173!p () (Poly Int) (PMul let171!p let0!p))
(define-fun let172!p () (Poly Int) (PNeg let171!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let172!p))
(define-fun let175!p () (Poly Int) (PMul let32!p let174!p))
(define-fun let176!p () (Poly Int) (PAdd let175!p let171!p))
(define-fun let58!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let177!p () (Poly Int) (PAdd let176!p let58!p))
(define-fun let178!p () (Poly Int) (PMul let42!p let177!p))
(define-fun let199!p () (Poly Int) (PAdd let198!p let178!p))
(define-fun let200!p () (Poly Int) (PNeg let199!p))
(define-fun let202!p () (Poly Int) (PAdd let201!p let200!p))
(define-fun let210!p () (Poly Int) (PMul let209!p let202!p))
(define-fun let211!p () (Poly Int) (PAdd let210!p let199!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf12_shift_bit0))
(define-fun let159!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf13_shift_bit1))
(define-fun let157!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf14_shift_bit2))
(define-fun let155!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf15_shift_bit3))
(define-fun let153!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf16_shift_bit4))
(define-fun let151!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf17_shift_bit5))
(define-fun let149!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf18_shift_bit6))
(define-fun let147!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf19_shift_bit7))
(define-fun let145!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf20_shift_bit8))
(define-fun let143!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf21_shift_bit9))
(define-fun let141!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf22_shift_bit10))
(define-fun let139!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf23_shift_bit11))
(define-fun let137!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let134!p () (Poly Int) (PMul let4!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let133!p () (Poly Int) (PMul let10!p let3!p))
(define-fun let132!p () (Poly Int) (PMul let12!p let0!p))
(define-fun let131!p () (Poly Int) (PMul let130!p let129!p))
(define-fun let128!p () (Poly Int) (PMul let127!p let126!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let123!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let120!p))
(define-fun let119!p () (Poly Int) (PMul let118!p let117!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let114!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let111!p))
(define-fun let135!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let1!p let134!p) let8!p) let133!p) let132!p) let131!p) let128!p) let125!p) let122!p) let119!p) let116!p) let113!p))
(define-fun let28!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let104!p () (Poly Int) (PNeg let28!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let101!p))
(define-fun let25!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let102!p () (Poly Int) (PNeg let25!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let101!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let103!p))
(define-fun let107!p () (Poly Int) (PNeg let106!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let101!p))
(define-fun let41!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let99!p () (Poly Int) (PMul let41!p let98!p))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let34!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let37!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let79!p () (Poly Int) (PMul let44!p let9!p))
(define-fun let47!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let78!p () (Poly Int) (PMul let47!p let6!p))
(define-fun let50!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let77!p () (Poly Int) (PMul let50!p let3!p))
(define-fun let53!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let76!p () (Poly Int) (PMul let53!p let0!p))
(define-fun let80!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let41!p let79!p) let78!p) let77!p) let76!p))
(define-fun let82!p () (Poly Int) (PMul let80!p let9!p))
(define-fun let81!p () (Poly Int) (PNeg let80!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let81!p))
(define-fun let84!p () (Poly Int) (PMul let37!p let83!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let80!p))
(define-fun let87!p () (Poly Int) (PMul let85!p let6!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let86!p))
(define-fun let89!p () (Poly Int) (PMul let34!p let88!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let85!p))
(define-fun let92!p () (Poly Int) (PMul let90!p let0!p))
(define-fun let91!p () (Poly Int) (PNeg let90!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let91!p))
(define-fun let94!p () (Poly Int) (PMul let31!p let93!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let90!p))
(define-fun let60!p () (Poly Int) (PMul let41!p let9!p))
(define-fun let59!p () (Poly Int) (PNeg let41!p))
(define-fun let61!p () (Poly Int) (PAdd let60!p let59!p))
(define-fun let62!p () (Poly Int) (PMul let37!p let61!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let41!p))
(define-fun let65!p () (Poly Int) (PMul let63!p let6!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let64!p))
(define-fun let67!p () (Poly Int) (PMul let34!p let66!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let63!p))
(define-fun let70!p () (Poly Int) (PMul let68!p let0!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let69!p))
(define-fun let72!p () (Poly Int) (PMul let31!p let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let68!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let58!p))
(define-fun let75!p () (Poly Int) (PMul let41!p let74!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let75!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let100!p () (Poly Int) (PAdd let99!p let97!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let100!p))
(define-fun let110!p () (Poly Int) (PAdd let109!p let96!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf12_shift_bit0 0)) ; native 0
(assert (< fresh_pf12_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_shift_bit1 0)) ; native 2
(assert (< fresh_pf13_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf14_shift_bit2 0)) ; native 4
(assert (< fresh_pf14_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf15_shift_bit3 0)) ; native 6
(assert (< fresh_pf15_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf16_shift_bit4 0)) ; native 8
(assert (< fresh_pf16_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_shift_bit0 0)) ; native 10
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_shift_bit1 0)) ; native 12
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_shift_bit2 0)) ; native 14
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_shift_bit3 0)) ; native 16
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_shift_bit4 0)) ; native 18
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit4 0)) ; native 20
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_1_bit4 0)) ; native 22
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit3 0)) ; native 24
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit3 0)) ; native 26
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit2 0)) ; native 28
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit2 0)) ; native 30
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit1 0)) ; native 32
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit1 0)) ; native 34
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit0 0)) ; native 36
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit0 0)) ; native 38
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit4 0)) ; native 40
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit4 0)) ; native 42
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit3 0)) ; native 44
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit3 0)) ; native 46
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit2 0)) ; native 48
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit2 0)) ; native 50
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit1 0)) ; native 52
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit1 0)) ; native 54
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_2_bit0 0)) ; native 56
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit0 0)) ; native 58
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf23_shift_bit11 0)) ; native 60
(assert (< fresh_pf23_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf22_shift_bit10 0)) ; native 62
(assert (< fresh_pf22_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf21_shift_bit9 0)) ; native 64
(assert (< fresh_pf21_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf20_shift_bit8 0)) ; native 66
(assert (< fresh_pf20_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf19_shift_bit7 0)) ; native 68
(assert (< fresh_pf19_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf18_shift_bit6 0)) ; native 70
(assert (< fresh_pf18_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf17_shift_bit5 0)) ; native 72
(assert (< fresh_pf17_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf11_shift_bit11 0)) ; native 74
(assert (< fresh_pf11_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf10_shift_bit10 0)) ; native 76
(assert (< fresh_pf10_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf9_shift_bit9 0)) ; native 78
(assert (< fresh_pf9_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= fresh_pf8_shift_bit8 0)) ; native 80
(assert (< fresh_pf8_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= fresh_pf7_shift_bit7 0)) ; native 82
(assert (< fresh_pf7_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= fresh_pf6_shift_bit6 0)) ; native 84
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= fresh_pf5_shift_bit5 0)) ; native 86
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert let254) ; native 88
(assert let252) ; native 89
(assert let250) ; native 90
(assert let248) ; native 91
(assert let246) ; native 92
(assert let244) ; native 93
(assert let242) ; native 94
(assert let240) ; native 95
(assert let238) ; native 96
(assert let236) ; native 97
(assert let234) ; native 98
(assert let232) ; native 99
(assert let230) ; native 100
(assert let160) ; native 101
(assert let158) ; native 102
(assert let156) ; native 103
(assert let154) ; native 104
(assert let152) ; native 105
(assert let150) ; native 106
(assert let148) ; native 107
(assert let146) ; native 108
(assert let144) ; native 109
(assert let142) ; native 110
(assert let140) ; native 111
(assert let138) ; native 112
(assert let136) ; native 113
(assert let55) ; native 114
(assert let52) ; native 115
(assert let49) ; native 116
(assert let46) ; native 117
(assert let43) ; native 118
(assert let39) ; native 119
(assert let36) ; native 120
(assert let33) ; native 121
(assert let30) ; native 122
(assert let27) ; native 123
(assert (not let24)) ; native 124
; algebraic part
(assert (eqmodP1 let253!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let251!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let249!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let247!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let245!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let243!p let224!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let241!p let222!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let239!p let220!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let237!p let218!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let235!p let216!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let233!p let214!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let231!p let212!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let229!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let159!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let157!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let155!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let153!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let151!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let149!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let147!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let145!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let143!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let141!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let139!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let137!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let135!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let48!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let45!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 124
(check-sat)
(exit)
