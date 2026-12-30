; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvshl_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 32/32/32/32 disj 0/0/0/0 neg 1/1/1/1 other 72/0/72/0; selectors 0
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
(declare-fun fresh_pf16_shift_bit4 () Int)
(declare-fun fresh_pf15_shift_bit3 () Int)
(declare-fun fresh_pf14_shift_bit2 () Int)
(declare-fun fresh_pf13_shift_bit1 () Int)
(declare-fun fresh_pf12_shift_bit0 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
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
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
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
(define-fun let1 () Int fresh_pf16_shift_bit4)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 8)
(define-fun let4 () Int fresh_pf15_shift_bit3)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 4)
(define-fun let7 () Int fresh_pf14_shift_bit2)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 2)
(define-fun let10 () Int fresh_pf13_shift_bit1)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int fresh_pf12_shift_bit0)
(define-fun let13 () Int (+ let12 let11 let8 let5 let2))
(define-fun let14 () Int fresh_pf4_shift_bit4)
(define-fun let15 () Int (* let14 let0))
(define-fun let16 () Int fresh_pf3_shift_bit3)
(define-fun let17 () Int (* let16 let3))
(define-fun let18 () Int fresh_pf2_shift_bit2)
(define-fun let19 () Int (* let18 let6))
(define-fun let20 () Int fresh_pf1_shift_bit1)
(define-fun let21 () Int (* let20 let9))
(define-fun let22 () Int fresh_pf0_shift_bit0)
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
(define-fun let41 () Int a_def_2_uint)
(define-fun let42 () Int a_def_1_uint)
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (and let43 let40))
(define-fun let45 () Int (- let41))
(define-fun let46 () Int (* let41 let9))
(define-fun let47 () Int (+ let46 let45))
(define-fun let48 () Int (* let37 let47))
(define-fun let49 () Int (+ let48 let41))
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (* let49 let6))
(define-fun let52 () Int (+ let51 let50))
(define-fun let53 () Int (* let34 let52))
(define-fun let54 () Int (+ let53 let49))
(define-fun let55 () Int (- let54))
(define-fun let56 () Int (* let54 let0))
(define-fun let57 () Int (+ let56 let55))
(define-fun let58 () Int (* let31 let57))
(define-fun let59 () Int (+ let58 let54))
(define-fun let60 () Int (- let59))
(define-fun let61 () Int 1)
(define-fun let62 () Int (- let25))
(define-fun let63 () Int (+ let62 let61))
(define-fun let64 () Int (- let28))
(define-fun let65 () Int (+ let64 let61))
(define-fun let66 () Int (* let65 let63))
(define-fun let67 () Int (- let66))
(define-fun let68 () Int (+ let67 let61))
(define-fun let69 () Int (* let68 let60))
(define-fun let70 () Int (+ let69 let59))
(define-fun let71 () Int 2048)
(define-fun let72 () Int fresh_pf23_shift_bit11)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 1024)
(define-fun let75 () Int fresh_pf22_shift_bit10)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int 512)
(define-fun let78 () Int fresh_pf21_shift_bit9)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Int 256)
(define-fun let81 () Int fresh_pf20_shift_bit8)
(define-fun let82 () Int (* let81 let80))
(define-fun let83 () Int 128)
(define-fun let84 () Int fresh_pf19_shift_bit7)
(define-fun let85 () Int (* let84 let83))
(define-fun let86 () Int 64)
(define-fun let87 () Int fresh_pf18_shift_bit6)
(define-fun let88 () Int (* let87 let86))
(define-fun let89 () Int 32)
(define-fun let90 () Int fresh_pf17_shift_bit5)
(define-fun let91 () Int (* let90 let89))
(define-fun let92 () Int (+ let12 let11 let8 let5 let2 let91 let88 let85 let82 let79 let76 let73))
(define-fun let93 () Bool (= (mod (- let92 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let72 let72))
(define-fun let95 () Bool (= (mod (- let94 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let75 let75))
(define-fun let97 () Bool (= (mod (- let96 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let78 let78))
(define-fun let99 () Bool (= (mod (- let98 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let81 let81))
(define-fun let101 () Bool (= (mod (- let100 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let84 let84))
(define-fun let103 () Bool (= (mod (- let102 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let87 let87))
(define-fun let105 () Bool (= (mod (- let104 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let90 let90))
(define-fun let107 () Bool (= (mod (- let106 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let1 let1))
(define-fun let109 () Bool (= (mod (- let108 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let4 let4))
(define-fun let111 () Bool (= (mod (- let110 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let7 let7))
(define-fun let113 () Bool (= (mod (- let112 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let10 let10))
(define-fun let115 () Bool (= (mod (- let114 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let12 let12))
(define-fun let117 () Bool (= (mod (- let116 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (and let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93))
(define-fun let119 () Int (- let42))
(define-fun let120 () Int (* let42 let9))
(define-fun let121 () Int (+ let120 let119))
(define-fun let122 () Int (* let38 let121))
(define-fun let123 () Int (+ let122 let42))
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (* let123 let6))
(define-fun let126 () Int (+ let125 let124))
(define-fun let127 () Int (* let35 let126))
(define-fun let128 () Int (+ let127 let123))
(define-fun let129 () Int (- let128))
(define-fun let130 () Int (* let128 let0))
(define-fun let131 () Int (+ let130 let129))
(define-fun let132 () Int (* let32 let131))
(define-fun let133 () Int (+ let132 let128))
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (- let26))
(define-fun let136 () Int (+ let135 let61))
(define-fun let137 () Int (- let29))
(define-fun let138 () Int (+ let137 let61))
(define-fun let139 () Int (* let138 let136))
(define-fun let140 () Int (- let139))
(define-fun let141 () Int (+ let140 let61))
(define-fun let142 () Int (* let141 let134))
(define-fun let143 () Int (+ let142 let133))
(define-fun let144 () Int fresh_pf11_shift_bit11)
(define-fun let145 () Int (* let144 let71))
(define-fun let146 () Int fresh_pf10_shift_bit10)
(define-fun let147 () Int (* let146 let74))
(define-fun let148 () Int fresh_pf9_shift_bit9)
(define-fun let149 () Int (* let148 let77))
(define-fun let150 () Int fresh_pf8_shift_bit8)
(define-fun let151 () Int (* let150 let80))
(define-fun let152 () Int fresh_pf7_shift_bit7)
(define-fun let153 () Int (* let152 let83))
(define-fun let154 () Int fresh_pf6_shift_bit6)
(define-fun let155 () Int (* let154 let86))
(define-fun let156 () Int fresh_pf5_shift_bit5)
(define-fun let157 () Int (* let156 let89))
(define-fun let158 () Int (+ let22 let21 let19 let17 let15 let157 let155 let153 let151 let149 let147 let145))
(define-fun let159 () Bool (= (mod (- let158 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let144 let144))
(define-fun let161 () Bool (= (mod (- let160 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let146 let146))
(define-fun let163 () Bool (= (mod (- let162 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let148 let148))
(define-fun let165 () Bool (= (mod (- let164 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let150 let150))
(define-fun let167 () Bool (= (mod (- let166 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let152 let152))
(define-fun let169 () Bool (= (mod (- let168 let152) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let154 let154))
(define-fun let171 () Bool (= (mod (- let170 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let156 let156))
(define-fun let173 () Bool (= (mod (- let172 let156) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let14 let14))
(define-fun let175 () Bool (= (mod (- let174 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let16 let16))
(define-fun let177 () Bool (= (mod (- let176 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let18 let18))
(define-fun let179 () Bool (= (mod (- let178 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let20 let20))
(define-fun let181 () Bool (= (mod (- let180 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let22 let22))
(define-fun let183 () Bool (= (mod (- let182 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Bool (and let183 let181 let179 let177 let175 let173 let171 let169 let167 let165 let163 let161 let159))
(define-fun let185 () Bool (and let184 let118 let44))
(define-fun let186 () Bool (=> let185 let24))
(define-fun let187 () Bool (not let186))
(define-fun let22!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let182!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let20!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let180!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let178!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let176!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let14!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let174!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let156!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let172!p () (Poly Int) (PMul let156!p let156!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let170!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let152!p () (Poly Int) (PConst fresh_pf7_shift_bit7))
(define-fun let168!p () (Poly Int) (PMul let152!p let152!p))
(define-fun let150!p () (Poly Int) (PConst fresh_pf8_shift_bit8))
(define-fun let166!p () (Poly Int) (PMul let150!p let150!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf9_shift_bit9))
(define-fun let164!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let146!p () (Poly Int) (PConst fresh_pf10_shift_bit10))
(define-fun let162!p () (Poly Int) (PMul let146!p let146!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf11_shift_bit11))
(define-fun let160!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let9!p () (Poly Int) (PConst 2))
(define-fun let21!p () (Poly Int) (PMul let20!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 4))
(define-fun let19!p () (Poly Int) (PMul let18!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 8))
(define-fun let17!p () (Poly Int) (PMul let16!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let15!p () (Poly Int) (PMul let14!p let0!p))
(define-fun let89!p () (Poly Int) (PConst 32))
(define-fun let157!p () (Poly Int) (PMul let156!p let89!p))
(define-fun let86!p () (Poly Int) (PConst 64))
(define-fun let155!p () (Poly Int) (PMul let154!p let86!p))
(define-fun let83!p () (Poly Int) (PConst 128))
(define-fun let153!p () (Poly Int) (PMul let152!p let83!p))
(define-fun let80!p () (Poly Int) (PConst 256))
(define-fun let151!p () (Poly Int) (PMul let150!p let80!p))
(define-fun let77!p () (Poly Int) (PConst 512))
(define-fun let149!p () (Poly Int) (PMul let148!p let77!p))
(define-fun let74!p () (Poly Int) (PConst 1024))
(define-fun let147!p () (Poly Int) (PMul let146!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 2048))
(define-fun let145!p () (Poly Int) (PMul let144!p let71!p))
(define-fun let158!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p) let157!p) let155!p) let153!p) let151!p) let149!p) let147!p) let145!p))
(define-fun let29!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let137!p () (Poly Int) (PNeg let29!p))
(define-fun let61!p () (Poly Int) (PConst 1))
(define-fun let138!p () (Poly Int) (PAdd let137!p let61!p))
(define-fun let26!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let135!p () (Poly Int) (PNeg let26!p))
(define-fun let136!p () (Poly Int) (PAdd let135!p let61!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let136!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let141!p () (Poly Int) (PAdd let140!p let61!p))
(define-fun let32!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let35!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let38!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let42!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let120!p () (Poly Int) (PMul let42!p let9!p))
(define-fun let119!p () (Poly Int) (PNeg let42!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let119!p))
(define-fun let122!p () (Poly Int) (PMul let38!p let121!p))
(define-fun let123!p () (Poly Int) (PAdd let122!p let42!p))
(define-fun let125!p () (Poly Int) (PMul let123!p let6!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let124!p))
(define-fun let127!p () (Poly Int) (PMul let35!p let126!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let123!p))
(define-fun let130!p () (Poly Int) (PMul let128!p let0!p))
(define-fun let129!p () (Poly Int) (PNeg let128!p))
(define-fun let131!p () (Poly Int) (PAdd let130!p let129!p))
(define-fun let132!p () (Poly Int) (PMul let32!p let131!p))
(define-fun let133!p () (Poly Int) (PAdd let132!p let128!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let142!p () (Poly Int) (PMul let141!p let134!p))
(define-fun let143!p () (Poly Int) (PAdd let142!p let133!p))
(define-fun let12!p () (Poly Int) (PConst fresh_pf12_shift_bit0))
(define-fun let116!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf13_shift_bit1))
(define-fun let114!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf14_shift_bit2))
(define-fun let112!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf15_shift_bit3))
(define-fun let110!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf16_shift_bit4))
(define-fun let108!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let90!p () (Poly Int) (PConst fresh_pf17_shift_bit5))
(define-fun let106!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let87!p () (Poly Int) (PConst fresh_pf18_shift_bit6))
(define-fun let104!p () (Poly Int) (PMul let87!p let87!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf19_shift_bit7))
(define-fun let102!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let81!p () (Poly Int) (PConst fresh_pf20_shift_bit8))
(define-fun let100!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf21_shift_bit9))
(define-fun let98!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf22_shift_bit10))
(define-fun let96!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf23_shift_bit11))
(define-fun let94!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let89!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let86!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let83!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let80!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let77!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let92!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p) let91!p) let88!p) let85!p) let82!p) let79!p) let76!p) let73!p))
(define-fun let28!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let64!p () (Poly Int) (PNeg let28!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let61!p))
(define-fun let25!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let62!p () (Poly Int) (PNeg let25!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let61!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let63!p))
(define-fun let67!p () (Poly Int) (PNeg let66!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let61!p))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let34!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let37!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let41!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let46!p () (Poly Int) (PMul let41!p let9!p))
(define-fun let45!p () (Poly Int) (PNeg let41!p))
(define-fun let47!p () (Poly Int) (PAdd let46!p let45!p))
(define-fun let48!p () (Poly Int) (PMul let37!p let47!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let41!p))
(define-fun let51!p () (Poly Int) (PMul let49!p let6!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let52!p () (Poly Int) (PAdd let51!p let50!p))
(define-fun let53!p () (Poly Int) (PMul let34!p let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let49!p))
(define-fun let56!p () (Poly Int) (PMul let54!p let0!p))
(define-fun let55!p () (Poly Int) (PNeg let54!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let55!p))
(define-fun let58!p () (Poly Int) (PMul let31!p let57!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let54!p))
(define-fun let60!p () (Poly Int) (PNeg let59!p))
(define-fun let69!p () (Poly Int) (PMul let68!p let60!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let59!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let17!p) let15!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let12!p let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf16_shift_bit4 0)) ; native 0
(assert (< fresh_pf16_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf15_shift_bit3 0)) ; native 2
(assert (< fresh_pf15_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf14_shift_bit2 0)) ; native 4
(assert (< fresh_pf14_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf13_shift_bit1 0)) ; native 6
(assert (< fresh_pf13_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf12_shift_bit0 0)) ; native 8
(assert (< fresh_pf12_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_shift_bit4 0)) ; native 10
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_shift_bit3 0)) ; native 12
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_shift_bit2 0)) ; native 14
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_shift_bit1 0)) ; native 16
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_shift_bit0 0)) ; native 18
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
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
(assert (>= a_def_2_uint 0)) ; native 40
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_uint 0)) ; native 42
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf23_shift_bit11 0)) ; native 44
(assert (< fresh_pf23_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf22_shift_bit10 0)) ; native 46
(assert (< fresh_pf22_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf21_shift_bit9 0)) ; native 48
(assert (< fresh_pf21_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf20_shift_bit8 0)) ; native 50
(assert (< fresh_pf20_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf19_shift_bit7 0)) ; native 52
(assert (< fresh_pf19_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf18_shift_bit6 0)) ; native 54
(assert (< fresh_pf18_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf17_shift_bit5 0)) ; native 56
(assert (< fresh_pf17_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf11_shift_bit11 0)) ; native 58
(assert (< fresh_pf11_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf10_shift_bit10 0)) ; native 60
(assert (< fresh_pf10_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf9_shift_bit9 0)) ; native 62
(assert (< fresh_pf9_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf8_shift_bit8 0)) ; native 64
(assert (< fresh_pf8_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf7_shift_bit7 0)) ; native 66
(assert (< fresh_pf7_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf6_shift_bit6 0)) ; native 68
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf5_shift_bit5 0)) ; native 70
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert let183) ; native 72
(assert let181) ; native 73
(assert let179) ; native 74
(assert let177) ; native 75
(assert let175) ; native 76
(assert let173) ; native 77
(assert let171) ; native 78
(assert let169) ; native 79
(assert let167) ; native 80
(assert let165) ; native 81
(assert let163) ; native 82
(assert let161) ; native 83
(assert let159) ; native 84
(assert let117) ; native 85
(assert let115) ; native 86
(assert let113) ; native 87
(assert let111) ; native 88
(assert let109) ; native 89
(assert let107) ; native 90
(assert let105) ; native 91
(assert let103) ; native 92
(assert let101) ; native 93
(assert let99) ; native 94
(assert let97) ; native 95
(assert let95) ; native 96
(assert let93) ; native 97
(assert let43) ; native 98
(assert let39) ; native 99
(assert let36) ; native 100
(assert let33) ; native 101
(assert let30) ; native 102
(assert let27) ; native 103
(assert (not let24)) ; native 104
; algebraic part
(assert (eqmodP1 let182!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let180!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let178!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let176!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let174!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let172!p let156!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let170!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let168!p let152!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let166!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let164!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let162!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let160!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let158!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let116!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let114!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let112!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let110!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let108!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let106!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let104!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let102!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let100!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let98!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let96!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let94!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let92!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let35!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let29!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (not (eqmodP1 let23!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 104
(check-sat)
(exit)
