; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvule_17.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 40/40/40/40 disj 0/0/0/0 neg 1/1/1/1 other 80/0/80/0; selectors 0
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
(declare-fun b_def_2_uint () Int)
(declare-fun b_def_1_uint () Int)
(declare-fun a_def_2_uint () Int)
(declare-fun a_def_1_uint () Int)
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
(define-fun let3 () Int b_def_2_uint)
(define-fun let4 () Int b_def_1_uint)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Int a_def_2_uint)
(define-fun let7 () Int a_def_1_uint)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let5))
(define-fun let10 () Int 131072)
(define-fun let11 () Int (- let6))
(define-fun let12 () Int (+ let3 let11 let10))
(define-fun let13 () Int (* let0 let10))
(define-fun let14 () Int 65536)
(define-fun let15 () Int fresh_pf34_cmp_bit16)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Int 32768)
(define-fun let18 () Int fresh_pf33_cmp_bit15)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Int 16384)
(define-fun let21 () Int fresh_pf32_cmp_bit14)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int 8192)
(define-fun let24 () Int fresh_pf31_cmp_bit13)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Int 4096)
(define-fun let27 () Int fresh_pf30_cmp_bit12)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Int 2048)
(define-fun let30 () Int fresh_pf29_cmp_bit11)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int 1024)
(define-fun let33 () Int fresh_pf28_cmp_bit10)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Int 512)
(define-fun let36 () Int fresh_pf27_cmp_bit9)
(define-fun let37 () Int (* let36 let35))
(define-fun let38 () Int 256)
(define-fun let39 () Int fresh_pf26_cmp_bit8)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Int 128)
(define-fun let42 () Int fresh_pf25_cmp_bit7)
(define-fun let43 () Int (* let42 let41))
(define-fun let44 () Int 64)
(define-fun let45 () Int fresh_pf24_cmp_bit6)
(define-fun let46 () Int (* let45 let44))
(define-fun let47 () Int 32)
(define-fun let48 () Int fresh_pf23_cmp_bit5)
(define-fun let49 () Int (* let48 let47))
(define-fun let50 () Int 16)
(define-fun let51 () Int fresh_pf22_cmp_bit4)
(define-fun let52 () Int (* let51 let50))
(define-fun let53 () Int 8)
(define-fun let54 () Int fresh_pf21_cmp_bit3)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 4)
(define-fun let57 () Int fresh_pf20_cmp_bit2)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 2)
(define-fun let60 () Int fresh_pf19_cmp_bit1)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int fresh_pf18_cmp_bit0)
(define-fun let63 () Int (+ let62 let61 let58 let55 let52 let49 let46 let43 let40 let37 let34 let31 let28 let25 let22 let19 let16 let13))
(define-fun let64 () Bool (= (mod (- let63 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let0 let0))
(define-fun let66 () Bool (= (mod (- let65 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let15 let15))
(define-fun let68 () Bool (= (mod (- let67 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let18 let18))
(define-fun let70 () Bool (= (mod (- let69 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let21 let21))
(define-fun let72 () Bool (= (mod (- let71 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let24 let24))
(define-fun let74 () Bool (= (mod (- let73 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let27 let27))
(define-fun let76 () Bool (= (mod (- let75 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let30 let30))
(define-fun let78 () Bool (= (mod (- let77 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let33 let33))
(define-fun let80 () Bool (= (mod (- let79 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let36 let36))
(define-fun let82 () Bool (= (mod (- let81 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let39 let39))
(define-fun let84 () Bool (= (mod (- let83 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let42 let42))
(define-fun let86 () Bool (= (mod (- let85 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let45 let45))
(define-fun let88 () Bool (= (mod (- let87 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let48 let48))
(define-fun let90 () Bool (= (mod (- let89 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let51 let51))
(define-fun let92 () Bool (= (mod (- let91 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let54 let54))
(define-fun let94 () Bool (= (mod (- let93 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let57 let57))
(define-fun let96 () Bool (= (mod (- let95 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let60 let60))
(define-fun let98 () Bool (= (mod (- let97 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let62 let62))
(define-fun let100 () Bool (= (mod (- let99 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (and let100 let98 let96 let94 let92 let90 let88 let86 let84 let82 let80 let78 let76 let74 let72 let70 let68 let66 let64))
(define-fun let102 () Int (- let7))
(define-fun let103 () Int (+ let4 let102 let10))
(define-fun let104 () Int (* let1 let10))
(define-fun let105 () Int fresh_pf16_cmp_bit16)
(define-fun let106 () Int (* let105 let14))
(define-fun let107 () Int fresh_pf15_cmp_bit15)
(define-fun let108 () Int (* let107 let17))
(define-fun let109 () Int fresh_pf14_cmp_bit14)
(define-fun let110 () Int (* let109 let20))
(define-fun let111 () Int fresh_pf13_cmp_bit13)
(define-fun let112 () Int (* let111 let23))
(define-fun let113 () Int fresh_pf12_cmp_bit12)
(define-fun let114 () Int (* let113 let26))
(define-fun let115 () Int fresh_pf11_cmp_bit11)
(define-fun let116 () Int (* let115 let29))
(define-fun let117 () Int fresh_pf10_cmp_bit10)
(define-fun let118 () Int (* let117 let32))
(define-fun let119 () Int fresh_pf9_cmp_bit9)
(define-fun let120 () Int (* let119 let35))
(define-fun let121 () Int fresh_pf8_cmp_bit8)
(define-fun let122 () Int (* let121 let38))
(define-fun let123 () Int fresh_pf7_cmp_bit7)
(define-fun let124 () Int (* let123 let41))
(define-fun let125 () Int fresh_pf6_cmp_bit6)
(define-fun let126 () Int (* let125 let44))
(define-fun let127 () Int fresh_pf5_cmp_bit5)
(define-fun let128 () Int (* let127 let47))
(define-fun let129 () Int fresh_pf4_cmp_bit4)
(define-fun let130 () Int (* let129 let50))
(define-fun let131 () Int fresh_pf3_cmp_bit3)
(define-fun let132 () Int (* let131 let53))
(define-fun let133 () Int fresh_pf2_cmp_bit2)
(define-fun let134 () Int (* let133 let56))
(define-fun let135 () Int fresh_pf1_cmp_bit1)
(define-fun let136 () Int (* let135 let59))
(define-fun let137 () Int fresh_pf0_cmp_bit0)
(define-fun let138 () Int (+ let137 let136 let134 let132 let130 let128 let126 let124 let122 let120 let118 let116 let114 let112 let110 let108 let106 let104))
(define-fun let139 () Bool (= (mod (- let138 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let1 let1))
(define-fun let141 () Bool (= (mod (- let140 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let105 let105))
(define-fun let143 () Bool (= (mod (- let142 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let107 let107))
(define-fun let145 () Bool (= (mod (- let144 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let109 let109))
(define-fun let147 () Bool (= (mod (- let146 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let111 let111))
(define-fun let149 () Bool (= (mod (- let148 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let113 let113))
(define-fun let151 () Bool (= (mod (- let150 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let115 let115))
(define-fun let153 () Bool (= (mod (- let152 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let117 let117))
(define-fun let155 () Bool (= (mod (- let154 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let119 let119))
(define-fun let157 () Bool (= (mod (- let156 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let121 let121))
(define-fun let159 () Bool (= (mod (- let158 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let123 let123))
(define-fun let161 () Bool (= (mod (- let160 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let125 let125))
(define-fun let163 () Bool (= (mod (- let162 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let127 let127))
(define-fun let165 () Bool (= (mod (- let164 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let129 let129))
(define-fun let167 () Bool (= (mod (- let166 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let131 let131))
(define-fun let169 () Bool (= (mod (- let168 let131) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let133 let133))
(define-fun let171 () Bool (= (mod (- let170 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let135 let135))
(define-fun let173 () Bool (= (mod (- let172 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let137 let137))
(define-fun let175 () Bool (= (mod (- let174 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (and let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139))
(define-fun let177 () Bool (and let176 let101 let9))
(define-fun let178 () Bool (=> let177 let2))
(define-fun let179 () Bool (not let178))
(define-fun let137!p () (Poly Int) (PConst fresh_pf0_cmp_bit0))
(define-fun let174!p () (Poly Int) (PMul let137!p let137!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf1_cmp_bit1))
(define-fun let172!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf2_cmp_bit2))
(define-fun let170!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let131!p () (Poly Int) (PConst fresh_pf3_cmp_bit3))
(define-fun let168!p () (Poly Int) (PMul let131!p let131!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf4_cmp_bit4))
(define-fun let166!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf5_cmp_bit5))
(define-fun let164!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf6_cmp_bit6))
(define-fun let162!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf7_cmp_bit7))
(define-fun let160!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf8_cmp_bit8))
(define-fun let158!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf9_cmp_bit9))
(define-fun let156!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf10_cmp_bit10))
(define-fun let154!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf11_cmp_bit11))
(define-fun let152!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf12_cmp_bit12))
(define-fun let150!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf13_cmp_bit13))
(define-fun let148!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf14_cmp_bit14))
(define-fun let146!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf15_cmp_bit15))
(define-fun let144!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let105!p () (Poly Int) (PConst fresh_pf16_cmp_bit16))
(define-fun let142!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf17_cmp_bit17))
(define-fun let140!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let59!p () (Poly Int) (PConst 2))
(define-fun let136!p () (Poly Int) (PMul let135!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 4))
(define-fun let134!p () (Poly Int) (PMul let133!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 8))
(define-fun let132!p () (Poly Int) (PMul let131!p let53!p))
(define-fun let50!p () (Poly Int) (PConst 16))
(define-fun let130!p () (Poly Int) (PMul let129!p let50!p))
(define-fun let47!p () (Poly Int) (PConst 32))
(define-fun let128!p () (Poly Int) (PMul let127!p let47!p))
(define-fun let44!p () (Poly Int) (PConst 64))
(define-fun let126!p () (Poly Int) (PMul let125!p let44!p))
(define-fun let41!p () (Poly Int) (PConst 128))
(define-fun let124!p () (Poly Int) (PMul let123!p let41!p))
(define-fun let38!p () (Poly Int) (PConst 256))
(define-fun let122!p () (Poly Int) (PMul let121!p let38!p))
(define-fun let35!p () (Poly Int) (PConst 512))
(define-fun let120!p () (Poly Int) (PMul let119!p let35!p))
(define-fun let32!p () (Poly Int) (PConst 1024))
(define-fun let118!p () (Poly Int) (PMul let117!p let32!p))
(define-fun let29!p () (Poly Int) (PConst 2048))
(define-fun let116!p () (Poly Int) (PMul let115!p let29!p))
(define-fun let26!p () (Poly Int) (PConst 4096))
(define-fun let114!p () (Poly Int) (PMul let113!p let26!p))
(define-fun let23!p () (Poly Int) (PConst 8192))
(define-fun let112!p () (Poly Int) (PMul let111!p let23!p))
(define-fun let20!p () (Poly Int) (PConst 16384))
(define-fun let110!p () (Poly Int) (PMul let109!p let20!p))
(define-fun let17!p () (Poly Int) (PConst 32768))
(define-fun let108!p () (Poly Int) (PMul let107!p let17!p))
(define-fun let14!p () (Poly Int) (PConst 65536))
(define-fun let106!p () (Poly Int) (PMul let105!p let14!p))
(define-fun let10!p () (Poly Int) (PConst 131072))
(define-fun let104!p () (Poly Int) (PMul let1!p let10!p))
(define-fun let138!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let137!p let136!p) let134!p) let132!p) let130!p) let128!p) let126!p) let124!p) let122!p) let120!p) let118!p) let116!p) let114!p) let112!p) let110!p) let108!p) let106!p) let104!p))
(define-fun let4!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let7!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let102!p () (Poly Int) (PNeg let7!p))
(define-fun let103!p () (Poly Int) (PAdd (PAdd let4!p let102!p) let10!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf18_cmp_bit0))
(define-fun let99!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf19_cmp_bit1))
(define-fun let97!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf20_cmp_bit2))
(define-fun let95!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf21_cmp_bit3))
(define-fun let93!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf22_cmp_bit4))
(define-fun let91!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf23_cmp_bit5))
(define-fun let89!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf24_cmp_bit6))
(define-fun let87!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf25_cmp_bit7))
(define-fun let85!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let39!p () (Poly Int) (PConst fresh_pf26_cmp_bit8))
(define-fun let83!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf27_cmp_bit9))
(define-fun let81!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf28_cmp_bit10))
(define-fun let79!p () (Poly Int) (PMul let33!p let33!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf29_cmp_bit11))
(define-fun let77!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf30_cmp_bit12))
(define-fun let75!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf31_cmp_bit13))
(define-fun let73!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf32_cmp_bit14))
(define-fun let71!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf33_cmp_bit15))
(define-fun let69!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let15!p () (Poly Int) (PConst fresh_pf34_cmp_bit16))
(define-fun let67!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf35_cmp_bit17))
(define-fun let65!p () (Poly Int) (PMul let0!p let0!p))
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
(define-fun let63!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let62!p let61!p) let58!p) let55!p) let52!p) let49!p) let46!p) let43!p) let40!p) let37!p) let34!p) let31!p) let28!p) let25!p) let22!p) let19!p) let16!p) let13!p))
(define-fun let3!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let6!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let11!p () (Poly Int) (PNeg let6!p))
(define-fun let12!p () (Poly Int) (PAdd (PAdd let3!p let11!p) let10!p))
; native part
(assert (>= fresh_pf35_cmp_bit17 0)) ; native 0
(assert (< fresh_pf35_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf17_cmp_bit17 0)) ; native 2
(assert (< fresh_pf17_cmp_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_uint 0)) ; native 4
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_1_uint 0)) ; native 6
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_uint 0)) ; native 8
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_1_uint 0)) ; native 10
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf34_cmp_bit16 0)) ; native 12
(assert (< fresh_pf34_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf33_cmp_bit15 0)) ; native 14
(assert (< fresh_pf33_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf32_cmp_bit14 0)) ; native 16
(assert (< fresh_pf32_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf31_cmp_bit13 0)) ; native 18
(assert (< fresh_pf31_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf30_cmp_bit12 0)) ; native 20
(assert (< fresh_pf30_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf29_cmp_bit11 0)) ; native 22
(assert (< fresh_pf29_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf28_cmp_bit10 0)) ; native 24
(assert (< fresh_pf28_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf27_cmp_bit9 0)) ; native 26
(assert (< fresh_pf27_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf26_cmp_bit8 0)) ; native 28
(assert (< fresh_pf26_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf25_cmp_bit7 0)) ; native 30
(assert (< fresh_pf25_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf24_cmp_bit6 0)) ; native 32
(assert (< fresh_pf24_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf23_cmp_bit5 0)) ; native 34
(assert (< fresh_pf23_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= fresh_pf22_cmp_bit4 0)) ; native 36
(assert (< fresh_pf22_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= fresh_pf21_cmp_bit3 0)) ; native 38
(assert (< fresh_pf21_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= fresh_pf20_cmp_bit2 0)) ; native 40
(assert (< fresh_pf20_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= fresh_pf19_cmp_bit1 0)) ; native 42
(assert (< fresh_pf19_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf18_cmp_bit0 0)) ; native 44
(assert (< fresh_pf18_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf16_cmp_bit16 0)) ; native 46
(assert (< fresh_pf16_cmp_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf15_cmp_bit15 0)) ; native 48
(assert (< fresh_pf15_cmp_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf14_cmp_bit14 0)) ; native 50
(assert (< fresh_pf14_cmp_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf13_cmp_bit13 0)) ; native 52
(assert (< fresh_pf13_cmp_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf12_cmp_bit12 0)) ; native 54
(assert (< fresh_pf12_cmp_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf11_cmp_bit11 0)) ; native 56
(assert (< fresh_pf11_cmp_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf10_cmp_bit10 0)) ; native 58
(assert (< fresh_pf10_cmp_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf9_cmp_bit9 0)) ; native 60
(assert (< fresh_pf9_cmp_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf8_cmp_bit8 0)) ; native 62
(assert (< fresh_pf8_cmp_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf7_cmp_bit7 0)) ; native 64
(assert (< fresh_pf7_cmp_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf6_cmp_bit6 0)) ; native 66
(assert (< fresh_pf6_cmp_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf5_cmp_bit5 0)) ; native 68
(assert (< fresh_pf5_cmp_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf4_cmp_bit4 0)) ; native 70
(assert (< fresh_pf4_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf3_cmp_bit3 0)) ; native 72
(assert (< fresh_pf3_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf2_cmp_bit2 0)) ; native 74
(assert (< fresh_pf2_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf1_cmp_bit1 0)) ; native 76
(assert (< fresh_pf1_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf0_cmp_bit0 0)) ; native 78
(assert (< fresh_pf0_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert let175) ; native 80
(assert let173) ; native 81
(assert let171) ; native 82
(assert let169) ; native 83
(assert let167) ; native 84
(assert let165) ; native 85
(assert let163) ; native 86
(assert let161) ; native 87
(assert let159) ; native 88
(assert let157) ; native 89
(assert let155) ; native 90
(assert let153) ; native 91
(assert let151) ; native 92
(assert let149) ; native 93
(assert let147) ; native 94
(assert let145) ; native 95
(assert let143) ; native 96
(assert let141) ; native 97
(assert let139) ; native 98
(assert let100) ; native 99
(assert let98) ; native 100
(assert let96) ; native 101
(assert let94) ; native 102
(assert let92) ; native 103
(assert let90) ; native 104
(assert let88) ; native 105
(assert let86) ; native 106
(assert let84) ; native 107
(assert let82) ; native 108
(assert let80) ; native 109
(assert let78) ; native 110
(assert let76) ; native 111
(assert let74) ; native 112
(assert let72) ; native 113
(assert let70) ; native 114
(assert let68) ; native 115
(assert let66) ; native 116
(assert let64) ; native 117
(assert let8) ; native 118
(assert let5) ; native 119
(assert (not let2)) ; native 120
; algebraic part
(assert (eqmodP1 let174!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let172!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let170!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let168!p let131!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let166!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let164!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let162!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let160!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let158!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let156!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let154!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let152!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let150!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let148!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let146!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let144!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let142!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let140!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let138!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let99!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let97!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let95!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let93!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let91!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let89!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let87!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let85!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let83!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let81!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let79!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let77!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let75!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let73!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let71!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let69!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let67!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let65!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let63!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let7!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let4!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (not (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 120
(check-sat)
(exit)
