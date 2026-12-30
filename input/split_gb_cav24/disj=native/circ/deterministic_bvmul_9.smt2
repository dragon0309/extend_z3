; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvmul_9.smt2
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
(declare-fun fresh_pf26_sum_bit8 () Int)
(declare-fun fresh_pf25_sum_bit7 () Int)
(declare-fun fresh_pf24_sum_bit6 () Int)
(declare-fun fresh_pf23_sum_bit5 () Int)
(declare-fun fresh_pf22_sum_bit4 () Int)
(declare-fun fresh_pf21_sum_bit3 () Int)
(declare-fun fresh_pf20_sum_bit2 () Int)
(declare-fun fresh_pf19_sum_bit1 () Int)
(declare-fun fresh_pf18_sum_bit0 () Int)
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
(declare-fun fresh_pf35_sum_bit17 () Int)
(declare-fun fresh_pf34_sum_bit16 () Int)
(declare-fun fresh_pf33_sum_bit15 () Int)
(declare-fun fresh_pf32_sum_bit14 () Int)
(declare-fun fresh_pf31_sum_bit13 () Int)
(declare-fun fresh_pf30_sum_bit12 () Int)
(declare-fun fresh_pf29_sum_bit11 () Int)
(declare-fun fresh_pf28_sum_bit10 () Int)
(declare-fun fresh_pf27_sum_bit9 () Int)
(declare-fun fresh_pf17_sum_bit17 () Int)
(declare-fun fresh_pf16_sum_bit16 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(define-fun let0 () Int 256)
(define-fun let1 () Int fresh_pf26_sum_bit8)
(define-fun let2 () Int (* let1 let0))
(define-fun let3 () Int 128)
(define-fun let4 () Int fresh_pf25_sum_bit7)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Int 64)
(define-fun let7 () Int fresh_pf24_sum_bit6)
(define-fun let8 () Int (* let7 let6))
(define-fun let9 () Int 32)
(define-fun let10 () Int fresh_pf23_sum_bit5)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Int 16)
(define-fun let13 () Int fresh_pf22_sum_bit4)
(define-fun let14 () Int (* let13 let12))
(define-fun let15 () Int 8)
(define-fun let16 () Int fresh_pf21_sum_bit3)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int 4)
(define-fun let19 () Int fresh_pf20_sum_bit2)
(define-fun let20 () Int (* let19 let18))
(define-fun let21 () Int 2)
(define-fun let22 () Int fresh_pf19_sum_bit1)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Int fresh_pf18_sum_bit0)
(define-fun let25 () Int (+ let24 let23 let20 let17 let14 let11 let8 let5 let2))
(define-fun let26 () Int fresh_pf8_sum_bit8)
(define-fun let27 () Int (* let26 let0))
(define-fun let28 () Int fresh_pf7_sum_bit7)
(define-fun let29 () Int (* let28 let3))
(define-fun let30 () Int fresh_pf6_sum_bit6)
(define-fun let31 () Int (* let30 let6))
(define-fun let32 () Int fresh_pf5_sum_bit5)
(define-fun let33 () Int (* let32 let9))
(define-fun let34 () Int fresh_pf4_sum_bit4)
(define-fun let35 () Int (* let34 let12))
(define-fun let36 () Int fresh_pf3_sum_bit3)
(define-fun let37 () Int (* let36 let15))
(define-fun let38 () Int fresh_pf2_sum_bit2)
(define-fun let39 () Int (* let38 let18))
(define-fun let40 () Int fresh_pf1_sum_bit1)
(define-fun let41 () Int (* let40 let21))
(define-fun let42 () Int fresh_pf0_sum_bit0)
(define-fun let43 () Int (+ let42 let41 let39 let37 let35 let33 let31 let29 let27))
(define-fun let44 () Bool (= (mod (- let43 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int b_def_2_uint)
(define-fun let46 () Int b_def_1_uint)
(define-fun let47 () Bool (= (mod (- let46 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int a_def_2_uint)
(define-fun let49 () Int a_def_1_uint)
(define-fun let50 () Bool (= (mod (- let49 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let47))
(define-fun let52 () Int (* let48 let45))
(define-fun let53 () Int 131072)
(define-fun let54 () Int fresh_pf35_sum_bit17)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Int 65536)
(define-fun let57 () Int fresh_pf34_sum_bit16)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Int 32768)
(define-fun let60 () Int fresh_pf33_sum_bit15)
(define-fun let61 () Int (* let60 let59))
(define-fun let62 () Int 16384)
(define-fun let63 () Int fresh_pf32_sum_bit14)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Int 8192)
(define-fun let66 () Int fresh_pf31_sum_bit13)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Int 4096)
(define-fun let69 () Int fresh_pf30_sum_bit12)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Int 2048)
(define-fun let72 () Int fresh_pf29_sum_bit11)
(define-fun let73 () Int (* let72 let71))
(define-fun let74 () Int 1024)
(define-fun let75 () Int fresh_pf28_sum_bit10)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Int 512)
(define-fun let78 () Int fresh_pf27_sum_bit9)
(define-fun let79 () Int (* let78 let77))
(define-fun let80 () Int (+ let24 let23 let20 let17 let14 let11 let8 let5 let2 let79 let76 let73 let70 let67 let64 let61 let58 let55))
(define-fun let81 () Bool (= (mod (- let80 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let54 let54))
(define-fun let83 () Bool (= (mod (- let82 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let57 let57))
(define-fun let85 () Bool (= (mod (- let84 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let60 let60))
(define-fun let87 () Bool (= (mod (- let86 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let63 let63))
(define-fun let89 () Bool (= (mod (- let88 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let66 let66))
(define-fun let91 () Bool (= (mod (- let90 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let69 let69))
(define-fun let93 () Bool (= (mod (- let92 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let72 let72))
(define-fun let95 () Bool (= (mod (- let94 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let75 let75))
(define-fun let97 () Bool (= (mod (- let96 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let78 let78))
(define-fun let99 () Bool (= (mod (- let98 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let1 let1))
(define-fun let101 () Bool (= (mod (- let100 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let4 let4))
(define-fun let103 () Bool (= (mod (- let102 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let7 let7))
(define-fun let105 () Bool (= (mod (- let104 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let10 let10))
(define-fun let107 () Bool (= (mod (- let106 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let13 let13))
(define-fun let109 () Bool (= (mod (- let108 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let16 let16))
(define-fun let111 () Bool (= (mod (- let110 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let19 let19))
(define-fun let113 () Bool (= (mod (- let112 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let22 let22))
(define-fun let115 () Bool (= (mod (- let114 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let24 let24))
(define-fun let117 () Bool (= (mod (- let116 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Bool (and let117 let115 let113 let111 let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89 let87 let85 let83 let81))
(define-fun let119 () Int (* let49 let46))
(define-fun let120 () Int fresh_pf17_sum_bit17)
(define-fun let121 () Int (* let120 let53))
(define-fun let122 () Int fresh_pf16_sum_bit16)
(define-fun let123 () Int (* let122 let56))
(define-fun let124 () Int fresh_pf15_sum_bit15)
(define-fun let125 () Int (* let124 let59))
(define-fun let126 () Int fresh_pf14_sum_bit14)
(define-fun let127 () Int (* let126 let62))
(define-fun let128 () Int fresh_pf13_sum_bit13)
(define-fun let129 () Int (* let128 let65))
(define-fun let130 () Int fresh_pf12_sum_bit12)
(define-fun let131 () Int (* let130 let68))
(define-fun let132 () Int fresh_pf11_sum_bit11)
(define-fun let133 () Int (* let132 let71))
(define-fun let134 () Int fresh_pf10_sum_bit10)
(define-fun let135 () Int (* let134 let74))
(define-fun let136 () Int fresh_pf9_sum_bit9)
(define-fun let137 () Int (* let136 let77))
(define-fun let138 () Int (+ let42 let41 let39 let37 let35 let33 let31 let29 let27 let137 let135 let133 let131 let129 let127 let125 let123 let121))
(define-fun let139 () Bool (= (mod (- let138 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let120 let120))
(define-fun let141 () Bool (= (mod (- let140 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let122 let122))
(define-fun let143 () Bool (= (mod (- let142 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let124 let124))
(define-fun let145 () Bool (= (mod (- let144 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let126 let126))
(define-fun let147 () Bool (= (mod (- let146 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let128 let128))
(define-fun let149 () Bool (= (mod (- let148 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let130 let130))
(define-fun let151 () Bool (= (mod (- let150 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let132 let132))
(define-fun let153 () Bool (= (mod (- let152 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let134 let134))
(define-fun let155 () Bool (= (mod (- let154 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let136 let136))
(define-fun let157 () Bool (= (mod (- let156 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let26 let26))
(define-fun let159 () Bool (= (mod (- let158 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let28 let28))
(define-fun let161 () Bool (= (mod (- let160 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let30 let30))
(define-fun let163 () Bool (= (mod (- let162 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let32 let32))
(define-fun let165 () Bool (= (mod (- let164 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let34 let34))
(define-fun let167 () Bool (= (mod (- let166 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let36 let36))
(define-fun let169 () Bool (= (mod (- let168 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let38 let38))
(define-fun let171 () Bool (= (mod (- let170 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let40 let40))
(define-fun let173 () Bool (= (mod (- let172 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let42 let42))
(define-fun let175 () Bool (= (mod (- let174 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (and let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139))
(define-fun let177 () Bool (and let176 let118 let51))
(define-fun let178 () Bool (=> let177 let44))
(define-fun let179 () Bool (not let178))
(define-fun let42!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let174!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let40!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let172!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let170!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let168!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let34!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let166!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let32!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let164!p () (Poly Int) (PMul let32!p let32!p))
(define-fun let30!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let162!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let160!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let158!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let136!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let156!p () (Poly Int) (PMul let136!p let136!p))
(define-fun let134!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let154!p () (Poly Int) (PMul let134!p let134!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let152!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let150!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let148!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let146!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let144!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf16_sum_bit16))
(define-fun let142!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf17_sum_bit17))
(define-fun let140!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let21!p () (Poly Int) (PConst 2))
(define-fun let41!p () (Poly Int) (PMul let40!p let21!p))
(define-fun let18!p () (Poly Int) (PConst 4))
(define-fun let39!p () (Poly Int) (PMul let38!p let18!p))
(define-fun let15!p () (Poly Int) (PConst 8))
(define-fun let37!p () (Poly Int) (PMul let36!p let15!p))
(define-fun let12!p () (Poly Int) (PConst 16))
(define-fun let35!p () (Poly Int) (PMul let34!p let12!p))
(define-fun let9!p () (Poly Int) (PConst 32))
(define-fun let33!p () (Poly Int) (PMul let32!p let9!p))
(define-fun let6!p () (Poly Int) (PConst 64))
(define-fun let31!p () (Poly Int) (PMul let30!p let6!p))
(define-fun let3!p () (Poly Int) (PConst 128))
(define-fun let29!p () (Poly Int) (PMul let28!p let3!p))
(define-fun let0!p () (Poly Int) (PConst 256))
(define-fun let27!p () (Poly Int) (PMul let26!p let0!p))
(define-fun let77!p () (Poly Int) (PConst 512))
(define-fun let137!p () (Poly Int) (PMul let136!p let77!p))
(define-fun let74!p () (Poly Int) (PConst 1024))
(define-fun let135!p () (Poly Int) (PMul let134!p let74!p))
(define-fun let71!p () (Poly Int) (PConst 2048))
(define-fun let133!p () (Poly Int) (PMul let132!p let71!p))
(define-fun let68!p () (Poly Int) (PConst 4096))
(define-fun let131!p () (Poly Int) (PMul let130!p let68!p))
(define-fun let65!p () (Poly Int) (PConst 8192))
(define-fun let129!p () (Poly Int) (PMul let128!p let65!p))
(define-fun let62!p () (Poly Int) (PConst 16384))
(define-fun let127!p () (Poly Int) (PMul let126!p let62!p))
(define-fun let59!p () (Poly Int) (PConst 32768))
(define-fun let125!p () (Poly Int) (PMul let124!p let59!p))
(define-fun let56!p () (Poly Int) (PConst 65536))
(define-fun let123!p () (Poly Int) (PMul let122!p let56!p))
(define-fun let53!p () (Poly Int) (PConst 131072))
(define-fun let121!p () (Poly Int) (PMul let120!p let53!p))
(define-fun let138!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let42!p let41!p) let39!p) let37!p) let35!p) let33!p) let31!p) let29!p) let27!p) let137!p) let135!p) let133!p) let131!p) let129!p) let127!p) let125!p) let123!p) let121!p))
(define-fun let49!p () (Poly Int) (PConst a_def_1_uint))
(define-fun let46!p () (Poly Int) (PConst b_def_1_uint))
(define-fun let119!p () (Poly Int) (PMul let49!p let46!p))
(define-fun let24!p () (Poly Int) (PConst fresh_pf18_sum_bit0))
(define-fun let116!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf19_sum_bit1))
(define-fun let114!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let19!p () (Poly Int) (PConst fresh_pf20_sum_bit2))
(define-fun let112!p () (Poly Int) (PMul let19!p let19!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf21_sum_bit3))
(define-fun let110!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let13!p () (Poly Int) (PConst fresh_pf22_sum_bit4))
(define-fun let108!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let10!p () (Poly Int) (PConst fresh_pf23_sum_bit5))
(define-fun let106!p () (Poly Int) (PMul let10!p let10!p))
(define-fun let7!p () (Poly Int) (PConst fresh_pf24_sum_bit6))
(define-fun let104!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let4!p () (Poly Int) (PConst fresh_pf25_sum_bit7))
(define-fun let102!p () (Poly Int) (PMul let4!p let4!p))
(define-fun let1!p () (Poly Int) (PConst fresh_pf26_sum_bit8))
(define-fun let100!p () (Poly Int) (PMul let1!p let1!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf27_sum_bit9))
(define-fun let98!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let75!p () (Poly Int) (PConst fresh_pf28_sum_bit10))
(define-fun let96!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let72!p () (Poly Int) (PConst fresh_pf29_sum_bit11))
(define-fun let94!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let69!p () (Poly Int) (PConst fresh_pf30_sum_bit12))
(define-fun let92!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf31_sum_bit13))
(define-fun let90!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let63!p () (Poly Int) (PConst fresh_pf32_sum_bit14))
(define-fun let88!p () (Poly Int) (PMul let63!p let63!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf33_sum_bit15))
(define-fun let86!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let57!p () (Poly Int) (PConst fresh_pf34_sum_bit16))
(define-fun let84!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf35_sum_bit17))
(define-fun let82!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let20!p () (Poly Int) (PMul let19!p let18!p))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let12!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let6!p))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let2!p () (Poly Int) (PMul let1!p let0!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let77!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let71!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let65!p))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let59!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let56!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let80!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let24!p let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p) let79!p) let76!p) let73!p) let70!p) let67!p) let64!p) let61!p) let58!p) let55!p))
(define-fun let48!p () (Poly Int) (PConst a_def_2_uint))
(define-fun let45!p () (Poly Int) (PConst b_def_2_uint))
(define-fun let52!p () (Poly Int) (PMul let48!p let45!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let42!p let41!p) let39!p) let37!p) let35!p) let33!p) let31!p) let29!p) let27!p))
(define-fun let25!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let24!p let23!p) let20!p) let17!p) let14!p) let11!p) let8!p) let5!p) let2!p))
; native part
(assert (>= fresh_pf26_sum_bit8 0)) ; native 0
(assert (< fresh_pf26_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf25_sum_bit7 0)) ; native 2
(assert (< fresh_pf25_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf24_sum_bit6 0)) ; native 4
(assert (< fresh_pf24_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf23_sum_bit5 0)) ; native 6
(assert (< fresh_pf23_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf22_sum_bit4 0)) ; native 8
(assert (< fresh_pf22_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf21_sum_bit3 0)) ; native 10
(assert (< fresh_pf21_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf20_sum_bit2 0)) ; native 12
(assert (< fresh_pf20_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf19_sum_bit1 0)) ; native 14
(assert (< fresh_pf19_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf18_sum_bit0 0)) ; native 16
(assert (< fresh_pf18_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_sum_bit8 0)) ; native 18
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_sum_bit7 0)) ; native 20
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_sum_bit6 0)) ; native 22
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf5_sum_bit5 0)) ; native 24
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf4_sum_bit4 0)) ; native 26
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf3_sum_bit3 0)) ; native 28
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf2_sum_bit2 0)) ; native 30
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf1_sum_bit1 0)) ; native 32
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= fresh_pf0_sum_bit0 0)) ; native 34
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_uint 0)) ; native 36
(assert (< b_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_uint 0)) ; native 38
(assert (< b_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_uint 0)) ; native 40
(assert (< a_def_2_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_uint 0)) ; native 42
(assert (< a_def_1_uint 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= fresh_pf35_sum_bit17 0)) ; native 44
(assert (< fresh_pf35_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= fresh_pf34_sum_bit16 0)) ; native 46
(assert (< fresh_pf34_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= fresh_pf33_sum_bit15 0)) ; native 48
(assert (< fresh_pf33_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= fresh_pf32_sum_bit14 0)) ; native 50
(assert (< fresh_pf32_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= fresh_pf31_sum_bit13 0)) ; native 52
(assert (< fresh_pf31_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= fresh_pf30_sum_bit12 0)) ; native 54
(assert (< fresh_pf30_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= fresh_pf29_sum_bit11 0)) ; native 56
(assert (< fresh_pf29_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= fresh_pf28_sum_bit10 0)) ; native 58
(assert (< fresh_pf28_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= fresh_pf27_sum_bit9 0)) ; native 60
(assert (< fresh_pf27_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= fresh_pf17_sum_bit17 0)) ; native 62
(assert (< fresh_pf17_sum_bit17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= fresh_pf16_sum_bit16 0)) ; native 64
(assert (< fresh_pf16_sum_bit16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= fresh_pf15_sum_bit15 0)) ; native 66
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= fresh_pf14_sum_bit14 0)) ; native 68
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= fresh_pf13_sum_bit13 0)) ; native 70
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= fresh_pf12_sum_bit12 0)) ; native 72
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= fresh_pf11_sum_bit11 0)) ; native 74
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= fresh_pf10_sum_bit10 0)) ; native 76
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= fresh_pf9_sum_bit9 0)) ; native 78
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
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
(assert let117) ; native 99
(assert let115) ; native 100
(assert let113) ; native 101
(assert let111) ; native 102
(assert let109) ; native 103
(assert let107) ; native 104
(assert let105) ; native 105
(assert let103) ; native 106
(assert let101) ; native 107
(assert let99) ; native 108
(assert let97) ; native 109
(assert let95) ; native 110
(assert let93) ; native 111
(assert let91) ; native 112
(assert let89) ; native 113
(assert let87) ; native 114
(assert let85) ; native 115
(assert let83) ; native 116
(assert let81) ; native 117
(assert let50) ; native 118
(assert let47) ; native 119
(assert (not let44)) ; native 120
; algebraic part
(assert (eqmodP1 let174!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let172!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let170!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let168!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let166!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let164!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let162!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let160!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let158!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let156!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let154!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let152!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let150!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let148!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let146!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let144!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let142!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let140!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let138!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let116!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let114!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let112!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let110!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let108!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let106!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let104!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let102!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let100!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let98!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let96!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let94!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let92!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let90!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let88!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let86!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let84!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let82!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let80!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let49!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let46!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (not (eqmodP1 let43!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 120
(check-sat)
(exit)
