; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/1/1/1 other 96/0/96/0; selectors 0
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
(declare-fun a_def_2_bit11 () Int)
(declare-fun b_def_2_bit11 () Int)
(declare-fun a_def_2_bit10 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit11 () Int)
(declare-fun b_def_1_bit11 () Int)
(declare-fun a_def_1_bit10 () Int)
(declare-fun b_def_1_bit10 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 2048)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit11)
(define-fun let3 () Int b_def_2_bit11)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 1024)
(define-fun let9 () Int a_def_2_bit10)
(define-fun let10 () Int b_def_2_bit10)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 512)
(define-fun let16 () Int a_def_2_bit9)
(define-fun let17 () Int b_def_2_bit9)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 256)
(define-fun let23 () Int a_def_2_bit8)
(define-fun let24 () Int b_def_2_bit8)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 128)
(define-fun let30 () Int a_def_2_bit7)
(define-fun let31 () Int b_def_2_bit7)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 64)
(define-fun let37 () Int a_def_2_bit6)
(define-fun let38 () Int b_def_2_bit6)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 32)
(define-fun let44 () Int a_def_2_bit5)
(define-fun let45 () Int b_def_2_bit5)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 16)
(define-fun let51 () Int a_def_2_bit4)
(define-fun let52 () Int b_def_2_bit4)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 8)
(define-fun let58 () Int a_def_2_bit3)
(define-fun let59 () Int b_def_2_bit3)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 4)
(define-fun let65 () Int a_def_2_bit2)
(define-fun let66 () Int b_def_2_bit2)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int a_def_2_bit1)
(define-fun let72 () Int b_def_2_bit1)
(define-fun let73 () Int (* let72 let71 let1))
(define-fun let74 () Int (- let73))
(define-fun let75 () Int (+ let72 let71 let74))
(define-fun let76 () Int (* let75 let1))
(define-fun let77 () Int a_def_2_bit0)
(define-fun let78 () Int b_def_2_bit0)
(define-fun let79 () Int (* let78 let77 let1))
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let78 let77 let80))
(define-fun let82 () Int (+ let81 let76 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let83 () Int a_def_1_bit11)
(define-fun let84 () Int b_def_1_bit11)
(define-fun let85 () Int (* let84 let83 let1))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let84 let83 let86))
(define-fun let88 () Int (* let87 let0))
(define-fun let89 () Int a_def_1_bit10)
(define-fun let90 () Int b_def_1_bit10)
(define-fun let91 () Int (* let90 let89 let1))
(define-fun let92 () Int (- let91))
(define-fun let93 () Int (+ let90 let89 let92))
(define-fun let94 () Int (* let93 let8))
(define-fun let95 () Int a_def_1_bit9)
(define-fun let96 () Int b_def_1_bit9)
(define-fun let97 () Int (* let96 let95 let1))
(define-fun let98 () Int (- let97))
(define-fun let99 () Int (+ let96 let95 let98))
(define-fun let100 () Int (* let99 let15))
(define-fun let101 () Int a_def_1_bit8)
(define-fun let102 () Int b_def_1_bit8)
(define-fun let103 () Int (* let102 let101 let1))
(define-fun let104 () Int (- let103))
(define-fun let105 () Int (+ let102 let101 let104))
(define-fun let106 () Int (* let105 let22))
(define-fun let107 () Int a_def_1_bit7)
(define-fun let108 () Int b_def_1_bit7)
(define-fun let109 () Int (* let108 let107 let1))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let108 let107 let110))
(define-fun let112 () Int (* let111 let29))
(define-fun let113 () Int a_def_1_bit6)
(define-fun let114 () Int b_def_1_bit6)
(define-fun let115 () Int (* let114 let113 let1))
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let114 let113 let116))
(define-fun let118 () Int (* let117 let36))
(define-fun let119 () Int a_def_1_bit5)
(define-fun let120 () Int b_def_1_bit5)
(define-fun let121 () Int (* let120 let119 let1))
(define-fun let122 () Int (- let121))
(define-fun let123 () Int (+ let120 let119 let122))
(define-fun let124 () Int (* let123 let43))
(define-fun let125 () Int a_def_1_bit4)
(define-fun let126 () Int b_def_1_bit4)
(define-fun let127 () Int (* let126 let125 let1))
(define-fun let128 () Int (- let127))
(define-fun let129 () Int (+ let126 let125 let128))
(define-fun let130 () Int (* let129 let50))
(define-fun let131 () Int a_def_1_bit3)
(define-fun let132 () Int b_def_1_bit3)
(define-fun let133 () Int (* let132 let131 let1))
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (+ let132 let131 let134))
(define-fun let136 () Int (* let135 let57))
(define-fun let137 () Int a_def_1_bit2)
(define-fun let138 () Int b_def_1_bit2)
(define-fun let139 () Int (* let138 let137 let1))
(define-fun let140 () Int (- let139))
(define-fun let141 () Int (+ let138 let137 let140))
(define-fun let142 () Int (* let141 let64))
(define-fun let143 () Int a_def_1_bit1)
(define-fun let144 () Int b_def_1_bit1)
(define-fun let145 () Int (* let144 let143 let1))
(define-fun let146 () Int (- let145))
(define-fun let147 () Int (+ let144 let143 let146))
(define-fun let148 () Int (* let147 let1))
(define-fun let149 () Int a_def_1_bit0)
(define-fun let150 () Int b_def_1_bit0)
(define-fun let151 () Int (* let150 let149 let1))
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let150 let149 let152))
(define-fun let154 () Int (+ let153 let148 let142 let136 let130 let124 let118 let112 let106 let100 let94 let88))
(define-fun let155 () Bool (= (mod (- let154 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Bool (= (mod (- let84 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (= (mod (- let90 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Bool (= (mod (- let96 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Bool (= (mod (- let102 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Bool (= (mod (- let108 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Bool (= (mod (- let114 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Bool (= (mod (- let120 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Bool (= (mod (- let126 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Bool (= (mod (- let132 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Bool (= (mod (- let138 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Bool (= (mod (- let144 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Bool (= (mod (- let150 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Bool (and let167 let166 let165 let164 let163 let162 let161 let160 let159 let158 let157 let156))
(define-fun let169 () Bool (= (mod (- let83 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Bool (= (mod (- let89 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Bool (= (mod (- let95 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Bool (= (mod (- let101 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Bool (= (mod (- let107 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Bool (= (mod (- let113 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Bool (= (mod (- let119 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (= (mod (- let125 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Bool (= (mod (- let131 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Bool (= (mod (- let137 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Bool (= (mod (- let143 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Bool (= (mod (- let149 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Bool (and let180 let179 let178 let177 let176 let175 let174 let173 let172 let171 let170 let169))
(define-fun let182 () Bool (and let181 let168))
(define-fun let183 () Bool (=> let182 let155))
(define-fun let184 () Bool (not let183))
(define-fun let149!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let77!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let143!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let137!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let131!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let125!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let119!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let113!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let107!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let101!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let95!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let89!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let83!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let150!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let78!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let144!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let72!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let138!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let132!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let126!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let120!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let114!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let108!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let102!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let96!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let90!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let84!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let151!p () (Poly Int) (PMul (PMul let150!p let149!p) let1!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let153!p () (Poly Int) (PAdd (PAdd let150!p let149!p) let152!p))
(define-fun let145!p () (Poly Int) (PMul (PMul let144!p let143!p) let1!p))
(define-fun let146!p () (Poly Int) (PNeg let145!p))
(define-fun let147!p () (Poly Int) (PAdd (PAdd let144!p let143!p) let146!p))
(define-fun let148!p () (Poly Int) (PMul let147!p let1!p))
(define-fun let139!p () (Poly Int) (PMul (PMul let138!p let137!p) let1!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd let138!p let137!p) let140!p))
(define-fun let64!p () (Poly Int) (PConst 4))
(define-fun let142!p () (Poly Int) (PMul let141!p let64!p))
(define-fun let133!p () (Poly Int) (PMul (PMul let132!p let131!p) let1!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let135!p () (Poly Int) (PAdd (PAdd let132!p let131!p) let134!p))
(define-fun let57!p () (Poly Int) (PConst 8))
(define-fun let136!p () (Poly Int) (PMul let135!p let57!p))
(define-fun let127!p () (Poly Int) (PMul (PMul let126!p let125!p) let1!p))
(define-fun let128!p () (Poly Int) (PNeg let127!p))
(define-fun let129!p () (Poly Int) (PAdd (PAdd let126!p let125!p) let128!p))
(define-fun let50!p () (Poly Int) (PConst 16))
(define-fun let130!p () (Poly Int) (PMul let129!p let50!p))
(define-fun let121!p () (Poly Int) (PMul (PMul let120!p let119!p) let1!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let123!p () (Poly Int) (PAdd (PAdd let120!p let119!p) let122!p))
(define-fun let43!p () (Poly Int) (PConst 32))
(define-fun let124!p () (Poly Int) (PMul let123!p let43!p))
(define-fun let115!p () (Poly Int) (PMul (PMul let114!p let113!p) let1!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let117!p () (Poly Int) (PAdd (PAdd let114!p let113!p) let116!p))
(define-fun let36!p () (Poly Int) (PConst 64))
(define-fun let118!p () (Poly Int) (PMul let117!p let36!p))
(define-fun let109!p () (Poly Int) (PMul (PMul let108!p let107!p) let1!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd let108!p let107!p) let110!p))
(define-fun let29!p () (Poly Int) (PConst 128))
(define-fun let112!p () (Poly Int) (PMul let111!p let29!p))
(define-fun let103!p () (Poly Int) (PMul (PMul let102!p let101!p) let1!p))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let105!p () (Poly Int) (PAdd (PAdd let102!p let101!p) let104!p))
(define-fun let22!p () (Poly Int) (PConst 256))
(define-fun let106!p () (Poly Int) (PMul let105!p let22!p))
(define-fun let97!p () (Poly Int) (PMul (PMul let96!p let95!p) let1!p))
(define-fun let98!p () (Poly Int) (PNeg let97!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd let96!p let95!p) let98!p))
(define-fun let15!p () (Poly Int) (PConst 512))
(define-fun let100!p () (Poly Int) (PMul let99!p let15!p))
(define-fun let91!p () (Poly Int) (PMul (PMul let90!p let89!p) let1!p))
(define-fun let92!p () (Poly Int) (PNeg let91!p))
(define-fun let93!p () (Poly Int) (PAdd (PAdd let90!p let89!p) let92!p))
(define-fun let8!p () (Poly Int) (PConst 1024))
(define-fun let94!p () (Poly Int) (PMul let93!p let8!p))
(define-fun let85!p () (Poly Int) (PMul (PMul let84!p let83!p) let1!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd let84!p let83!p) let86!p))
(define-fun let0!p () (Poly Int) (PConst 2048))
(define-fun let88!p () (Poly Int) (PMul let87!p let0!p))
(define-fun let154!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let153!p let148!p) let142!p) let136!p) let130!p) let124!p) let118!p) let112!p) let106!p) let100!p) let94!p) let88!p))
(define-fun let79!p () (Poly Int) (PMul (PMul let78!p let77!p) let1!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let81!p () (Poly Int) (PAdd (PAdd let78!p let77!p) let80!p))
(define-fun let73!p () (Poly Int) (PMul (PMul let72!p let71!p) let1!p))
(define-fun let74!p () (Poly Int) (PNeg let73!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd let72!p let71!p) let74!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let1!p))
(define-fun let67!p () (Poly Int) (PMul (PMul let66!p let65!p) let1!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd let66!p let65!p) let68!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let64!p))
(define-fun let60!p () (Poly Int) (PMul (PMul let59!p let58!p) let1!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let59!p let58!p) let61!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let57!p))
(define-fun let53!p () (Poly Int) (PMul (PMul let52!p let51!p) let1!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let54!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let50!p))
(define-fun let46!p () (Poly Int) (PMul (PMul let45!p let44!p) let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let45!p let44!p) let47!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let43!p))
(define-fun let39!p () (Poly Int) (PMul (PMul let38!p let37!p) let1!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd let38!p let37!p) let40!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let36!p))
(define-fun let32!p () (Poly Int) (PMul (PMul let31!p let30!p) let1!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let31!p let30!p) let33!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let29!p))
(define-fun let25!p () (Poly Int) (PMul (PMul let24!p let23!p) let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let22!p))
(define-fun let18!p () (Poly Int) (PMul (PMul let17!p let16!p) let1!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let19!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let15!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let81!p let76!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit11 0)) ; native 0
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit11 0)) ; native 2
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit10 0)) ; native 4
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit10 0)) ; native 6
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit9 0)) ; native 8
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit9 0)) ; native 10
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit8 0)) ; native 12
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit8 0)) ; native 14
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit7 0)) ; native 16
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit7 0)) ; native 18
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit6 0)) ; native 20
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit6 0)) ; native 22
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit5 0)) ; native 24
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit5 0)) ; native 26
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit4 0)) ; native 28
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit4 0)) ; native 30
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit3 0)) ; native 32
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit3 0)) ; native 34
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit2 0)) ; native 36
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit2 0)) ; native 38
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit1 0)) ; native 40
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit1 0)) ; native 42
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit0 0)) ; native 44
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit0 0)) ; native 46
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_1_bit11 0)) ; native 48
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit11 0)) ; native 50
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit10 0)) ; native 52
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit10 0)) ; native 54
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit9 0)) ; native 56
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit9 0)) ; native 58
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit8 0)) ; native 60
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit8 0)) ; native 62
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_1_bit7 0)) ; native 64
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit7 0)) ; native 66
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_1_bit6 0)) ; native 68
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit6 0)) ; native 70
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_1_bit5 0)) ; native 72
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_bit5 0)) ; native 74
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_1_bit4 0)) ; native 76
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_1_bit4 0)) ; native 78
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_1_bit3 0)) ; native 80
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_1_bit3 0)) ; native 82
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_1_bit2 0)) ; native 84
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_1_bit2 0)) ; native 86
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_1_bit1 0)) ; native 88
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_1_bit1 0)) ; native 90
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_1_bit0 0)) ; native 92
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_1_bit0 0)) ; native 94
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert let180) ; native 96
(assert let179) ; native 97
(assert let178) ; native 98
(assert let177) ; native 99
(assert let176) ; native 100
(assert let175) ; native 101
(assert let174) ; native 102
(assert let173) ; native 103
(assert let172) ; native 104
(assert let171) ; native 105
(assert let170) ; native 106
(assert let169) ; native 107
(assert let167) ; native 108
(assert let166) ; native 109
(assert let165) ; native 110
(assert let164) ; native 111
(assert let163) ; native 112
(assert let162) ; native 113
(assert let161) ; native 114
(assert let160) ; native 115
(assert let159) ; native 116
(assert let158) ; native 117
(assert let157) ; native 118
(assert let156) ; native 119
(assert (not let155)) ; native 120
; algebraic part
(assert (eqmodP1 let149!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let143!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let137!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let131!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let125!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let119!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let113!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let107!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let101!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let95!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let89!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let83!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let150!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let144!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let138!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let132!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let126!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let120!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let114!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let108!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let102!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let96!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let90!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let84!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (not (eqmodP1 let154!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 120
(check-sat)
(exit)
