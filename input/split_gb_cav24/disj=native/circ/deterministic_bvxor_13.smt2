; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 26/26/26/26 disj 0/0/0/0 neg 1/1/1/1 other 104/0/104/0; selectors 0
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
(declare-fun a_def_2_bit12 () Int)
(declare-fun b_def_2_bit12 () Int)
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
(declare-fun a_def_1_bit12 () Int)
(declare-fun b_def_1_bit12 () Int)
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
(define-fun let0 () Int 4096)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit12)
(define-fun let3 () Int b_def_2_bit12)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 2048)
(define-fun let9 () Int a_def_2_bit11)
(define-fun let10 () Int b_def_2_bit11)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 1024)
(define-fun let16 () Int a_def_2_bit10)
(define-fun let17 () Int b_def_2_bit10)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 512)
(define-fun let23 () Int a_def_2_bit9)
(define-fun let24 () Int b_def_2_bit9)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 256)
(define-fun let30 () Int a_def_2_bit8)
(define-fun let31 () Int b_def_2_bit8)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 128)
(define-fun let37 () Int a_def_2_bit7)
(define-fun let38 () Int b_def_2_bit7)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 64)
(define-fun let44 () Int a_def_2_bit6)
(define-fun let45 () Int b_def_2_bit6)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 32)
(define-fun let51 () Int a_def_2_bit5)
(define-fun let52 () Int b_def_2_bit5)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 16)
(define-fun let58 () Int a_def_2_bit4)
(define-fun let59 () Int b_def_2_bit4)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 8)
(define-fun let65 () Int a_def_2_bit3)
(define-fun let66 () Int b_def_2_bit3)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int 4)
(define-fun let72 () Int a_def_2_bit2)
(define-fun let73 () Int b_def_2_bit2)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Int a_def_2_bit1)
(define-fun let79 () Int b_def_2_bit1)
(define-fun let80 () Int (* let79 let78 let1))
(define-fun let81 () Int (- let80))
(define-fun let82 () Int (+ let79 let78 let81))
(define-fun let83 () Int (* let82 let1))
(define-fun let84 () Int a_def_2_bit0)
(define-fun let85 () Int b_def_2_bit0)
(define-fun let86 () Int (* let85 let84 let1))
(define-fun let87 () Int (- let86))
(define-fun let88 () Int (+ let85 let84 let87))
(define-fun let89 () Int (+ let88 let83 let77 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let90 () Int a_def_1_bit12)
(define-fun let91 () Int b_def_1_bit12)
(define-fun let92 () Int (* let91 let90 let1))
(define-fun let93 () Int (- let92))
(define-fun let94 () Int (+ let91 let90 let93))
(define-fun let95 () Int (* let94 let0))
(define-fun let96 () Int a_def_1_bit11)
(define-fun let97 () Int b_def_1_bit11)
(define-fun let98 () Int (* let97 let96 let1))
(define-fun let99 () Int (- let98))
(define-fun let100 () Int (+ let97 let96 let99))
(define-fun let101 () Int (* let100 let8))
(define-fun let102 () Int a_def_1_bit10)
(define-fun let103 () Int b_def_1_bit10)
(define-fun let104 () Int (* let103 let102 let1))
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let103 let102 let105))
(define-fun let107 () Int (* let106 let15))
(define-fun let108 () Int a_def_1_bit9)
(define-fun let109 () Int b_def_1_bit9)
(define-fun let110 () Int (* let109 let108 let1))
(define-fun let111 () Int (- let110))
(define-fun let112 () Int (+ let109 let108 let111))
(define-fun let113 () Int (* let112 let22))
(define-fun let114 () Int a_def_1_bit8)
(define-fun let115 () Int b_def_1_bit8)
(define-fun let116 () Int (* let115 let114 let1))
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (+ let115 let114 let117))
(define-fun let119 () Int (* let118 let29))
(define-fun let120 () Int a_def_1_bit7)
(define-fun let121 () Int b_def_1_bit7)
(define-fun let122 () Int (* let121 let120 let1))
(define-fun let123 () Int (- let122))
(define-fun let124 () Int (+ let121 let120 let123))
(define-fun let125 () Int (* let124 let36))
(define-fun let126 () Int a_def_1_bit6)
(define-fun let127 () Int b_def_1_bit6)
(define-fun let128 () Int (* let127 let126 let1))
(define-fun let129 () Int (- let128))
(define-fun let130 () Int (+ let127 let126 let129))
(define-fun let131 () Int (* let130 let43))
(define-fun let132 () Int a_def_1_bit5)
(define-fun let133 () Int b_def_1_bit5)
(define-fun let134 () Int (* let133 let132 let1))
(define-fun let135 () Int (- let134))
(define-fun let136 () Int (+ let133 let132 let135))
(define-fun let137 () Int (* let136 let50))
(define-fun let138 () Int a_def_1_bit4)
(define-fun let139 () Int b_def_1_bit4)
(define-fun let140 () Int (* let139 let138 let1))
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (+ let139 let138 let141))
(define-fun let143 () Int (* let142 let57))
(define-fun let144 () Int a_def_1_bit3)
(define-fun let145 () Int b_def_1_bit3)
(define-fun let146 () Int (* let145 let144 let1))
(define-fun let147 () Int (- let146))
(define-fun let148 () Int (+ let145 let144 let147))
(define-fun let149 () Int (* let148 let64))
(define-fun let150 () Int a_def_1_bit2)
(define-fun let151 () Int b_def_1_bit2)
(define-fun let152 () Int (* let151 let150 let1))
(define-fun let153 () Int (- let152))
(define-fun let154 () Int (+ let151 let150 let153))
(define-fun let155 () Int (* let154 let71))
(define-fun let156 () Int a_def_1_bit1)
(define-fun let157 () Int b_def_1_bit1)
(define-fun let158 () Int (* let157 let156 let1))
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (+ let157 let156 let159))
(define-fun let161 () Int (* let160 let1))
(define-fun let162 () Int a_def_1_bit0)
(define-fun let163 () Int b_def_1_bit0)
(define-fun let164 () Int (* let163 let162 let1))
(define-fun let165 () Int (- let164))
(define-fun let166 () Int (+ let163 let162 let165))
(define-fun let167 () Int (+ let166 let161 let155 let149 let143 let137 let131 let125 let119 let113 let107 let101 let95))
(define-fun let168 () Bool (= (mod (- let167 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Bool (= (mod (- let91 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Bool (= (mod (- let97 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Bool (= (mod (- let103 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Bool (= (mod (- let109 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Bool (= (mod (- let115 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Bool (= (mod (- let121 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Bool (= (mod (- let127 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (= (mod (- let133 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Bool (= (mod (- let139 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Bool (= (mod (- let145 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Bool (= (mod (- let151 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Bool (= (mod (- let157 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Bool (= (mod (- let163 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Bool (and let181 let180 let179 let178 let177 let176 let175 let174 let173 let172 let171 let170 let169))
(define-fun let183 () Bool (= (mod (- let90 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Bool (= (mod (- let96 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Bool (= (mod (- let102 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Bool (= (mod (- let108 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Bool (= (mod (- let114 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Bool (= (mod (- let120 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Bool (= (mod (- let126 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Bool (= (mod (- let132 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Bool (= (mod (- let138 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Bool (= (mod (- let144 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Bool (= (mod (- let150 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Bool (= (mod (- let156 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (= (mod (- let162 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Bool (and let195 let194 let193 let192 let191 let190 let189 let188 let187 let186 let185 let184 let183))
(define-fun let197 () Bool (and let196 let182))
(define-fun let198 () Bool (=> let197 let168))
(define-fun let199 () Bool (not let198))
(define-fun let162!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let84!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let156!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let78!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let150!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let144!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let138!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let132!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let126!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let120!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let114!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let108!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let102!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let96!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let90!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let163!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let85!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let157!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let151!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let73!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let145!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let139!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let133!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let127!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let121!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let115!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let109!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let103!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let97!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let91!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let164!p () (Poly Int) (PMul (PMul let163!p let162!p) let1!p))
(define-fun let165!p () (Poly Int) (PNeg let164!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd let163!p let162!p) let165!p))
(define-fun let158!p () (Poly Int) (PMul (PMul let157!p let156!p) let1!p))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let160!p () (Poly Int) (PAdd (PAdd let157!p let156!p) let159!p))
(define-fun let161!p () (Poly Int) (PMul let160!p let1!p))
(define-fun let152!p () (Poly Int) (PMul (PMul let151!p let150!p) let1!p))
(define-fun let153!p () (Poly Int) (PNeg let152!p))
(define-fun let154!p () (Poly Int) (PAdd (PAdd let151!p let150!p) let153!p))
(define-fun let71!p () (Poly Int) (PConst 4))
(define-fun let155!p () (Poly Int) (PMul let154!p let71!p))
(define-fun let146!p () (Poly Int) (PMul (PMul let145!p let144!p) let1!p))
(define-fun let147!p () (Poly Int) (PNeg let146!p))
(define-fun let148!p () (Poly Int) (PAdd (PAdd let145!p let144!p) let147!p))
(define-fun let64!p () (Poly Int) (PConst 8))
(define-fun let149!p () (Poly Int) (PMul let148!p let64!p))
(define-fun let140!p () (Poly Int) (PMul (PMul let139!p let138!p) let1!p))
(define-fun let141!p () (Poly Int) (PNeg let140!p))
(define-fun let142!p () (Poly Int) (PAdd (PAdd let139!p let138!p) let141!p))
(define-fun let57!p () (Poly Int) (PConst 16))
(define-fun let143!p () (Poly Int) (PMul let142!p let57!p))
(define-fun let134!p () (Poly Int) (PMul (PMul let133!p let132!p) let1!p))
(define-fun let135!p () (Poly Int) (PNeg let134!p))
(define-fun let136!p () (Poly Int) (PAdd (PAdd let133!p let132!p) let135!p))
(define-fun let50!p () (Poly Int) (PConst 32))
(define-fun let137!p () (Poly Int) (PMul let136!p let50!p))
(define-fun let128!p () (Poly Int) (PMul (PMul let127!p let126!p) let1!p))
(define-fun let129!p () (Poly Int) (PNeg let128!p))
(define-fun let130!p () (Poly Int) (PAdd (PAdd let127!p let126!p) let129!p))
(define-fun let43!p () (Poly Int) (PConst 64))
(define-fun let131!p () (Poly Int) (PMul let130!p let43!p))
(define-fun let122!p () (Poly Int) (PMul (PMul let121!p let120!p) let1!p))
(define-fun let123!p () (Poly Int) (PNeg let122!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd let121!p let120!p) let123!p))
(define-fun let36!p () (Poly Int) (PConst 128))
(define-fun let125!p () (Poly Int) (PMul let124!p let36!p))
(define-fun let116!p () (Poly Int) (PMul (PMul let115!p let114!p) let1!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd let115!p let114!p) let117!p))
(define-fun let29!p () (Poly Int) (PConst 256))
(define-fun let119!p () (Poly Int) (PMul let118!p let29!p))
(define-fun let110!p () (Poly Int) (PMul (PMul let109!p let108!p) let1!p))
(define-fun let111!p () (Poly Int) (PNeg let110!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd let109!p let108!p) let111!p))
(define-fun let22!p () (Poly Int) (PConst 512))
(define-fun let113!p () (Poly Int) (PMul let112!p let22!p))
(define-fun let104!p () (Poly Int) (PMul (PMul let103!p let102!p) let1!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let103!p let102!p) let105!p))
(define-fun let15!p () (Poly Int) (PConst 1024))
(define-fun let107!p () (Poly Int) (PMul let106!p let15!p))
(define-fun let98!p () (Poly Int) (PMul (PMul let97!p let96!p) let1!p))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let100!p () (Poly Int) (PAdd (PAdd let97!p let96!p) let99!p))
(define-fun let8!p () (Poly Int) (PConst 2048))
(define-fun let101!p () (Poly Int) (PMul let100!p let8!p))
(define-fun let92!p () (Poly Int) (PMul (PMul let91!p let90!p) let1!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let94!p () (Poly Int) (PAdd (PAdd let91!p let90!p) let93!p))
(define-fun let0!p () (Poly Int) (PConst 4096))
(define-fun let95!p () (Poly Int) (PMul let94!p let0!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let166!p let161!p) let155!p) let149!p) let143!p) let137!p) let131!p) let125!p) let119!p) let113!p) let107!p) let101!p) let95!p))
(define-fun let86!p () (Poly Int) (PMul (PMul let85!p let84!p) let1!p))
(define-fun let87!p () (Poly Int) (PNeg let86!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let85!p let84!p) let87!p))
(define-fun let80!p () (Poly Int) (PMul (PMul let79!p let78!p) let1!p))
(define-fun let81!p () (Poly Int) (PNeg let80!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd let79!p let78!p) let81!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let1!p))
(define-fun let74!p () (Poly Int) (PMul (PMul let73!p let72!p) let1!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd let73!p let72!p) let75!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let71!p))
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
(define-fun let89!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let88!p let83!p) let77!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit12 0)) ; native 0
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit12 0)) ; native 2
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit11 0)) ; native 4
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit11 0)) ; native 6
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit10 0)) ; native 8
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit10 0)) ; native 10
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit9 0)) ; native 12
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit9 0)) ; native 14
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit8 0)) ; native 16
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit8 0)) ; native 18
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit7 0)) ; native 20
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit7 0)) ; native 22
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit6 0)) ; native 24
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit6 0)) ; native 26
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit5 0)) ; native 28
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit5 0)) ; native 30
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit4 0)) ; native 32
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit4 0)) ; native 34
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit3 0)) ; native 36
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit3 0)) ; native 38
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit2 0)) ; native 40
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit2 0)) ; native 42
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit1 0)) ; native 44
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit1 0)) ; native 46
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit0 0)) ; native 48
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_2_bit0 0)) ; native 50
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit12 0)) ; native 52
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit12 0)) ; native 54
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit11 0)) ; native 56
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit11 0)) ; native 58
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit10 0)) ; native 60
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit10 0)) ; native 62
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_1_bit9 0)) ; native 64
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit9 0)) ; native 66
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_1_bit8 0)) ; native 68
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit8 0)) ; native 70
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_1_bit7 0)) ; native 72
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_bit7 0)) ; native 74
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_1_bit6 0)) ; native 76
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_1_bit6 0)) ; native 78
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_1_bit5 0)) ; native 80
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_1_bit5 0)) ; native 82
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_1_bit4 0)) ; native 84
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_1_bit4 0)) ; native 86
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_1_bit3 0)) ; native 88
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_1_bit3 0)) ; native 90
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_1_bit2 0)) ; native 92
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_1_bit2 0)) ; native 94
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_1_bit1 0)) ; native 96
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= b_def_1_bit1 0)) ; native 98
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_1_bit0 0)) ; native 100
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= b_def_1_bit0 0)) ; native 102
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert let195) ; native 104
(assert let194) ; native 105
(assert let193) ; native 106
(assert let192) ; native 107
(assert let191) ; native 108
(assert let190) ; native 109
(assert let189) ; native 110
(assert let188) ; native 111
(assert let187) ; native 112
(assert let186) ; native 113
(assert let185) ; native 114
(assert let184) ; native 115
(assert let183) ; native 116
(assert let181) ; native 117
(assert let180) ; native 118
(assert let179) ; native 119
(assert let178) ; native 120
(assert let177) ; native 121
(assert let176) ; native 122
(assert let175) ; native 123
(assert let174) ; native 124
(assert let173) ; native 125
(assert let172) ; native 126
(assert let171) ; native 127
(assert let170) ; native 128
(assert let169) ; native 129
(assert (not let168)) ; native 130
; algebraic part
(assert (eqmodP1 let162!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let156!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let150!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let144!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let138!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let132!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let126!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let120!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let114!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let108!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let102!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let96!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let90!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let163!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let157!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let151!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let145!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let139!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let133!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let127!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let121!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let115!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let109!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let103!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let97!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let91!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (not (eqmodP1 let167!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 130
(check-sat)
(exit)
