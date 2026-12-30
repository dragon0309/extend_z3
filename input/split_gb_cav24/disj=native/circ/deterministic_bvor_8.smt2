; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 128)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit7)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit7)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 64)
(define-fun let13 () Int b_def_2_bit6)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit6)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 32)
(define-fun let24 () Int b_def_2_bit5)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit5)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 16)
(define-fun let35 () Int b_def_2_bit4)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit4)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 8)
(define-fun let46 () Int b_def_2_bit3)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit3)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 4)
(define-fun let57 () Int b_def_2_bit2)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit2)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 2)
(define-fun let68 () Int b_def_2_bit1)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit1)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int b_def_2_bit0)
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (+ let79 let1))
(define-fun let81 () Int a_def_2_bit0)
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let82 let1))
(define-fun let84 () Int (* let83 let80))
(define-fun let85 () Int (- let84))
(define-fun let86 () Int (+ let85 let1))
(define-fun let87 () Int (+ let86 let77 let66 let55 let44 let33 let22 let11))
(define-fun let88 () Int b_def_1_bit7)
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let89 let1))
(define-fun let91 () Int a_def_1_bit7)
(define-fun let92 () Int (- let91))
(define-fun let93 () Int (+ let92 let1))
(define-fun let94 () Int (* let93 let90))
(define-fun let95 () Int (- let94))
(define-fun let96 () Int (+ let95 let1))
(define-fun let97 () Int (* let96 let0))
(define-fun let98 () Int b_def_1_bit6)
(define-fun let99 () Int (- let98))
(define-fun let100 () Int (+ let99 let1))
(define-fun let101 () Int a_def_1_bit6)
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let102 let1))
(define-fun let104 () Int (* let103 let100))
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let105 let1))
(define-fun let107 () Int (* let106 let12))
(define-fun let108 () Int b_def_1_bit5)
(define-fun let109 () Int (- let108))
(define-fun let110 () Int (+ let109 let1))
(define-fun let111 () Int a_def_1_bit5)
(define-fun let112 () Int (- let111))
(define-fun let113 () Int (+ let112 let1))
(define-fun let114 () Int (* let113 let110))
(define-fun let115 () Int (- let114))
(define-fun let116 () Int (+ let115 let1))
(define-fun let117 () Int (* let116 let23))
(define-fun let118 () Int b_def_1_bit4)
(define-fun let119 () Int (- let118))
(define-fun let120 () Int (+ let119 let1))
(define-fun let121 () Int a_def_1_bit4)
(define-fun let122 () Int (- let121))
(define-fun let123 () Int (+ let122 let1))
(define-fun let124 () Int (* let123 let120))
(define-fun let125 () Int (- let124))
(define-fun let126 () Int (+ let125 let1))
(define-fun let127 () Int (* let126 let34))
(define-fun let128 () Int b_def_1_bit3)
(define-fun let129 () Int (- let128))
(define-fun let130 () Int (+ let129 let1))
(define-fun let131 () Int a_def_1_bit3)
(define-fun let132 () Int (- let131))
(define-fun let133 () Int (+ let132 let1))
(define-fun let134 () Int (* let133 let130))
(define-fun let135 () Int (- let134))
(define-fun let136 () Int (+ let135 let1))
(define-fun let137 () Int (* let136 let45))
(define-fun let138 () Int b_def_1_bit2)
(define-fun let139 () Int (- let138))
(define-fun let140 () Int (+ let139 let1))
(define-fun let141 () Int a_def_1_bit2)
(define-fun let142 () Int (- let141))
(define-fun let143 () Int (+ let142 let1))
(define-fun let144 () Int (* let143 let140))
(define-fun let145 () Int (- let144))
(define-fun let146 () Int (+ let145 let1))
(define-fun let147 () Int (* let146 let56))
(define-fun let148 () Int b_def_1_bit1)
(define-fun let149 () Int (- let148))
(define-fun let150 () Int (+ let149 let1))
(define-fun let151 () Int a_def_1_bit1)
(define-fun let152 () Int (- let151))
(define-fun let153 () Int (+ let152 let1))
(define-fun let154 () Int (* let153 let150))
(define-fun let155 () Int (- let154))
(define-fun let156 () Int (+ let155 let1))
(define-fun let157 () Int (* let156 let67))
(define-fun let158 () Int b_def_1_bit0)
(define-fun let159 () Int (- let158))
(define-fun let160 () Int (+ let159 let1))
(define-fun let161 () Int a_def_1_bit0)
(define-fun let162 () Int (- let161))
(define-fun let163 () Int (+ let162 let1))
(define-fun let164 () Int (* let163 let160))
(define-fun let165 () Int (- let164))
(define-fun let166 () Int (+ let165 let1))
(define-fun let167 () Int (+ let166 let157 let147 let137 let127 let117 let107 let97))
(define-fun let168 () Bool (= (mod (- let167 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Bool (= (mod (- let88 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Bool (= (mod (- let98 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Bool (= (mod (- let108 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Bool (= (mod (- let118 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Bool (= (mod (- let128 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Bool (= (mod (- let138 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Bool (= (mod (- let148 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Bool (= (mod (- let158 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Bool (and let176 let175 let174 let173 let172 let171 let170 let169))
(define-fun let178 () Bool (= (mod (- let91 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Bool (= (mod (- let101 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Bool (= (mod (- let111 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Bool (= (mod (- let121 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Bool (= (mod (- let131 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Bool (= (mod (- let141 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Bool (= (mod (- let151 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Bool (= (mod (- let161 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Bool (and let185 let184 let183 let182 let181 let180 let179 let178))
(define-fun let187 () Bool (and let186 let177))
(define-fun let188 () Bool (=> let187 let168))
(define-fun let189 () Bool (not let188))
(define-fun let161!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let81!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let151!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let141!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let131!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let121!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let111!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let101!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let91!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let158!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let78!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let148!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let138!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let128!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let118!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let108!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let98!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let88!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let162!p () (Poly Int) (PNeg let161!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let163!p () (Poly Int) (PAdd let162!p let1!p))
(define-fun let159!p () (Poly Int) (PNeg let158!p))
(define-fun let160!p () (Poly Int) (PAdd let159!p let1!p))
(define-fun let164!p () (Poly Int) (PMul let163!p let160!p))
(define-fun let165!p () (Poly Int) (PNeg let164!p))
(define-fun let166!p () (Poly Int) (PAdd let165!p let1!p))
(define-fun let152!p () (Poly Int) (PNeg let151!p))
(define-fun let153!p () (Poly Int) (PAdd let152!p let1!p))
(define-fun let149!p () (Poly Int) (PNeg let148!p))
(define-fun let150!p () (Poly Int) (PAdd let149!p let1!p))
(define-fun let154!p () (Poly Int) (PMul let153!p let150!p))
(define-fun let155!p () (Poly Int) (PNeg let154!p))
(define-fun let156!p () (Poly Int) (PAdd let155!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 2))
(define-fun let157!p () (Poly Int) (PMul let156!p let67!p))
(define-fun let142!p () (Poly Int) (PNeg let141!p))
(define-fun let143!p () (Poly Int) (PAdd let142!p let1!p))
(define-fun let139!p () (Poly Int) (PNeg let138!p))
(define-fun let140!p () (Poly Int) (PAdd let139!p let1!p))
(define-fun let144!p () (Poly Int) (PMul let143!p let140!p))
(define-fun let145!p () (Poly Int) (PNeg let144!p))
(define-fun let146!p () (Poly Int) (PAdd let145!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 4))
(define-fun let147!p () (Poly Int) (PMul let146!p let56!p))
(define-fun let132!p () (Poly Int) (PNeg let131!p))
(define-fun let133!p () (Poly Int) (PAdd let132!p let1!p))
(define-fun let129!p () (Poly Int) (PNeg let128!p))
(define-fun let130!p () (Poly Int) (PAdd let129!p let1!p))
(define-fun let134!p () (Poly Int) (PMul let133!p let130!p))
(define-fun let135!p () (Poly Int) (PNeg let134!p))
(define-fun let136!p () (Poly Int) (PAdd let135!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 8))
(define-fun let137!p () (Poly Int) (PMul let136!p let45!p))
(define-fun let122!p () (Poly Int) (PNeg let121!p))
(define-fun let123!p () (Poly Int) (PAdd let122!p let1!p))
(define-fun let119!p () (Poly Int) (PNeg let118!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let1!p))
(define-fun let124!p () (Poly Int) (PMul let123!p let120!p))
(define-fun let125!p () (Poly Int) (PNeg let124!p))
(define-fun let126!p () (Poly Int) (PAdd let125!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 16))
(define-fun let127!p () (Poly Int) (PMul let126!p let34!p))
(define-fun let112!p () (Poly Int) (PNeg let111!p))
(define-fun let113!p () (Poly Int) (PAdd let112!p let1!p))
(define-fun let109!p () (Poly Int) (PNeg let108!p))
(define-fun let110!p () (Poly Int) (PAdd let109!p let1!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let110!p))
(define-fun let115!p () (Poly Int) (PNeg let114!p))
(define-fun let116!p () (Poly Int) (PAdd let115!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 32))
(define-fun let117!p () (Poly Int) (PMul let116!p let23!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let1!p))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let100!p () (Poly Int) (PAdd let99!p let1!p))
(define-fun let104!p () (Poly Int) (PMul let103!p let100!p))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 64))
(define-fun let107!p () (Poly Int) (PMul let106!p let12!p))
(define-fun let92!p () (Poly Int) (PNeg let91!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let1!p))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let1!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let90!p))
(define-fun let95!p () (Poly Int) (PNeg let94!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 128))
(define-fun let97!p () (Poly Int) (PMul let96!p let0!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let166!p let157!p) let147!p) let137!p) let127!p) let117!p) let107!p) let97!p))
(define-fun let82!p () (Poly Int) (PNeg let81!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let1!p))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let80!p () (Poly Int) (PAdd let79!p let1!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let80!p))
(define-fun let85!p () (Poly Int) (PNeg let84!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let1!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let1!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let1!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let70!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let1!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let67!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let1!p))
(define-fun let58!p () (Poly Int) (PNeg let57!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let1!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let59!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let1!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let56!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let1!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let45!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let1!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let34!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let23!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let1!p))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let1!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let12!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let86!p let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit7 0)) ; native 0
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit7 0)) ; native 2
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit6 0)) ; native 4
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit6 0)) ; native 6
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit5 0)) ; native 8
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit5 0)) ; native 10
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit4 0)) ; native 12
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit4 0)) ; native 14
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit3 0)) ; native 16
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit3 0)) ; native 18
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit2 0)) ; native 20
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit2 0)) ; native 22
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit1 0)) ; native 24
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit1 0)) ; native 26
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit0 0)) ; native 28
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit0 0)) ; native 30
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_1_bit7 0)) ; native 32
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit7 0)) ; native 34
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_1_bit6 0)) ; native 36
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit6 0)) ; native 38
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_1_bit5 0)) ; native 40
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit5 0)) ; native 42
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_1_bit4 0)) ; native 44
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit4 0)) ; native 46
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_1_bit3 0)) ; native 48
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit3 0)) ; native 50
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_1_bit2 0)) ; native 52
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit2 0)) ; native 54
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_1_bit1 0)) ; native 56
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit1 0)) ; native 58
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_1_bit0 0)) ; native 60
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit0 0)) ; native 62
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let185) ; native 64
(assert let184) ; native 65
(assert let183) ; native 66
(assert let182) ; native 67
(assert let181) ; native 68
(assert let180) ; native 69
(assert let179) ; native 70
(assert let178) ; native 71
(assert let176) ; native 72
(assert let175) ; native 73
(assert let174) ; native 74
(assert let173) ; native 75
(assert let172) ; native 76
(assert let171) ; native 77
(assert let170) ; native 78
(assert let169) ; native 79
(assert (not let168)) ; native 80
; algebraic part
(assert (eqmodP1 let161!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let151!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let141!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let131!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let121!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let111!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let101!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let91!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let158!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let148!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let138!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let128!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let118!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let108!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let98!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let88!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (not (eqmodP1 let167!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 80
(check-sat)
(exit)
