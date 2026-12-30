; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 80/0/80/0; selectors 0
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
(define-fun let0 () Int 512)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit9)
(define-fun let3 () Int b_def_2_bit9)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 256)
(define-fun let9 () Int a_def_2_bit8)
(define-fun let10 () Int b_def_2_bit8)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 128)
(define-fun let16 () Int a_def_2_bit7)
(define-fun let17 () Int b_def_2_bit7)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 64)
(define-fun let23 () Int a_def_2_bit6)
(define-fun let24 () Int b_def_2_bit6)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 32)
(define-fun let30 () Int a_def_2_bit5)
(define-fun let31 () Int b_def_2_bit5)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 16)
(define-fun let37 () Int a_def_2_bit4)
(define-fun let38 () Int b_def_2_bit4)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 8)
(define-fun let44 () Int a_def_2_bit3)
(define-fun let45 () Int b_def_2_bit3)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 4)
(define-fun let51 () Int a_def_2_bit2)
(define-fun let52 () Int b_def_2_bit2)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int a_def_2_bit1)
(define-fun let58 () Int b_def_2_bit1)
(define-fun let59 () Int (* let58 let57 let1))
(define-fun let60 () Int (- let59))
(define-fun let61 () Int (+ let58 let57 let60))
(define-fun let62 () Int (* let61 let1))
(define-fun let63 () Int a_def_2_bit0)
(define-fun let64 () Int b_def_2_bit0)
(define-fun let65 () Int (* let64 let63 let1))
(define-fun let66 () Int (- let65))
(define-fun let67 () Int (+ let64 let63 let66))
(define-fun let68 () Int (+ let67 let62 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let69 () Int a_def_1_bit9)
(define-fun let70 () Int b_def_1_bit9)
(define-fun let71 () Int (* let70 let69 let1))
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let70 let69 let72))
(define-fun let74 () Int (* let73 let0))
(define-fun let75 () Int a_def_1_bit8)
(define-fun let76 () Int b_def_1_bit8)
(define-fun let77 () Int (* let76 let75 let1))
(define-fun let78 () Int (- let77))
(define-fun let79 () Int (+ let76 let75 let78))
(define-fun let80 () Int (* let79 let8))
(define-fun let81 () Int a_def_1_bit7)
(define-fun let82 () Int b_def_1_bit7)
(define-fun let83 () Int (* let82 let81 let1))
(define-fun let84 () Int (- let83))
(define-fun let85 () Int (+ let82 let81 let84))
(define-fun let86 () Int (* let85 let15))
(define-fun let87 () Int a_def_1_bit6)
(define-fun let88 () Int b_def_1_bit6)
(define-fun let89 () Int (* let88 let87 let1))
(define-fun let90 () Int (- let89))
(define-fun let91 () Int (+ let88 let87 let90))
(define-fun let92 () Int (* let91 let22))
(define-fun let93 () Int a_def_1_bit5)
(define-fun let94 () Int b_def_1_bit5)
(define-fun let95 () Int (* let94 let93 let1))
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let94 let93 let96))
(define-fun let98 () Int (* let97 let29))
(define-fun let99 () Int a_def_1_bit4)
(define-fun let100 () Int b_def_1_bit4)
(define-fun let101 () Int (* let100 let99 let1))
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let100 let99 let102))
(define-fun let104 () Int (* let103 let36))
(define-fun let105 () Int a_def_1_bit3)
(define-fun let106 () Int b_def_1_bit3)
(define-fun let107 () Int (* let106 let105 let1))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int (+ let106 let105 let108))
(define-fun let110 () Int (* let109 let43))
(define-fun let111 () Int a_def_1_bit2)
(define-fun let112 () Int b_def_1_bit2)
(define-fun let113 () Int (* let112 let111 let1))
(define-fun let114 () Int (- let113))
(define-fun let115 () Int (+ let112 let111 let114))
(define-fun let116 () Int (* let115 let50))
(define-fun let117 () Int a_def_1_bit1)
(define-fun let118 () Int b_def_1_bit1)
(define-fun let119 () Int (* let118 let117 let1))
(define-fun let120 () Int (- let119))
(define-fun let121 () Int (+ let118 let117 let120))
(define-fun let122 () Int (* let121 let1))
(define-fun let123 () Int a_def_1_bit0)
(define-fun let124 () Int b_def_1_bit0)
(define-fun let125 () Int (* let124 let123 let1))
(define-fun let126 () Int (- let125))
(define-fun let127 () Int (+ let124 let123 let126))
(define-fun let128 () Int (+ let127 let122 let116 let110 let104 let98 let92 let86 let80 let74))
(define-fun let129 () Bool (= (mod (- let128 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (= (mod (- let70 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (= (mod (- let76 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Bool (= (mod (- let82 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (= (mod (- let88 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Bool (= (mod (- let94 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Bool (= (mod (- let100 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Bool (= (mod (- let106 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Bool (= (mod (- let112 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Bool (= (mod (- let118 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Bool (= (mod (- let124 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Bool (and let139 let138 let137 let136 let135 let134 let133 let132 let131 let130))
(define-fun let141 () Bool (= (mod (- let69 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Bool (= (mod (- let75 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Bool (= (mod (- let81 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Bool (= (mod (- let87 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Bool (= (mod (- let93 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Bool (= (mod (- let99 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Bool (= (mod (- let105 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Bool (= (mod (- let111 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Bool (= (mod (- let117 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Bool (= (mod (- let123 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Bool (and let150 let149 let148 let147 let146 let145 let144 let143 let142 let141))
(define-fun let152 () Bool (and let151 let140))
(define-fun let153 () Bool (=> let152 let129))
(define-fun let154 () Bool (not let153))
(define-fun let123!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let63!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let117!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let57!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let111!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let105!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let99!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let93!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let87!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let81!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let75!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let69!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let124!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let64!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let118!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let58!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let112!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let106!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let100!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let94!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let88!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let82!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let76!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let70!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let125!p () (Poly Int) (PMul (PMul let124!p let123!p) let1!p))
(define-fun let126!p () (Poly Int) (PNeg let125!p))
(define-fun let127!p () (Poly Int) (PAdd (PAdd let124!p let123!p) let126!p))
(define-fun let119!p () (Poly Int) (PMul (PMul let118!p let117!p) let1!p))
(define-fun let120!p () (Poly Int) (PNeg let119!p))
(define-fun let121!p () (Poly Int) (PAdd (PAdd let118!p let117!p) let120!p))
(define-fun let122!p () (Poly Int) (PMul let121!p let1!p))
(define-fun let113!p () (Poly Int) (PMul (PMul let112!p let111!p) let1!p))
(define-fun let114!p () (Poly Int) (PNeg let113!p))
(define-fun let115!p () (Poly Int) (PAdd (PAdd let112!p let111!p) let114!p))
(define-fun let50!p () (Poly Int) (PConst 4))
(define-fun let116!p () (Poly Int) (PMul let115!p let50!p))
(define-fun let107!p () (Poly Int) (PMul (PMul let106!p let105!p) let1!p))
(define-fun let108!p () (Poly Int) (PNeg let107!p))
(define-fun let109!p () (Poly Int) (PAdd (PAdd let106!p let105!p) let108!p))
(define-fun let43!p () (Poly Int) (PConst 8))
(define-fun let110!p () (Poly Int) (PMul let109!p let43!p))
(define-fun let101!p () (Poly Int) (PMul (PMul let100!p let99!p) let1!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let103!p () (Poly Int) (PAdd (PAdd let100!p let99!p) let102!p))
(define-fun let36!p () (Poly Int) (PConst 16))
(define-fun let104!p () (Poly Int) (PMul let103!p let36!p))
(define-fun let95!p () (Poly Int) (PMul (PMul let94!p let93!p) let1!p))
(define-fun let96!p () (Poly Int) (PNeg let95!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let94!p let93!p) let96!p))
(define-fun let29!p () (Poly Int) (PConst 32))
(define-fun let98!p () (Poly Int) (PMul let97!p let29!p))
(define-fun let89!p () (Poly Int) (PMul (PMul let88!p let87!p) let1!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let91!p () (Poly Int) (PAdd (PAdd let88!p let87!p) let90!p))
(define-fun let22!p () (Poly Int) (PConst 64))
(define-fun let92!p () (Poly Int) (PMul let91!p let22!p))
(define-fun let83!p () (Poly Int) (PMul (PMul let82!p let81!p) let1!p))
(define-fun let84!p () (Poly Int) (PNeg let83!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd let82!p let81!p) let84!p))
(define-fun let15!p () (Poly Int) (PConst 128))
(define-fun let86!p () (Poly Int) (PMul let85!p let15!p))
(define-fun let77!p () (Poly Int) (PMul (PMul let76!p let75!p) let1!p))
(define-fun let78!p () (Poly Int) (PNeg let77!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let76!p let75!p) let78!p))
(define-fun let8!p () (Poly Int) (PConst 256))
(define-fun let80!p () (Poly Int) (PMul let79!p let8!p))
(define-fun let71!p () (Poly Int) (PMul (PMul let70!p let69!p) let1!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let73!p () (Poly Int) (PAdd (PAdd let70!p let69!p) let72!p))
(define-fun let0!p () (Poly Int) (PConst 512))
(define-fun let74!p () (Poly Int) (PMul let73!p let0!p))
(define-fun let128!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let127!p let122!p) let116!p) let110!p) let104!p) let98!p) let92!p) let86!p) let80!p) let74!p))
(define-fun let65!p () (Poly Int) (PMul (PMul let64!p let63!p) let1!p))
(define-fun let66!p () (Poly Int) (PNeg let65!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd let64!p let63!p) let66!p))
(define-fun let59!p () (Poly Int) (PMul (PMul let58!p let57!p) let1!p))
(define-fun let60!p () (Poly Int) (PNeg let59!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd let58!p let57!p) let60!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let1!p))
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
(define-fun let68!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let67!p let62!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit9 0)) ; native 0
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit9 0)) ; native 2
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit8 0)) ; native 4
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit8 0)) ; native 6
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit7 0)) ; native 8
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit7 0)) ; native 10
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit6 0)) ; native 12
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit6 0)) ; native 14
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit5 0)) ; native 16
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit5 0)) ; native 18
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit4 0)) ; native 20
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit4 0)) ; native 22
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit3 0)) ; native 24
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit3 0)) ; native 26
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit2 0)) ; native 28
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit2 0)) ; native 30
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit1 0)) ; native 32
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit1 0)) ; native 34
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit0 0)) ; native 36
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit0 0)) ; native 38
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_1_bit9 0)) ; native 40
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit9 0)) ; native 42
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_1_bit8 0)) ; native 44
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit8 0)) ; native 46
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_1_bit7 0)) ; native 48
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_1_bit7 0)) ; native 50
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_1_bit6 0)) ; native 52
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_1_bit6 0)) ; native 54
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit5 0)) ; native 56
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit5 0)) ; native 58
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit4 0)) ; native 60
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit4 0)) ; native 62
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_1_bit3 0)) ; native 64
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit3 0)) ; native 66
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_1_bit2 0)) ; native 68
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit2 0)) ; native 70
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_1_bit1 0)) ; native 72
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_bit1 0)) ; native 74
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_1_bit0 0)) ; native 76
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_1_bit0 0)) ; native 78
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert let150) ; native 80
(assert let149) ; native 81
(assert let148) ; native 82
(assert let147) ; native 83
(assert let146) ; native 84
(assert let145) ; native 85
(assert let144) ; native 86
(assert let143) ; native 87
(assert let142) ; native 88
(assert let141) ; native 89
(assert let139) ; native 90
(assert let138) ; native 91
(assert let137) ; native 92
(assert let136) ; native 93
(assert let135) ; native 94
(assert let134) ; native 95
(assert let133) ; native 96
(assert let132) ; native 97
(assert let131) ; native 98
(assert let130) ; native 99
(assert (not let129)) ; native 100
; algebraic part
(assert (eqmodP1 let123!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let117!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let111!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let105!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let99!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let93!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let87!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let81!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let75!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let69!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let124!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let118!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let112!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let106!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let100!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let94!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let88!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let82!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let76!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let70!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (not (eqmodP1 let128!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 100
(check-sat)
(exit)
