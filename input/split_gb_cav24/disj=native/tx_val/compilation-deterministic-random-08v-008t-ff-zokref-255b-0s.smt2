; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-08v-008t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 48/48/48/48 disj 0/0/0/0 neg 1/1/1/1 other 84/0/84/0; selectors 0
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
(declare-fun out_alt () Int)
(declare-fun _29_alt () Int)
(declare-fun _22_alt () Int)
(declare-fun _28_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _27_alt () Int)
(declare-fun _7_alt () Int)
(declare-fun _26_alt () Int)
(declare-fun _6_alt () Int)
(declare-fun _25_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun _24_alt () Int)
(declare-fun _9_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _20_alt () Int)
(declare-fun _19_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _14_alt () Int)
(declare-fun _13_alt () Int)
(declare-fun _4_alt () Int)
(declare-fun _5_alt () Int)
(declare-fun out () Int)
(declare-fun _29 () Int)
(declare-fun _22 () Int)
(declare-fun _28 () Int)
(declare-fun _2 () Int)
(declare-fun _27 () Int)
(declare-fun _7 () Int)
(declare-fun _26 () Int)
(declare-fun _6 () Int)
(declare-fun _25 () Int)
(declare-fun _0 () Int)
(declare-fun _24 () Int)
(declare-fun _9 () Int)
(declare-fun _1 () Int)
(declare-fun _20 () Int)
(declare-fun _19 () Int)
(declare-fun _3 () Int)
(declare-fun _14 () Int)
(declare-fun _13 () Int)
(declare-fun _4 () Int)
(declare-fun _5 () Int)
(define-fun let0 () Int out_alt)
(define-fun let1 () Int _29_alt)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int _22_alt)
(define-fun let4 () Int _28_alt)
(define-fun let5 () Int (* let4 let3))
(define-fun let6 () Bool (= (mod (- let5 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let7 () Int _2_alt)
(define-fun let8 () Int _27_alt)
(define-fun let9 () Int (* let8 let7))
(define-fun let10 () Bool (= (mod (- let9 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int _7_alt)
(define-fun let12 () Int _26_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int 1)
(define-fun let16 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let17 () Int _6_alt)
(define-fun let18 () Int (* let17 let16))
(define-fun let19 () Int (+ let18 let15))
(define-fun let20 () Int _25_alt)
(define-fun let21 () Int (* let20 let19))
(define-fun let22 () Bool (= (mod (- let21 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int _0_alt)
(define-fun let24 () Int _24_alt)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Bool (= (mod (- let25 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int _9_alt)
(define-fun let28 () Int _1_alt)
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Bool (= (mod (- let29 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int _20_alt)
(define-fun let32 () Int _19_alt)
(define-fun let33 () Int (+ let32 let31))
(define-fun let34 () Int (* let33 let27))
(define-fun let35 () Bool (= (mod (- let34 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int _3_alt)
(define-fun let37 () Int (* let36 let16))
(define-fun let38 () Int (+ let37 let15))
(define-fun let39 () Int (* let38 let11))
(define-fun let40 () Bool (= (mod (- let39 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int _14_alt)
(define-fun let42 () Int _13_alt)
(define-fun let43 () Int (+ let42 let41))
(define-fun let44 () Int (* let36 let43))
(define-fun let45 () Bool (= (mod (- let44 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int _4_alt)
(define-fun let47 () Int (* let7 let46))
(define-fun let48 () Bool (= (mod (- let47 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let27 let16))
(define-fun let50 () Int (+ let28 let36 let49))
(define-fun let51 () Int (* let28 let36))
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let11 let11))
(define-fun let54 () Bool (= (mod (- let53 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (* let17 let17))
(define-fun let56 () Bool (= (mod (- let55 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int _5_alt)
(define-fun let58 () Int (* let57 let57))
(define-fun let59 () Bool (= (mod (- let58 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let46 let46))
(define-fun let61 () Bool (= (mod (- let60 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let36 let36))
(define-fun let63 () Bool (= (mod (- let62 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let7 let7))
(define-fun let65 () Bool (= (mod (- let64 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let28 let28))
(define-fun let67 () Bool (= (mod (- let66 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let23 let23))
(define-fun let69 () Bool (= (mod (- let68 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let67 let65 let63 let61 let59 let56 let54 let52 let48 let45 let40 let35 let30 let26 let22 let14 let10 let6 let2))
(define-fun let71 () Int out)
(define-fun let72 () Int _29)
(define-fun let73 () Bool (= (mod (- let72 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int _22)
(define-fun let75 () Int _28)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Bool (= (mod (- let76 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int _2)
(define-fun let79 () Int _27)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Bool (= (mod (- let80 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int _7)
(define-fun let83 () Int _26)
(define-fun let84 () Int (* let83 let82))
(define-fun let85 () Bool (= (mod (- let84 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int _6)
(define-fun let87 () Int (* let86 let16))
(define-fun let88 () Int (+ let87 let15))
(define-fun let89 () Int _25)
(define-fun let90 () Int (* let89 let88))
(define-fun let91 () Bool (= (mod (- let90 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int _0)
(define-fun let93 () Int _24)
(define-fun let94 () Int (* let93 let92))
(define-fun let95 () Bool (= (mod (- let94 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int _9)
(define-fun let97 () Int _1)
(define-fun let98 () Int (* let97 let96))
(define-fun let99 () Bool (= (mod (- let98 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int _20)
(define-fun let101 () Int _19)
(define-fun let102 () Int (+ let101 let100))
(define-fun let103 () Int (* let102 let96))
(define-fun let104 () Bool (= (mod (- let103 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int _3)
(define-fun let106 () Int (* let105 let16))
(define-fun let107 () Int (+ let106 let15))
(define-fun let108 () Int (* let107 let82))
(define-fun let109 () Bool (= (mod (- let108 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int _14)
(define-fun let111 () Int _13)
(define-fun let112 () Int (+ let111 let110))
(define-fun let113 () Int (* let105 let112))
(define-fun let114 () Bool (= (mod (- let113 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int _4)
(define-fun let116 () Int (* let78 let115))
(define-fun let117 () Bool (= (mod (- let116 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let96 let16))
(define-fun let119 () Int (+ let97 let105 let118))
(define-fun let120 () Int (* let97 let105))
(define-fun let121 () Bool (= (mod (- let120 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let82 let82))
(define-fun let123 () Bool (= (mod (- let122 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let86 let86))
(define-fun let125 () Bool (= (mod (- let124 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int _5)
(define-fun let127 () Int (* let126 let126))
(define-fun let128 () Bool (= (mod (- let127 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let115 let115))
(define-fun let130 () Bool (= (mod (- let129 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let105 let105))
(define-fun let132 () Bool (= (mod (- let131 let105) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let78 let78))
(define-fun let134 () Bool (= (mod (- let133 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let97 let97))
(define-fun let136 () Bool (= (mod (- let135 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let92 let92))
(define-fun let138 () Bool (= (mod (- let137 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Bool (and let138 let136 let134 let132 let130 let128 let125 let123 let121 let117 let114 let109 let104 let99 let95 let91 let85 let81 let77 let73))
(define-fun let140 () Bool (= (mod (- let71 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Bool (not let140))
(define-fun let142 () Bool (= (mod (- let126 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Bool (= (mod (- let97 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Bool (= (mod (- let115 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Bool (= (mod (- let78 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Bool (= (mod (- let82 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Bool (= (mod (- let105 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Bool (= (mod (- let86 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Bool (= (mod (- let92 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Bool (and let149 let148 let147 let146 let145 let144 let143 let142))
(define-fun let151 () Bool (and let150 let141 let139 let70))
(define-fun let92!p () (Poly Int) (PConst _0))
(define-fun let23!p () (Poly Int) (PConst _0_alt))
(define-fun let86!p () (Poly Int) (PConst _6))
(define-fun let17!p () (Poly Int) (PConst _6_alt))
(define-fun let105!p () (Poly Int) (PConst _3))
(define-fun let36!p () (Poly Int) (PConst _3_alt))
(define-fun let82!p () (Poly Int) (PConst _7))
(define-fun let11!p () (Poly Int) (PConst _7_alt))
(define-fun let78!p () (Poly Int) (PConst _2))
(define-fun let7!p () (Poly Int) (PConst _2_alt))
(define-fun let115!p () (Poly Int) (PConst _4))
(define-fun let46!p () (Poly Int) (PConst _4_alt))
(define-fun let97!p () (Poly Int) (PConst _1))
(define-fun let28!p () (Poly Int) (PConst _1_alt))
(define-fun let126!p () (Poly Int) (PConst _5))
(define-fun let57!p () (Poly Int) (PConst _5_alt))
(define-fun let71!p () (Poly Int) (PConst out))
(define-fun let0!p () (Poly Int) (PConst out_alt))
(define-fun let137!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let135!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let133!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let131!p () (Poly Int) (PMul let105!p let105!p))
(define-fun let129!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let127!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let124!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let122!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let120!p () (Poly Int) (PMul let97!p let105!p))
(define-fun let96!p () (Poly Int) (PConst _9))
(define-fun let16!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let118!p () (Poly Int) (PMul let96!p let16!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd let97!p let105!p) let118!p))
(define-fun let116!p () (Poly Int) (PMul let78!p let115!p))
(define-fun let111!p () (Poly Int) (PConst _13))
(define-fun let110!p () (Poly Int) (PConst _14))
(define-fun let112!p () (Poly Int) (PAdd let111!p let110!p))
(define-fun let113!p () (Poly Int) (PMul let105!p let112!p))
(define-fun let101!p () (Poly Int) (PConst _19))
(define-fun let106!p () (Poly Int) (PMul let105!p let16!p))
(define-fun let15!p () (Poly Int) (PConst 1))
(define-fun let107!p () (Poly Int) (PAdd let106!p let15!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let82!p))
(define-fun let100!p () (Poly Int) (PConst _20))
(define-fun let102!p () (Poly Int) (PAdd let101!p let100!p))
(define-fun let103!p () (Poly Int) (PMul let102!p let96!p))
(define-fun let74!p () (Poly Int) (PConst _22))
(define-fun let98!p () (Poly Int) (PMul let97!p let96!p))
(define-fun let93!p () (Poly Int) (PConst _24))
(define-fun let94!p () (Poly Int) (PMul let93!p let92!p))
(define-fun let89!p () (Poly Int) (PConst _25))
(define-fun let87!p () (Poly Int) (PMul let86!p let16!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let15!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let88!p))
(define-fun let83!p () (Poly Int) (PConst _26))
(define-fun let84!p () (Poly Int) (PMul let83!p let82!p))
(define-fun let79!p () (Poly Int) (PConst _27))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let75!p () (Poly Int) (PConst _28))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let72!p () (Poly Int) (PConst _29))
(define-fun let68!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let66!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let64!p () (Poly Int) (PMul let7!p let7!p))
(define-fun let62!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let60!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let55!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let53!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let51!p () (Poly Int) (PMul let28!p let36!p))
(define-fun let27!p () (Poly Int) (PConst _9_alt))
(define-fun let49!p () (Poly Int) (PMul let27!p let16!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd let28!p let36!p) let49!p))
(define-fun let47!p () (Poly Int) (PMul let7!p let46!p))
(define-fun let42!p () (Poly Int) (PConst _13_alt))
(define-fun let41!p () (Poly Int) (PConst _14_alt))
(define-fun let43!p () (Poly Int) (PAdd let42!p let41!p))
(define-fun let44!p () (Poly Int) (PMul let36!p let43!p))
(define-fun let32!p () (Poly Int) (PConst _19_alt))
(define-fun let37!p () (Poly Int) (PMul let36!p let16!p))
(define-fun let38!p () (Poly Int) (PAdd let37!p let15!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let11!p))
(define-fun let31!p () (Poly Int) (PConst _20_alt))
(define-fun let33!p () (Poly Int) (PAdd let32!p let31!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let27!p))
(define-fun let3!p () (Poly Int) (PConst _22_alt))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let24!p () (Poly Int) (PConst _24_alt))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let20!p () (Poly Int) (PConst _25_alt))
(define-fun let18!p () (Poly Int) (PMul let17!p let16!p))
(define-fun let19!p () (Poly Int) (PAdd let18!p let15!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let19!p))
(define-fun let12!p () (Poly Int) (PConst _26_alt))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let8!p () (Poly Int) (PConst _27_alt))
(define-fun let9!p () (Poly Int) (PMul let8!p let7!p))
(define-fun let4!p () (Poly Int) (PConst _28_alt))
(define-fun let5!p () (Poly Int) (PMul let4!p let3!p))
(define-fun let1!p () (Poly Int) (PConst _29_alt))
; native part
(assert (>= out_alt 0)) ; native 0
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _29_alt 0)) ; native 2
(assert (< _29_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _22_alt 0)) ; native 4
(assert (< _22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _28_alt 0)) ; native 6
(assert (< _28_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _2_alt 0)) ; native 8
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _27_alt 0)) ; native 10
(assert (< _27_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _7_alt 0)) ; native 12
(assert (< _7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _26_alt 0)) ; native 14
(assert (< _26_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _6_alt 0)) ; native 16
(assert (< _6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _25_alt 0)) ; native 18
(assert (< _25_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _0_alt 0)) ; native 20
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _24_alt 0)) ; native 22
(assert (< _24_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _9_alt 0)) ; native 24
(assert (< _9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _1_alt 0)) ; native 26
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _20_alt 0)) ; native 28
(assert (< _20_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _19_alt 0)) ; native 30
(assert (< _19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _3_alt 0)) ; native 32
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _14_alt 0)) ; native 34
(assert (< _14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _13_alt 0)) ; native 36
(assert (< _13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _4_alt 0)) ; native 38
(assert (< _4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _5_alt 0)) ; native 40
(assert (< _5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= out 0)) ; native 42
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _29 0)) ; native 44
(assert (< _29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _22 0)) ; native 46
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _28 0)) ; native 48
(assert (< _28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _2 0)) ; native 50
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _27 0)) ; native 52
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _7 0)) ; native 54
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _26 0)) ; native 56
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _6 0)) ; native 58
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _25 0)) ; native 60
(assert (< _25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _0 0)) ; native 62
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= _24 0)) ; native 64
(assert (< _24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= _9 0)) ; native 66
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= _1 0)) ; native 68
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= _20 0)) ; native 70
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= _19 0)) ; native 72
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= _3 0)) ; native 74
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= _14 0)) ; native 76
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= _13 0)) ; native 78
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= _4 0)) ; native 80
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= _5 0)) ; native 82
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert let149) ; native 84
(assert let148) ; native 85
(assert let147) ; native 86
(assert let146) ; native 87
(assert let145) ; native 88
(assert let144) ; native 89
(assert let143) ; native 90
(assert let142) ; native 91
(assert let141) ; native 92
(assert let138) ; native 93
(assert let136) ; native 94
(assert let134) ; native 95
(assert let132) ; native 96
(assert let130) ; native 97
(assert let128) ; native 98
(assert let125) ; native 99
(assert let123) ; native 100
(assert let121) ; native 101
(assert let117) ; native 102
(assert let114) ; native 103
(assert let109) ; native 104
(assert let104) ; native 105
(assert let99) ; native 106
(assert let95) ; native 107
(assert let91) ; native 108
(assert let85) ; native 109
(assert let81) ; native 110
(assert let77) ; native 111
(assert let73) ; native 112
(assert let69) ; native 113
(assert let67) ; native 114
(assert let65) ; native 115
(assert let63) ; native 116
(assert let61) ; native 117
(assert let59) ; native 118
(assert let56) ; native 119
(assert let54) ; native 120
(assert let52) ; native 121
(assert let48) ; native 122
(assert let45) ; native 123
(assert let40) ; native 124
(assert let35) ; native 125
(assert let30) ; native 126
(assert let26) ; native 127
(assert let22) ; native 128
(assert let14) ; native 129
(assert let10) ; native 130
(assert let6) ; native 131
(assert let2) ; native 132
; algebraic part
(assert (eqmodP1 let92!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let86!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let105!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let82!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let78!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let115!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let97!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let126!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (not (eqmodP1 let71!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 92
(assert (eqmodP1 let137!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let135!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let133!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let131!p let105!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let129!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let127!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let124!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let122!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let120!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let116!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let113!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let108!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let103!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let98!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let94!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let90!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let84!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let80!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let76!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let72!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let68!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let66!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let64!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let62!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let60!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let58!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let55!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let53!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let47!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let44!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let39!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let34!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let29!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let25!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let21!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let13!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let9!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let5!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(check-sat)
(exit)
