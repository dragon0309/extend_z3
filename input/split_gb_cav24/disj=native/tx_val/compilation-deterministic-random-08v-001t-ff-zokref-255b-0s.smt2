; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-random-08v-001t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 38/38/38/38 disj 0/0/0/0 neg 1/1/1/1 other 64/0/64/0; selectors 0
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
(declare-fun _14_alt () Int)
(declare-fun _13_alt () Int)
(declare-fun _7_alt () Int)
(declare-fun _12_alt () Int)
(declare-fun _6_alt () Int)
(declare-fun _11_alt () Int)
(declare-fun _5_alt () Int)
(declare-fun _10_alt () Int)
(declare-fun _4_alt () Int)
(declare-fun _9_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _8_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun out () Int)
(declare-fun _14 () Int)
(declare-fun _13 () Int)
(declare-fun _7 () Int)
(declare-fun _12 () Int)
(declare-fun _6 () Int)
(declare-fun _11 () Int)
(declare-fun _5 () Int)
(declare-fun _10 () Int)
(declare-fun _4 () Int)
(declare-fun _9 () Int)
(declare-fun _3 () Int)
(declare-fun _8 () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _0 () Int)
(define-fun let0 () Int out_alt)
(define-fun let1 () Int _14_alt)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let4 () Int (* let1 let3))
(define-fun let5 () Int _13_alt)
(define-fun let6 () Int _7_alt)
(define-fun let7 () Int (+ let6 let5 let4))
(define-fun let8 () Int (* let5 let6))
(define-fun let9 () Bool (= (mod (- let8 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let10 () Int (* let5 let3))
(define-fun let11 () Int _12_alt)
(define-fun let12 () Int _6_alt)
(define-fun let13 () Int (+ let12 let11 let10))
(define-fun let14 () Int (* let11 let12))
(define-fun let15 () Bool (= (mod (- let14 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int (* let11 let3))
(define-fun let17 () Int _11_alt)
(define-fun let18 () Int _5_alt)
(define-fun let19 () Int (+ let18 let17 let16))
(define-fun let20 () Int (* let17 let18))
(define-fun let21 () Bool (= (mod (- let20 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int (* let17 let3))
(define-fun let23 () Int _10_alt)
(define-fun let24 () Int _4_alt)
(define-fun let25 () Int (+ let24 let23 let22))
(define-fun let26 () Int (* let23 let24))
(define-fun let27 () Bool (= (mod (- let26 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int (* let23 let3))
(define-fun let29 () Int _9_alt)
(define-fun let30 () Int _3_alt)
(define-fun let31 () Int (+ let30 let29 let28))
(define-fun let32 () Int (* let29 let30))
(define-fun let33 () Bool (= (mod (- let32 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int (* let29 let3))
(define-fun let35 () Int _8_alt)
(define-fun let36 () Int _2_alt)
(define-fun let37 () Int (+ let36 let35 let34))
(define-fun let38 () Int (* let35 let36))
(define-fun let39 () Bool (= (mod (- let38 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int (* let35 let3))
(define-fun let41 () Int _1_alt)
(define-fun let42 () Int _0_alt)
(define-fun let43 () Int (+ let42 let41 let40))
(define-fun let44 () Int (* let42 let41))
(define-fun let45 () Bool (= (mod (- let44 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let6 let6))
(define-fun let47 () Bool (= (mod (- let46 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Int (* let12 let12))
(define-fun let49 () Bool (= (mod (- let48 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let24 let24))
(define-fun let51 () Bool (= (mod (- let50 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let30 let30))
(define-fun let53 () Bool (= (mod (- let52 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let36 let36))
(define-fun let55 () Bool (= (mod (- let54 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let41 let41))
(define-fun let57 () Bool (= (mod (- let56 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let42 let42))
(define-fun let59 () Bool (= (mod (- let58 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (and let59 let57 let55 let53 let51 let49 let47 let45 let39 let33 let27 let21 let15 let9 let2))
(define-fun let61 () Int out)
(define-fun let62 () Int _14)
(define-fun let63 () Bool (= (mod (- let62 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let62 let3))
(define-fun let65 () Int _13)
(define-fun let66 () Int _7)
(define-fun let67 () Int (+ let66 let65 let64))
(define-fun let68 () Int (* let65 let66))
(define-fun let69 () Bool (= (mod (- let68 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let65 let3))
(define-fun let71 () Int _12)
(define-fun let72 () Int _6)
(define-fun let73 () Int (+ let72 let71 let70))
(define-fun let74 () Int (* let71 let72))
(define-fun let75 () Bool (= (mod (- let74 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let71 let3))
(define-fun let77 () Int _11)
(define-fun let78 () Int _5)
(define-fun let79 () Int (+ let78 let77 let76))
(define-fun let80 () Int (* let77 let78))
(define-fun let81 () Bool (= (mod (- let80 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let77 let3))
(define-fun let83 () Int _10)
(define-fun let84 () Int _4)
(define-fun let85 () Int (+ let84 let83 let82))
(define-fun let86 () Int (* let83 let84))
(define-fun let87 () Bool (= (mod (- let86 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let83 let3))
(define-fun let89 () Int _9)
(define-fun let90 () Int _3)
(define-fun let91 () Int (+ let90 let89 let88))
(define-fun let92 () Int (* let89 let90))
(define-fun let93 () Bool (= (mod (- let92 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let89 let3))
(define-fun let95 () Int _8)
(define-fun let96 () Int _2)
(define-fun let97 () Int (+ let96 let95 let94))
(define-fun let98 () Int (* let95 let96))
(define-fun let99 () Bool (= (mod (- let98 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let95 let3))
(define-fun let101 () Int _1)
(define-fun let102 () Int _0)
(define-fun let103 () Int (+ let102 let101 let100))
(define-fun let104 () Int (* let102 let101))
(define-fun let105 () Bool (= (mod (- let104 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let66 let66))
(define-fun let107 () Bool (= (mod (- let106 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let72 let72))
(define-fun let109 () Bool (= (mod (- let108 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let84 let84))
(define-fun let111 () Bool (= (mod (- let110 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let90 let90))
(define-fun let113 () Bool (= (mod (- let112 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let96 let96))
(define-fun let115 () Bool (= (mod (- let114 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let101 let101))
(define-fun let117 () Bool (= (mod (- let116 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let102 let102))
(define-fun let119 () Bool (= (mod (- let118 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Bool (and let119 let117 let115 let113 let111 let109 let107 let105 let99 let93 let87 let81 let75 let69 let63))
(define-fun let121 () Bool (= (mod (- let61 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Bool (not let121))
(define-fun let123 () Bool (= (mod (- let102 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Bool (= (mod (- let101 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Bool (= (mod (- let96 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Bool (= (mod (- let84 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Bool (= (mod (- let78 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Bool (= (mod (- let66 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Bool (= (mod (- let90 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (= (mod (- let72 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (and let130 let129 let128 let127 let126 let125 let124 let123))
(define-fun let132 () Bool (and let131 let122 let120 let60))
(define-fun let72!p () (Poly Int) (PConst _6))
(define-fun let12!p () (Poly Int) (PConst _6_alt))
(define-fun let90!p () (Poly Int) (PConst _3))
(define-fun let30!p () (Poly Int) (PConst _3_alt))
(define-fun let66!p () (Poly Int) (PConst _7))
(define-fun let6!p () (Poly Int) (PConst _7_alt))
(define-fun let78!p () (Poly Int) (PConst _5))
(define-fun let18!p () (Poly Int) (PConst _5_alt))
(define-fun let84!p () (Poly Int) (PConst _4))
(define-fun let24!p () (Poly Int) (PConst _4_alt))
(define-fun let96!p () (Poly Int) (PConst _2))
(define-fun let36!p () (Poly Int) (PConst _2_alt))
(define-fun let101!p () (Poly Int) (PConst _1))
(define-fun let41!p () (Poly Int) (PConst _1_alt))
(define-fun let102!p () (Poly Int) (PConst _0))
(define-fun let42!p () (Poly Int) (PConst _0_alt))
(define-fun let61!p () (Poly Int) (PConst out))
(define-fun let0!p () (Poly Int) (PConst out_alt))
(define-fun let118!p () (Poly Int) (PMul let102!p let102!p))
(define-fun let116!p () (Poly Int) (PMul let101!p let101!p))
(define-fun let114!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let112!p () (Poly Int) (PMul let90!p let90!p))
(define-fun let110!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let108!p () (Poly Int) (PMul let72!p let72!p))
(define-fun let106!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let104!p () (Poly Int) (PMul let102!p let101!p))
(define-fun let95!p () (Poly Int) (PConst _8))
(define-fun let3!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let100!p () (Poly Int) (PMul let95!p let3!p))
(define-fun let103!p () (Poly Int) (PAdd (PAdd let102!p let101!p) let100!p))
(define-fun let98!p () (Poly Int) (PMul let95!p let96!p))
(define-fun let89!p () (Poly Int) (PConst _9))
(define-fun let94!p () (Poly Int) (PMul let89!p let3!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let96!p let95!p) let94!p))
(define-fun let92!p () (Poly Int) (PMul let89!p let90!p))
(define-fun let83!p () (Poly Int) (PConst _10))
(define-fun let88!p () (Poly Int) (PMul let83!p let3!p))
(define-fun let91!p () (Poly Int) (PAdd (PAdd let90!p let89!p) let88!p))
(define-fun let86!p () (Poly Int) (PMul let83!p let84!p))
(define-fun let77!p () (Poly Int) (PConst _11))
(define-fun let82!p () (Poly Int) (PMul let77!p let3!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd let84!p let83!p) let82!p))
(define-fun let80!p () (Poly Int) (PMul let77!p let78!p))
(define-fun let71!p () (Poly Int) (PConst _12))
(define-fun let76!p () (Poly Int) (PMul let71!p let3!p))
(define-fun let79!p () (Poly Int) (PAdd (PAdd let78!p let77!p) let76!p))
(define-fun let74!p () (Poly Int) (PMul let71!p let72!p))
(define-fun let65!p () (Poly Int) (PConst _13))
(define-fun let70!p () (Poly Int) (PMul let65!p let3!p))
(define-fun let73!p () (Poly Int) (PAdd (PAdd let72!p let71!p) let70!p))
(define-fun let68!p () (Poly Int) (PMul let65!p let66!p))
(define-fun let62!p () (Poly Int) (PConst _14))
(define-fun let64!p () (Poly Int) (PMul let62!p let3!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd let66!p let65!p) let64!p))
(define-fun let58!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let56!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let54!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let52!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let50!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let48!p () (Poly Int) (PMul let12!p let12!p))
(define-fun let46!p () (Poly Int) (PMul let6!p let6!p))
(define-fun let44!p () (Poly Int) (PMul let42!p let41!p))
(define-fun let35!p () (Poly Int) (PConst _8_alt))
(define-fun let40!p () (Poly Int) (PMul let35!p let3!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let41!p) let40!p))
(define-fun let38!p () (Poly Int) (PMul let35!p let36!p))
(define-fun let29!p () (Poly Int) (PConst _9_alt))
(define-fun let34!p () (Poly Int) (PMul let29!p let3!p))
(define-fun let37!p () (Poly Int) (PAdd (PAdd let36!p let35!p) let34!p))
(define-fun let32!p () (Poly Int) (PMul let29!p let30!p))
(define-fun let23!p () (Poly Int) (PConst _10_alt))
(define-fun let28!p () (Poly Int) (PMul let23!p let3!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd let30!p let29!p) let28!p))
(define-fun let26!p () (Poly Int) (PMul let23!p let24!p))
(define-fun let17!p () (Poly Int) (PConst _11_alt))
(define-fun let22!p () (Poly Int) (PMul let17!p let3!p))
(define-fun let25!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let22!p))
(define-fun let20!p () (Poly Int) (PMul let17!p let18!p))
(define-fun let11!p () (Poly Int) (PConst _12_alt))
(define-fun let16!p () (Poly Int) (PMul let11!p let3!p))
(define-fun let19!p () (Poly Int) (PAdd (PAdd let18!p let17!p) let16!p))
(define-fun let14!p () (Poly Int) (PMul let11!p let12!p))
(define-fun let5!p () (Poly Int) (PConst _13_alt))
(define-fun let10!p () (Poly Int) (PMul let5!p let3!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let12!p let11!p) let10!p))
(define-fun let8!p () (Poly Int) (PMul let5!p let6!p))
(define-fun let1!p () (Poly Int) (PConst _14_alt))
(define-fun let4!p () (Poly Int) (PMul let1!p let3!p))
(define-fun let7!p () (Poly Int) (PAdd (PAdd let6!p let5!p) let4!p))
; native part
(assert (>= out_alt 0)) ; native 0
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _14_alt 0)) ; native 2
(assert (< _14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _13_alt 0)) ; native 4
(assert (< _13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _7_alt 0)) ; native 6
(assert (< _7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _12_alt 0)) ; native 8
(assert (< _12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _6_alt 0)) ; native 10
(assert (< _6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _11_alt 0)) ; native 12
(assert (< _11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _5_alt 0)) ; native 14
(assert (< _5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _10_alt 0)) ; native 16
(assert (< _10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _4_alt 0)) ; native 18
(assert (< _4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _9_alt 0)) ; native 20
(assert (< _9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _3_alt 0)) ; native 22
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _8_alt 0)) ; native 24
(assert (< _8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _2_alt 0)) ; native 26
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _1_alt 0)) ; native 28
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _0_alt 0)) ; native 30
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= out 0)) ; native 32
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _14 0)) ; native 34
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _13 0)) ; native 36
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _7 0)) ; native 38
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _12 0)) ; native 40
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _6 0)) ; native 42
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _11 0)) ; native 44
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _5 0)) ; native 46
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _10 0)) ; native 48
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _4 0)) ; native 50
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _9 0)) ; native 52
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _3 0)) ; native 54
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _8 0)) ; native 56
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _2 0)) ; native 58
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _1 0)) ; native 60
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _0 0)) ; native 62
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let130) ; native 64
(assert let129) ; native 65
(assert let128) ; native 66
(assert let127) ; native 67
(assert let126) ; native 68
(assert let125) ; native 69
(assert let124) ; native 70
(assert let123) ; native 71
(assert let122) ; native 72
(assert let119) ; native 73
(assert let117) ; native 74
(assert let115) ; native 75
(assert let113) ; native 76
(assert let111) ; native 77
(assert let109) ; native 78
(assert let107) ; native 79
(assert let105) ; native 80
(assert let99) ; native 81
(assert let93) ; native 82
(assert let87) ; native 83
(assert let81) ; native 84
(assert let75) ; native 85
(assert let69) ; native 86
(assert let63) ; native 87
(assert let59) ; native 88
(assert let57) ; native 89
(assert let55) ; native 90
(assert let53) ; native 91
(assert let51) ; native 92
(assert let49) ; native 93
(assert let47) ; native 94
(assert let45) ; native 95
(assert let39) ; native 96
(assert let33) ; native 97
(assert let27) ; native 98
(assert let21) ; native 99
(assert let15) ; native 100
(assert let9) ; native 101
(assert let2) ; native 102
; algebraic part
(assert (eqmodP1 let72!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let90!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let66!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let78!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let84!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let96!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let101!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let102!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (not (eqmodP1 let61!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 72
(assert (eqmodP1 let118!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let116!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let114!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let112!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let110!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let108!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let106!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let104!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let98!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let92!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let86!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let80!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let74!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let68!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let62!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let58!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let56!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let54!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let52!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let50!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let48!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let46!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let44!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let38!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let32!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let26!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let20!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let14!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let8!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(check-sat)
(exit)
