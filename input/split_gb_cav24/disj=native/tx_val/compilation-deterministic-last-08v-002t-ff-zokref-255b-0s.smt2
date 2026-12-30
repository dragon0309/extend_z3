; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-08v-002t-ff-zokref-255b-0s.smt2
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
(declare-fun _14_alt () Int)
(declare-fun _8_alt () Int)
(declare-fun _13_alt () Int)
(declare-fun _7_alt () Int)
(declare-fun _12_alt () Int)
(declare-fun _6_alt () Int)
(declare-fun _11_alt () Int)
(declare-fun _5_alt () Int)
(declare-fun _10_alt () Int)
(declare-fun _4_alt () Int)
(declare-fun _9_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun _14 () Int)
(declare-fun _8 () Int)
(declare-fun _13 () Int)
(declare-fun _7 () Int)
(declare-fun _12 () Int)
(declare-fun _6 () Int)
(declare-fun _11 () Int)
(declare-fun _5 () Int)
(declare-fun _10 () Int)
(declare-fun _4 () Int)
(declare-fun _9 () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _3 () Int)
(declare-fun _0 () Int)
(declare-fun out_alt () Int)
(declare-fun out () Int)
(define-fun let0 () Int _14_alt)
(define-fun let1 () Int _8_alt)
(define-fun let2 () Int _13_alt)
(define-fun let3 () Int (* let2 let1))
(define-fun let4 () Bool (= (mod (- let3 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let5 () Int _7_alt)
(define-fun let6 () Int _12_alt)
(define-fun let7 () Int (* let6 let5))
(define-fun let8 () Bool (= (mod (- let7 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Int _6_alt)
(define-fun let10 () Int _11_alt)
(define-fun let11 () Int (* let10 let9))
(define-fun let12 () Bool (= (mod (- let11 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int _5_alt)
(define-fun let14 () Int _10_alt)
(define-fun let15 () Int (* let14 let13))
(define-fun let16 () Bool (= (mod (- let15 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Int _4_alt)
(define-fun let18 () Int _9_alt)
(define-fun let19 () Int (* let18 let17))
(define-fun let20 () Bool (= (mod (- let19 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int _2_alt)
(define-fun let22 () Int _1_alt)
(define-fun let23 () Int (* let22 let21))
(define-fun let24 () Bool (= (mod (- let23 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let25 () Int 1)
(define-fun let26 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let27 () Int (* let1 let26))
(define-fun let28 () Int _3_alt)
(define-fun let29 () Int _0_alt)
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (+ let30 let28 let27 let25))
(define-fun let32 () Int (+ let30 let25))
(define-fun let33 () Int (* let32 let28))
(define-fun let34 () Bool (= (mod (- let33 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let5 let5))
(define-fun let36 () Bool (= (mod (- let35 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let9 let9))
(define-fun let38 () Bool (= (mod (- let37 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let13 let13))
(define-fun let40 () Bool (= (mod (- let39 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let17 let17))
(define-fun let42 () Bool (= (mod (- let41 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let28 let28))
(define-fun let44 () Bool (= (mod (- let43 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let21 let21))
(define-fun let46 () Bool (= (mod (- let45 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let22 let22))
(define-fun let48 () Bool (= (mod (- let47 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let29 let29))
(define-fun let50 () Bool (= (mod (- let49 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Bool (and let50 let48 let46 let44 let42 let40 let38 let36 let34 let24 let20 let16 let12 let8 let4))
(define-fun let52 () Int _14)
(define-fun let53 () Int _8)
(define-fun let54 () Int _13)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Bool (= (mod (- let55 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int _7)
(define-fun let58 () Int _12)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Bool (= (mod (- let59 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int _6)
(define-fun let62 () Int _11)
(define-fun let63 () Int (* let62 let61))
(define-fun let64 () Bool (= (mod (- let63 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int _5)
(define-fun let66 () Int _10)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Bool (= (mod (- let67 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int _4)
(define-fun let70 () Int _9)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Bool (= (mod (- let71 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int _2)
(define-fun let74 () Int _1)
(define-fun let75 () Int (* let74 let73))
(define-fun let76 () Bool (= (mod (- let75 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let53 let26))
(define-fun let78 () Int _3)
(define-fun let79 () Int _0)
(define-fun let80 () Int (* let79 let26))
(define-fun let81 () Int (+ let80 let78 let77 let25))
(define-fun let82 () Int (+ let80 let25))
(define-fun let83 () Int (* let82 let78))
(define-fun let84 () Bool (= (mod (- let83 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let57 let57))
(define-fun let86 () Bool (= (mod (- let85 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let61 let61))
(define-fun let88 () Bool (= (mod (- let87 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let65 let65))
(define-fun let90 () Bool (= (mod (- let89 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let69 let69))
(define-fun let92 () Bool (= (mod (- let91 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let78 let78))
(define-fun let94 () Bool (= (mod (- let93 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let73 let73))
(define-fun let96 () Bool (= (mod (- let95 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let74 let74))
(define-fun let98 () Bool (= (mod (- let97 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let79 let79))
(define-fun let100 () Bool (= (mod (- let99 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Bool (and let100 let98 let96 let94 let92 let90 let88 let86 let84 let76 let72 let68 let64 let60 let56))
(define-fun let102 () Int out_alt)
(define-fun let103 () Int out)
(define-fun let104 () Bool (= (mod (- let103 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (not let104))
(define-fun let106 () Bool (= (mod (- let74 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (= (mod (- let69 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Bool (= (mod (- let79 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let65 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (= (mod (- let61 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (= (mod (- let78 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Bool (= (mod (- let73 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Bool (= (mod (- let57 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let112 let111 let110 let109 let108 let107 let106))
(define-fun let115 () Bool (and let114 let105 let101 let51))
(define-fun let57!p () (Poly Int) (PConst _7))
(define-fun let5!p () (Poly Int) (PConst _7_alt))
(define-fun let73!p () (Poly Int) (PConst _2))
(define-fun let21!p () (Poly Int) (PConst _2_alt))
(define-fun let78!p () (Poly Int) (PConst _3))
(define-fun let28!p () (Poly Int) (PConst _3_alt))
(define-fun let61!p () (Poly Int) (PConst _6))
(define-fun let9!p () (Poly Int) (PConst _6_alt))
(define-fun let65!p () (Poly Int) (PConst _5))
(define-fun let13!p () (Poly Int) (PConst _5_alt))
(define-fun let79!p () (Poly Int) (PConst _0))
(define-fun let29!p () (Poly Int) (PConst _0_alt))
(define-fun let69!p () (Poly Int) (PConst _4))
(define-fun let17!p () (Poly Int) (PConst _4_alt))
(define-fun let74!p () (Poly Int) (PConst _1))
(define-fun let22!p () (Poly Int) (PConst _1_alt))
(define-fun let103!p () (Poly Int) (PConst out))
(define-fun let102!p () (Poly Int) (PConst out_alt))
(define-fun let99!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let97!p () (Poly Int) (PMul let74!p let74!p))
(define-fun let95!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let93!p () (Poly Int) (PMul let78!p let78!p))
(define-fun let91!p () (Poly Int) (PMul let69!p let69!p))
(define-fun let89!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let87!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let85!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let26!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let80!p () (Poly Int) (PMul let79!p let26!p))
(define-fun let25!p () (Poly Int) (PConst 1))
(define-fun let82!p () (Poly Int) (PAdd let80!p let25!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let78!p))
(define-fun let53!p () (Poly Int) (PConst _8))
(define-fun let77!p () (Poly Int) (PMul let53!p let26!p))
(define-fun let81!p () (Poly Int) (PAdd (PAdd (PAdd let80!p let78!p) let77!p) let25!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let73!p))
(define-fun let70!p () (Poly Int) (PConst _9))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let66!p () (Poly Int) (PConst _10))
(define-fun let67!p () (Poly Int) (PMul let66!p let65!p))
(define-fun let62!p () (Poly Int) (PConst _11))
(define-fun let63!p () (Poly Int) (PMul let62!p let61!p))
(define-fun let58!p () (Poly Int) (PConst _12))
(define-fun let59!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let54!p () (Poly Int) (PConst _13))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let52!p () (Poly Int) (PConst _14))
(define-fun let49!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let47!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let45!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let43!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let41!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let39!p () (Poly Int) (PMul let13!p let13!p))
(define-fun let37!p () (Poly Int) (PMul let9!p let9!p))
(define-fun let35!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let32!p () (Poly Int) (PAdd let30!p let25!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let28!p))
(define-fun let1!p () (Poly Int) (PConst _8_alt))
(define-fun let27!p () (Poly Int) (PMul let1!p let26!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd let30!p let28!p) let27!p) let25!p))
(define-fun let23!p () (Poly Int) (PMul let22!p let21!p))
(define-fun let18!p () (Poly Int) (PConst _9_alt))
(define-fun let19!p () (Poly Int) (PMul let18!p let17!p))
(define-fun let14!p () (Poly Int) (PConst _10_alt))
(define-fun let15!p () (Poly Int) (PMul let14!p let13!p))
(define-fun let10!p () (Poly Int) (PConst _11_alt))
(define-fun let11!p () (Poly Int) (PMul let10!p let9!p))
(define-fun let6!p () (Poly Int) (PConst _12_alt))
(define-fun let7!p () (Poly Int) (PMul let6!p let5!p))
(define-fun let2!p () (Poly Int) (PConst _13_alt))
(define-fun let3!p () (Poly Int) (PMul let2!p let1!p))
(define-fun let0!p () (Poly Int) (PConst _14_alt))
; native part
(assert (>= _14_alt 0)) ; native 0
(assert (< _14_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _8_alt 0)) ; native 2
(assert (< _8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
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
(assert (>= _2_alt 0)) ; native 22
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _1_alt 0)) ; native 24
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _3_alt 0)) ; native 26
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _0_alt 0)) ; native 28
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _14 0)) ; native 30
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _8 0)) ; native 32
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _13 0)) ; native 34
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _7 0)) ; native 36
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _12 0)) ; native 38
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _6 0)) ; native 40
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _11 0)) ; native 42
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _5 0)) ; native 44
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _10 0)) ; native 46
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _4 0)) ; native 48
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _9 0)) ; native 50
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _2 0)) ; native 52
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _1 0)) ; native 54
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _3 0)) ; native 56
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _0 0)) ; native 58
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= out_alt 0)) ; native 60
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= out 0)) ; native 62
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert let113) ; native 64
(assert let112) ; native 65
(assert let111) ; native 66
(assert let110) ; native 67
(assert let109) ; native 68
(assert let108) ; native 69
(assert let107) ; native 70
(assert let106) ; native 71
(assert let105) ; native 72
(assert let100) ; native 73
(assert let98) ; native 74
(assert let96) ; native 75
(assert let94) ; native 76
(assert let92) ; native 77
(assert let90) ; native 78
(assert let88) ; native 79
(assert let86) ; native 80
(assert let84) ; native 81
(assert let76) ; native 82
(assert let72) ; native 83
(assert let68) ; native 84
(assert let64) ; native 85
(assert let60) ; native 86
(assert let56) ; native 87
(assert let50) ; native 88
(assert let48) ; native 89
(assert let46) ; native 90
(assert let44) ; native 91
(assert let42) ; native 92
(assert let40) ; native 93
(assert let38) ; native 94
(assert let36) ; native 95
(assert let34) ; native 96
(assert let24) ; native 97
(assert let20) ; native 98
(assert let16) ; native 99
(assert let12) ; native 100
(assert let8) ; native 101
(assert let4) ; native 102
; algebraic part
(assert (eqmodP1 let57!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let73!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let78!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let61!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let65!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let79!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let69!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let74!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (not (eqmodP1 let103!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 72
(assert (eqmodP1 let99!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let97!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let95!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let93!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let91!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let89!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let87!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let85!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let83!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let75!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let71!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let67!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let63!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let59!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let55!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let49!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let47!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let45!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let43!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let41!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let39!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let37!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let35!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let33!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let23!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let19!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let15!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let11!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let7!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let3!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(check-sat)
(exit)
