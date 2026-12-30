; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-02v-008t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 26/26/26/26 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun _22_alt () Int)
(declare-fun _19_alt () Int)
(declare-fun _18_alt () Int)
(declare-fun _8_alt () Int)
(declare-fun _7_alt () Int)
(declare-fun _12_alt () Int)
(declare-fun _13_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _11_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun out () Int)
(declare-fun _22 () Int)
(declare-fun _19 () Int)
(declare-fun _18 () Int)
(declare-fun _8 () Int)
(declare-fun _7 () Int)
(declare-fun _12 () Int)
(declare-fun _13 () Int)
(declare-fun _1 () Int)
(declare-fun _11 () Int)
(declare-fun _0 () Int)
(declare-fun _2 () Int)
(define-fun let0 () Int out_alt)
(define-fun let1 () Int _22_alt)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int _19_alt)
(define-fun let4 () Int _18_alt)
(define-fun let5 () Int (+ let4 let3))
(define-fun let6 () Int _8_alt)
(define-fun let7 () Int _7_alt)
(define-fun let8 () Int (+ let7 let6))
(define-fun let9 () Int (* let8 let5))
(define-fun let10 () Bool (= (mod (- let9 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int _12_alt)
(define-fun let12 () Int _13_alt)
(define-fun let13 () Int (* let12 let11))
(define-fun let14 () Bool (= (mod (- let13 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Int 1)
(define-fun let16 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let17 () Int (* let12 let16))
(define-fun let18 () Int (+ let17 let15))
(define-fun let19 () Int (* let18 let18))
(define-fun let20 () Bool (= (mod (- let19 let4) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int _1_alt)
(define-fun let22 () Int (* let21 let16))
(define-fun let23 () Int (+ let22 let11))
(define-fun let24 () Int (* let23 let23))
(define-fun let25 () Bool (= (mod (- let24 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let11 let16))
(define-fun let27 () Int _11_alt)
(define-fun let28 () Int _0_alt)
(define-fun let29 () Int (+ let28 let27 let26))
(define-fun let30 () Int (* let27 let28))
(define-fun let31 () Bool (= (mod (- let30 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (* let27 let16))
(define-fun let33 () Int (+ let32 let15))
(define-fun let34 () Int (* let6 let16))
(define-fun let35 () Int (* let7 let16))
(define-fun let36 () Int (+ let35 let34 let15))
(define-fun let37 () Int (* let8 let36))
(define-fun let38 () Bool (= (mod (- let37 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int _2_alt)
(define-fun let40 () Int (* let39 let16))
(define-fun let41 () Int (+ let40 let15))
(define-fun let42 () Int (* let39 let41))
(define-fun let43 () Bool (= (mod (- let42 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let41 let21))
(define-fun let45 () Bool (= (mod (- let44 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (+ let28 let22))
(define-fun let47 () Int (* let46 let46))
(define-fun let48 () Bool (= (mod (- let47 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int (* let21 let21))
(define-fun let50 () Bool (= (mod (- let49 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let28 let28))
(define-fun let52 () Bool (= (mod (- let51 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Bool (and let52 let50 let48 let45 let43 let38 let31 let25 let20 let14 let10 let2))
(define-fun let54 () Int out)
(define-fun let55 () Int _22)
(define-fun let56 () Bool (= (mod (- let55 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int _19)
(define-fun let58 () Int _18)
(define-fun let59 () Int (+ let58 let57))
(define-fun let60 () Int _8)
(define-fun let61 () Int _7)
(define-fun let62 () Int (+ let61 let60))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Bool (= (mod (- let63 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int _12)
(define-fun let66 () Int _13)
(define-fun let67 () Int (* let66 let65))
(define-fun let68 () Bool (= (mod (- let67 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let66 let16))
(define-fun let70 () Int (+ let69 let15))
(define-fun let71 () Int (* let70 let70))
(define-fun let72 () Bool (= (mod (- let71 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int _1)
(define-fun let74 () Int (* let73 let16))
(define-fun let75 () Int (+ let74 let65))
(define-fun let76 () Int (* let75 let75))
(define-fun let77 () Bool (= (mod (- let76 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let65 let16))
(define-fun let79 () Int _11)
(define-fun let80 () Int _0)
(define-fun let81 () Int (+ let80 let79 let78))
(define-fun let82 () Int (* let79 let80))
(define-fun let83 () Bool (= (mod (- let82 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let79 let16))
(define-fun let85 () Int (+ let84 let15))
(define-fun let86 () Int (* let60 let16))
(define-fun let87 () Int (* let61 let16))
(define-fun let88 () Int (+ let87 let86 let15))
(define-fun let89 () Int (* let62 let88))
(define-fun let90 () Bool (= (mod (- let89 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int _2)
(define-fun let92 () Int (* let91 let16))
(define-fun let93 () Int (+ let92 let15))
(define-fun let94 () Int (* let91 let93))
(define-fun let95 () Bool (= (mod (- let94 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let93 let73))
(define-fun let97 () Bool (= (mod (- let96 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (+ let80 let74))
(define-fun let99 () Int (* let98 let98))
(define-fun let100 () Bool (= (mod (- let99 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let73 let73))
(define-fun let102 () Bool (= (mod (- let101 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let80 let80))
(define-fun let104 () Bool (= (mod (- let103 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let102 let100 let97 let95 let90 let83 let77 let72 let68 let64 let56))
(define-fun let106 () Bool (= (mod (- let54 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (not let106))
(define-fun let108 () Bool (= (mod (- let80 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let73 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (and let109 let108))
(define-fun let111 () Bool (and let110 let107 let105 let53))
(define-fun let73!p () (Poly Int) (PConst _1))
(define-fun let21!p () (Poly Int) (PConst _1_alt))
(define-fun let80!p () (Poly Int) (PConst _0))
(define-fun let28!p () (Poly Int) (PConst _0_alt))
(define-fun let54!p () (Poly Int) (PConst out))
(define-fun let0!p () (Poly Int) (PConst out_alt))
(define-fun let103!p () (Poly Int) (PMul let80!p let80!p))
(define-fun let101!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let16!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let74!p () (Poly Int) (PMul let73!p let16!p))
(define-fun let98!p () (Poly Int) (PAdd let80!p let74!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let91!p () (Poly Int) (PConst _2))
(define-fun let92!p () (Poly Int) (PMul let91!p let16!p))
(define-fun let15!p () (Poly Int) (PConst 1))
(define-fun let93!p () (Poly Int) (PAdd let92!p let15!p))
(define-fun let96!p () (Poly Int) (PMul let93!p let73!p))
(define-fun let61!p () (Poly Int) (PConst _7))
(define-fun let94!p () (Poly Int) (PMul let91!p let93!p))
(define-fun let60!p () (Poly Int) (PConst _8))
(define-fun let62!p () (Poly Int) (PAdd let61!p let60!p))
(define-fun let87!p () (Poly Int) (PMul let61!p let16!p))
(define-fun let86!p () (Poly Int) (PMul let60!p let16!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let87!p let86!p) let15!p))
(define-fun let89!p () (Poly Int) (PMul let62!p let88!p))
(define-fun let79!p () (Poly Int) (PConst _11))
(define-fun let84!p () (Poly Int) (PMul let79!p let16!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let15!p))
(define-fun let82!p () (Poly Int) (PMul let79!p let80!p))
(define-fun let65!p () (Poly Int) (PConst _12))
(define-fun let78!p () (Poly Int) (PMul let65!p let16!p))
(define-fun let81!p () (Poly Int) (PAdd (PAdd let80!p let79!p) let78!p))
(define-fun let75!p () (Poly Int) (PAdd let74!p let65!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let66!p () (Poly Int) (PConst _13))
(define-fun let69!p () (Poly Int) (PMul let66!p let16!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let15!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let58!p () (Poly Int) (PConst _18))
(define-fun let67!p () (Poly Int) (PMul let66!p let65!p))
(define-fun let57!p () (Poly Int) (PConst _19))
(define-fun let59!p () (Poly Int) (PAdd let58!p let57!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let59!p))
(define-fun let55!p () (Poly Int) (PConst _22))
(define-fun let51!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let49!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let16!p))
(define-fun let46!p () (Poly Int) (PAdd let28!p let22!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let39!p () (Poly Int) (PConst _2_alt))
(define-fun let40!p () (Poly Int) (PMul let39!p let16!p))
(define-fun let41!p () (Poly Int) (PAdd let40!p let15!p))
(define-fun let44!p () (Poly Int) (PMul let41!p let21!p))
(define-fun let7!p () (Poly Int) (PConst _7_alt))
(define-fun let42!p () (Poly Int) (PMul let39!p let41!p))
(define-fun let6!p () (Poly Int) (PConst _8_alt))
(define-fun let8!p () (Poly Int) (PAdd let7!p let6!p))
(define-fun let35!p () (Poly Int) (PMul let7!p let16!p))
(define-fun let34!p () (Poly Int) (PMul let6!p let16!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let35!p let34!p) let15!p))
(define-fun let37!p () (Poly Int) (PMul let8!p let36!p))
(define-fun let27!p () (Poly Int) (PConst _11_alt))
(define-fun let32!p () (Poly Int) (PMul let27!p let16!p))
(define-fun let33!p () (Poly Int) (PAdd let32!p let15!p))
(define-fun let30!p () (Poly Int) (PMul let27!p let28!p))
(define-fun let11!p () (Poly Int) (PConst _12_alt))
(define-fun let26!p () (Poly Int) (PMul let11!p let16!p))
(define-fun let29!p () (Poly Int) (PAdd (PAdd let28!p let27!p) let26!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let11!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let23!p))
(define-fun let12!p () (Poly Int) (PConst _13_alt))
(define-fun let17!p () (Poly Int) (PMul let12!p let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let15!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let18!p))
(define-fun let4!p () (Poly Int) (PConst _18_alt))
(define-fun let13!p () (Poly Int) (PMul let12!p let11!p))
(define-fun let3!p () (Poly Int) (PConst _19_alt))
(define-fun let5!p () (Poly Int) (PAdd let4!p let3!p))
(define-fun let9!p () (Poly Int) (PMul let8!p let5!p))
(define-fun let1!p () (Poly Int) (PConst _22_alt))
; native part
(assert (>= out_alt 0)) ; native 0
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _22_alt 0)) ; native 2
(assert (< _22_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _19_alt 0)) ; native 4
(assert (< _19_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _18_alt 0)) ; native 6
(assert (< _18_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _8_alt 0)) ; native 8
(assert (< _8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _7_alt 0)) ; native 10
(assert (< _7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _12_alt 0)) ; native 12
(assert (< _12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _13_alt 0)) ; native 14
(assert (< _13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _1_alt 0)) ; native 16
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _11_alt 0)) ; native 18
(assert (< _11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _0_alt 0)) ; native 20
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _2_alt 0)) ; native 22
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= out 0)) ; native 24
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _22 0)) ; native 26
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _19 0)) ; native 28
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _18 0)) ; native 30
(assert (< _18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _8 0)) ; native 32
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _7 0)) ; native 34
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _12 0)) ; native 36
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _13 0)) ; native 38
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _1 0)) ; native 40
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _11 0)) ; native 42
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _0 0)) ; native 44
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _2 0)) ; native 46
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let109) ; native 48
(assert let108) ; native 49
(assert let107) ; native 50
(assert let104) ; native 51
(assert let102) ; native 52
(assert let100) ; native 53
(assert let97) ; native 54
(assert let95) ; native 55
(assert let90) ; native 56
(assert let83) ; native 57
(assert let77) ; native 58
(assert let72) ; native 59
(assert let68) ; native 60
(assert let64) ; native 61
(assert let56) ; native 62
(assert let52) ; native 63
(assert let50) ; native 64
(assert let48) ; native 65
(assert let45) ; native 66
(assert let43) ; native 67
(assert let38) ; native 68
(assert let31) ; native 69
(assert let25) ; native 70
(assert let20) ; native 71
(assert let14) ; native 72
(assert let10) ; native 73
(assert let2) ; native 74
; algebraic part
(assert (eqmodP1 let73!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let80!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (not (eqmodP1 let54!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 50
(assert (eqmodP1 let103!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let101!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let99!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let96!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let94!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let89!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let82!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let76!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let71!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let67!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let63!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let55!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let51!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let49!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let47!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let44!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let42!p let6!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let37!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let30!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let24!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let19!p let4!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let13!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let9!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(check-sat)
(exit)
