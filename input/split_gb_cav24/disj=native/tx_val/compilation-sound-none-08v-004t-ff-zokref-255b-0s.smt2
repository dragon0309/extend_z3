; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-08v-004t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 8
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
(declare-fun g () Bool)
(declare-fun e () Bool)
(declare-fun a () Bool)
(declare-fun f () Bool)
(declare-fun b () Bool)
(declare-fun c () Bool)
(declare-fun h () Bool)
(declare-fun d () Bool)
(declare-fun out () Int)
(declare-fun _15 () Int)
(declare-fun _8 () Int)
(declare-fun _14 () Int)
(declare-fun _9 () Int)
(declare-fun _13 () Int)
(declare-fun _10 () Int)
(declare-fun _12 () Int)
(declare-fun _7 () Int)
(declare-fun _3 () Int)
(declare-fun _2 () Int)
(declare-fun _1 () Int)
(declare-fun _5 () Int)
(declare-fun _0 () Int)
(declare-fun _6 () Int)
(declare-fun _4 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool g)
(define-fun let1 () Bool e)
(define-fun let2 () Bool (or let1 let0))
(define-fun let3 () Bool a)
(define-fun let4 () Bool f)
(define-fun let5 () Bool (or let4 let3))
(define-fun let6 () Bool b)
(define-fun let7 () Bool c)
(define-fun let8 () Bool (= let7 let6))
(define-fun let9 () Bool h)
(define-fun let10 () Bool d)
(define-fun let11 () Bool (and let10 let9 let8 let5 let2))
(define-fun let12 () Int out)
(define-fun let13 () Int 1)
(define-fun let14 () Bool (= (mod (- let13 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (= let14 let11))
(define-fun let16 () Int 0)
(define-fun let17 () Bool (= (mod (- let16 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Bool (or let14 let17))
(define-fun let19 () Bool (and let18 let15))
(define-fun let20 () Int _15)
(define-fun let21 () Bool (= (mod (- let20 let12) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int _8)
(define-fun let23 () Int _14)
(define-fun let24 () Int (* let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int _9)
(define-fun let27 () Int _13)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Bool (= (mod (- let28 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let31 () Int _10)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Int (+ let32 let13))
(define-fun let34 () Int _12)
(define-fun let35 () Int (* let34 let33))
(define-fun let36 () Bool (= (mod (- let35 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int _7)
(define-fun let38 () Int _3)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int _2)
(define-fun let42 () Int _1)
(define-fun let43 () Int (* let42 let30))
(define-fun let44 () Int (+ let43 let41))
(define-fun let45 () Int (* let44 let44))
(define-fun let46 () Bool (= (mod (- let45 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int (* let26 let30))
(define-fun let48 () Int _5)
(define-fun let49 () Int _0)
(define-fun let50 () Int (+ let49 let48 let47))
(define-fun let51 () Int (* let48 let49))
(define-fun let52 () Bool (= (mod (- let51 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let22 let30))
(define-fun let54 () Int _6)
(define-fun let55 () Int _4)
(define-fun let56 () Int (+ let55 let54 let53))
(define-fun let57 () Int (* let55 let54))
(define-fun let58 () Bool (= (mod (- let57 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int (* let37 let37))
(define-fun let60 () Bool (= (mod (- let59 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let54 let54))
(define-fun let62 () Bool (= (mod (- let61 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let48 let48))
(define-fun let64 () Bool (= (mod (- let63 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let55 let55))
(define-fun let66 () Bool (= (mod (- let65 let55) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let38 let38))
(define-fun let68 () Bool (= (mod (- let67 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let41 let41))
(define-fun let70 () Bool (= (mod (- let69 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let42 let42))
(define-fun let72 () Bool (= (mod (- let71 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let49 let49))
(define-fun let74 () Bool (= (mod (- let73 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Bool (and let74 let72 let70 let68 let66 let64 let62 let60 let58 let52 let46 let40 let36 let29 let25 let21))
(define-fun let76 () Int (ite let9 let13 let16))
(define-fun let77 () Bool (= (mod (- let37 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (ite let0 let13 let16))
(define-fun let79 () Bool (= (mod (- let54 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (ite let1 let13 let16))
(define-fun let81 () Bool (= (mod (- let55 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (ite let3 let13 let16))
(define-fun let83 () Bool (= (mod (- let49 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (ite let10 let13 let16))
(define-fun let85 () Bool (= (mod (- let38 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (ite let4 let13 let16))
(define-fun let87 () Bool (= (mod (- let48 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (ite let6 let13 let16))
(define-fun let89 () Bool (= (mod (- let42 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (ite let7 let13 let16))
(define-fun let91 () Bool (= (mod (- let41 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Bool (and let91 let89 let87 let85 let83 let81 let79 let77))
(define-fun let93 () Bool (and let92 let75))
(define-fun let94 () Bool (=> let93 let19))
(define-fun let95 () Bool (not let94))
(define-fun let41!p () (Poly Int) (PConst _2))
(define-fun let13!p () (Poly Int) (PConst 1))
(define-fun let16!p () (Poly Int) (PConst 0))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_1) let13!p) (PMul (PSub (PConst 1) (PConst sel_1)) let16!p)))
(define-fun let42!p () (Poly Int) (PConst _1))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_2) let13!p) (PMul (PSub (PConst 1) (PConst sel_2)) let16!p)))
(define-fun let48!p () (Poly Int) (PConst _5))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_3) let13!p) (PMul (PSub (PConst 1) (PConst sel_3)) let16!p)))
(define-fun let38!p () (Poly Int) (PConst _3))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_4) let13!p) (PMul (PSub (PConst 1) (PConst sel_4)) let16!p)))
(define-fun let49!p () (Poly Int) (PConst _0))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_5) let13!p) (PMul (PSub (PConst 1) (PConst sel_5)) let16!p)))
(define-fun let55!p () (Poly Int) (PConst _4))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_6) let13!p) (PMul (PSub (PConst 1) (PConst sel_6)) let16!p)))
(define-fun let54!p () (Poly Int) (PConst _6))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_7) let13!p) (PMul (PSub (PConst 1) (PConst sel_7)) let16!p)))
(define-fun let37!p () (Poly Int) (PConst _7))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_8) let13!p) (PMul (PSub (PConst 1) (PConst sel_8)) let16!p)))
(define-fun let73!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let71!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let69!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let67!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let65!p () (Poly Int) (PMul let55!p let55!p))
(define-fun let63!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let61!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let59!p () (Poly Int) (PMul let37!p let37!p))
(define-fun let57!p () (Poly Int) (PMul let55!p let54!p))
(define-fun let22!p () (Poly Int) (PConst _8))
(define-fun let30!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let53!p () (Poly Int) (PMul let22!p let30!p))
(define-fun let56!p () (Poly Int) (PAdd (PAdd let55!p let54!p) let53!p))
(define-fun let51!p () (Poly Int) (PMul let48!p let49!p))
(define-fun let26!p () (Poly Int) (PConst _9))
(define-fun let47!p () (Poly Int) (PMul let26!p let30!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd let49!p let48!p) let47!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let30!p))
(define-fun let44!p () (Poly Int) (PAdd let43!p let41!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let44!p))
(define-fun let31!p () (Poly Int) (PConst _10))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let34!p () (Poly Int) (PConst _12))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let33!p () (Poly Int) (PAdd let32!p let13!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let33!p))
(define-fun let27!p () (Poly Int) (PConst _13))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let23!p () (Poly Int) (PConst _14))
(define-fun let24!p () (Poly Int) (PMul let23!p let22!p))
(define-fun let20!p () (Poly Int) (PConst _15))
(define-fun let12!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _15 0)) ; native 2
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _8 0)) ; native 4
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _14 0)) ; native 6
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _9 0)) ; native 8
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _13 0)) ; native 10
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _10 0)) ; native 12
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _12 0)) ; native 14
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _7 0)) ; native 16
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _3 0)) ; native 18
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _2 0)) ; native 20
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _1 0)) ; native 22
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _5 0)) ; native 24
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _0 0)) ; native 26
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _6 0)) ; native 28
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _4 0)) ; native 30
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let91) ; native 32
(assert let89) ; native 33
(assert let87) ; native 34
(assert let85) ; native 35
(assert let83) ; native 36
(assert let81) ; native 37
(assert let79) ; native 38
(assert let77) ; native 39
(assert let74) ; native 40
(assert let72) ; native 41
(assert let70) ; native 42
(assert let68) ; native 43
(assert let66) ; native 44
(assert let64) ; native 45
(assert let62) ; native 46
(assert let60) ; native 47
(assert let58) ; native 48
(assert let52) ; native 49
(assert let46) ; native 50
(assert let40) ; native 51
(assert let36) ; native 52
(assert let29) ; native 53
(assert let25) ; native 54
(assert let21) ; native 55
(assert (not let19)) ; native 56
; selector definitions
(assert (= sel_1 (ite let7 1 0))) ; def sel_1
(assert (= sel_2 (ite let6 1 0))) ; def sel_2
(assert (= sel_3 (ite let4 1 0))) ; def sel_3
(assert (= sel_4 (ite let10 1 0))) ; def sel_4
(assert (= sel_5 (ite let3 1 0))) ; def sel_5
(assert (= sel_6 (ite let1 1 0))) ; def sel_6
(assert (= sel_7 (ite let0 1 0))) ; def sel_7
(assert (= sel_8 (ite let9 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let41!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let42!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let48!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let38!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let49!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let55!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let54!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let37!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let73!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let71!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let69!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let67!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let65!p let55!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let63!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let61!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let59!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let57!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let51!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let45!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let39!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let35!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let28!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let24!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let20!p let12!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(check-sat)
(exit)
