; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-08v-001t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 23/23/23/23 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 8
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
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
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
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool h)
(define-fun let1 () Bool g)
(define-fun let2 () Bool f)
(define-fun let3 () Bool e)
(define-fun let4 () Bool d)
(define-fun let5 () Bool c)
(define-fun let6 () Bool b)
(define-fun let7 () Bool a)
(define-fun let8 () Bool (or let7 let6 let5 let4 let3 let2 let1 let0))
(define-fun let9 () Int out)
(define-fun let10 () Int 1)
(define-fun let11 () Bool (= (mod (- let10 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (= let11 let8))
(define-fun let13 () Int 0)
(define-fun let14 () Bool (= (mod (- let13 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let15 () Bool (or let11 let14))
(define-fun let16 () Bool (and let15 let12))
(define-fun let17 () Int _14)
(define-fun let18 () Bool (= (mod (- let17 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let20 () Int (* let17 let19))
(define-fun let21 () Int _13)
(define-fun let22 () Int _7)
(define-fun let23 () Int (+ let22 let21 let20))
(define-fun let24 () Int (* let21 let22))
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int (* let21 let19))
(define-fun let27 () Int _12)
(define-fun let28 () Int _6)
(define-fun let29 () Int (+ let28 let27 let26))
(define-fun let30 () Int (* let27 let28))
(define-fun let31 () Bool (= (mod (- let30 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int (* let27 let19))
(define-fun let33 () Int _11)
(define-fun let34 () Int _5)
(define-fun let35 () Int (+ let34 let33 let32))
(define-fun let36 () Int (* let33 let34))
(define-fun let37 () Bool (= (mod (- let36 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int (* let33 let19))
(define-fun let39 () Int _10)
(define-fun let40 () Int _4)
(define-fun let41 () Int (+ let40 let39 let38))
(define-fun let42 () Int (* let39 let40))
(define-fun let43 () Bool (= (mod (- let42 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let39 let19))
(define-fun let45 () Int _9)
(define-fun let46 () Int _3)
(define-fun let47 () Int (+ let46 let45 let44))
(define-fun let48 () Int (* let45 let46))
(define-fun let49 () Bool (= (mod (- let48 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let45 let19))
(define-fun let51 () Int _8)
(define-fun let52 () Int _2)
(define-fun let53 () Int (+ let52 let51 let50))
(define-fun let54 () Int (* let51 let52))
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let51 let19))
(define-fun let57 () Int _1)
(define-fun let58 () Int _0)
(define-fun let59 () Int (+ let58 let57 let56))
(define-fun let60 () Int (* let58 let57))
(define-fun let61 () Bool (= (mod (- let60 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let22 let22))
(define-fun let63 () Bool (= (mod (- let62 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let28 let28))
(define-fun let65 () Bool (= (mod (- let64 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let40 let40))
(define-fun let67 () Bool (= (mod (- let66 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let46 let46))
(define-fun let69 () Bool (= (mod (- let68 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let52 let52))
(define-fun let71 () Bool (= (mod (- let70 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let57 let57))
(define-fun let73 () Bool (= (mod (- let72 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let58 let58))
(define-fun let75 () Bool (= (mod (- let74 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let73 let71 let69 let67 let65 let63 let61 let55 let49 let43 let37 let31 let25 let18))
(define-fun let77 () Int (ite let0 let10 let13))
(define-fun let78 () Bool (= (mod (- let22 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (ite let2 let10 let13))
(define-fun let80 () Bool (= (mod (- let34 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (ite let3 let10 let13))
(define-fun let82 () Bool (= (mod (- let40 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (ite let6 let10 let13))
(define-fun let84 () Bool (= (mod (- let57 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (ite let5 let10 let13))
(define-fun let86 () Bool (= (mod (- let52 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (ite let1 let10 let13))
(define-fun let88 () Bool (= (mod (- let28 let87) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (ite let4 let10 let13))
(define-fun let90 () Bool (= (mod (- let46 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (ite let7 let10 let13))
(define-fun let92 () Bool (= (mod (- let58 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Bool (and let92 let90 let88 let86 let84 let82 let80 let78))
(define-fun let94 () Bool (and let93 let76))
(define-fun let95 () Bool (=> let94 let16))
(define-fun let96 () Bool (not let95))
(define-fun let58!p () (Poly Int) (PConst _0))
(define-fun let10!p () (Poly Int) (PConst 1))
(define-fun let13!p () (Poly Int) (PConst 0))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_1) let10!p) (PMul (PSub (PConst 1) (PConst sel_1)) let13!p)))
(define-fun let46!p () (Poly Int) (PConst _3))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_2) let10!p) (PMul (PSub (PConst 1) (PConst sel_2)) let13!p)))
(define-fun let28!p () (Poly Int) (PConst _6))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_3) let10!p) (PMul (PSub (PConst 1) (PConst sel_3)) let13!p)))
(define-fun let52!p () (Poly Int) (PConst _2))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_4) let10!p) (PMul (PSub (PConst 1) (PConst sel_4)) let13!p)))
(define-fun let57!p () (Poly Int) (PConst _1))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_5) let10!p) (PMul (PSub (PConst 1) (PConst sel_5)) let13!p)))
(define-fun let40!p () (Poly Int) (PConst _4))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_6) let10!p) (PMul (PSub (PConst 1) (PConst sel_6)) let13!p)))
(define-fun let34!p () (Poly Int) (PConst _5))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_7) let10!p) (PMul (PSub (PConst 1) (PConst sel_7)) let13!p)))
(define-fun let22!p () (Poly Int) (PConst _7))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_8) let10!p) (PMul (PSub (PConst 1) (PConst sel_8)) let13!p)))
(define-fun let74!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let72!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let70!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let68!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let66!p () (Poly Int) (PMul let40!p let40!p))
(define-fun let64!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let62!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let60!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let51!p () (Poly Int) (PConst _8))
(define-fun let19!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let56!p () (Poly Int) (PMul let51!p let19!p))
(define-fun let59!p () (Poly Int) (PAdd (PAdd let58!p let57!p) let56!p))
(define-fun let54!p () (Poly Int) (PMul let51!p let52!p))
(define-fun let45!p () (Poly Int) (PConst _9))
(define-fun let50!p () (Poly Int) (PMul let45!p let19!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let50!p))
(define-fun let48!p () (Poly Int) (PMul let45!p let46!p))
(define-fun let39!p () (Poly Int) (PConst _10))
(define-fun let44!p () (Poly Int) (PMul let39!p let19!p))
(define-fun let47!p () (Poly Int) (PAdd (PAdd let46!p let45!p) let44!p))
(define-fun let42!p () (Poly Int) (PMul let39!p let40!p))
(define-fun let33!p () (Poly Int) (PConst _11))
(define-fun let38!p () (Poly Int) (PMul let33!p let19!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd let40!p let39!p) let38!p))
(define-fun let36!p () (Poly Int) (PMul let33!p let34!p))
(define-fun let27!p () (Poly Int) (PConst _12))
(define-fun let32!p () (Poly Int) (PMul let27!p let19!p))
(define-fun let35!p () (Poly Int) (PAdd (PAdd let34!p let33!p) let32!p))
(define-fun let30!p () (Poly Int) (PMul let27!p let28!p))
(define-fun let21!p () (Poly Int) (PConst _13))
(define-fun let26!p () (Poly Int) (PMul let21!p let19!p))
(define-fun let29!p () (Poly Int) (PAdd (PAdd let28!p let27!p) let26!p))
(define-fun let24!p () (Poly Int) (PMul let21!p let22!p))
(define-fun let17!p () (Poly Int) (PConst _14))
(define-fun let20!p () (Poly Int) (PMul let17!p let19!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd let22!p let21!p) let20!p))
(define-fun let9!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _14 0)) ; native 2
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _13 0)) ; native 4
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _7 0)) ; native 6
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _12 0)) ; native 8
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _6 0)) ; native 10
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _11 0)) ; native 12
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _5 0)) ; native 14
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _10 0)) ; native 16
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _4 0)) ; native 18
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _9 0)) ; native 20
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _3 0)) ; native 22
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _8 0)) ; native 24
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _2 0)) ; native 26
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _1 0)) ; native 28
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _0 0)) ; native 30
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let92) ; native 32
(assert let90) ; native 33
(assert let88) ; native 34
(assert let86) ; native 35
(assert let84) ; native 36
(assert let82) ; native 37
(assert let80) ; native 38
(assert let78) ; native 39
(assert let75) ; native 40
(assert let73) ; native 41
(assert let71) ; native 42
(assert let69) ; native 43
(assert let67) ; native 44
(assert let65) ; native 45
(assert let63) ; native 46
(assert let61) ; native 47
(assert let55) ; native 48
(assert let49) ; native 49
(assert let43) ; native 50
(assert let37) ; native 51
(assert let31) ; native 52
(assert let25) ; native 53
(assert let18) ; native 54
(assert (not let16)) ; native 55
; selector definitions
(assert (= sel_1 (ite let7 1 0))) ; def sel_1
(assert (= sel_2 (ite let4 1 0))) ; def sel_2
(assert (= sel_3 (ite let1 1 0))) ; def sel_3
(assert (= sel_4 (ite let5 1 0))) ; def sel_4
(assert (= sel_5 (ite let6 1 0))) ; def sel_5
(assert (= sel_6 (ite let3 1 0))) ; def sel_6
(assert (= sel_7 (ite let2 1 0))) ; def sel_7
(assert (= sel_8 (ite let0 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let58!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let46!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let28!p let87!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let52!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let57!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let40!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let34!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let22!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let74!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let72!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let70!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let68!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let66!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let64!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let62!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let60!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let48!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let42!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let36!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let30!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let24!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let17!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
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
