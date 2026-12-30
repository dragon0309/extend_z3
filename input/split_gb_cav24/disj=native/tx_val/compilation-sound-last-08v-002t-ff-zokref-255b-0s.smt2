; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-08v-002t-ff-zokref-255b-0s.smt2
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
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun h () Bool)
(declare-fun g () Bool)
(declare-fun f () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun a () Bool)
(declare-fun out () Int)
(declare-fun _15 () Int)
(declare-fun _8 () Int)
(declare-fun _14 () Int)
(declare-fun _7 () Int)
(declare-fun _13 () Int)
(declare-fun _6 () Int)
(declare-fun _12 () Int)
(declare-fun _5 () Int)
(declare-fun _11 () Int)
(declare-fun _2 () Int)
(declare-fun _10 () Int)
(declare-fun _1 () Int)
(declare-fun _0 () Int)
(declare-fun _4 () Int)
(declare-fun _3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool e)
(define-fun let1 () Bool d)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Bool h)
(define-fun let4 () Bool g)
(define-fun let5 () Bool f)
(define-fun let6 () Bool c)
(define-fun let7 () Bool b)
(define-fun let8 () Bool a)
(define-fun let9 () Bool (and let8 let7 let6 let5 let4 let3 let2))
(define-fun let10 () Int out)
(define-fun let11 () Int 1)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (= let12 let9))
(define-fun let14 () Int 0)
(define-fun let15 () Bool (= (mod (- let14 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (or let12 let15))
(define-fun let17 () Bool (and let16 let13))
(define-fun let18 () Int _15)
(define-fun let19 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let20 () Int _8)
(define-fun let21 () Int (* let20 let19))
(define-fun let22 () Int (+ let21 let11))
(define-fun let23 () Int _14)
(define-fun let24 () Int (* let23 let22))
(define-fun let25 () Bool (= (mod (- let24 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int _7)
(define-fun let27 () Int _13)
(define-fun let28 () Int (* let27 let26))
(define-fun let29 () Bool (= (mod (- let28 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int _6)
(define-fun let31 () Int _12)
(define-fun let32 () Int (* let31 let30))
(define-fun let33 () Bool (= (mod (- let32 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let34 () Int _5)
(define-fun let35 () Int _11)
(define-fun let36 () Int (* let35 let34))
(define-fun let37 () Bool (= (mod (- let36 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int _2)
(define-fun let39 () Int _10)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Bool (= (mod (- let40 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int _1)
(define-fun let43 () Int _0)
(define-fun let44 () Int (* let43 let42))
(define-fun let45 () Bool (= (mod (- let44 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int _4)
(define-fun let47 () Int (* let46 let19))
(define-fun let48 () Int _3)
(define-fun let49 () Int (+ let48 let47))
(define-fun let50 () Int (* let49 let49))
(define-fun let51 () Bool (= (mod (- let50 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let26 let26))
(define-fun let53 () Bool (= (mod (- let52 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let30 let30))
(define-fun let55 () Bool (= (mod (- let54 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let34 let34))
(define-fun let57 () Bool (= (mod (- let56 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let46 let46))
(define-fun let59 () Bool (= (mod (- let58 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let48 let48))
(define-fun let61 () Bool (= (mod (- let60 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let38 let38))
(define-fun let63 () Bool (= (mod (- let62 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let42 let42))
(define-fun let65 () Bool (= (mod (- let64 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let43 let43))
(define-fun let67 () Bool (= (mod (- let66 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Bool (and let67 let65 let63 let61 let59 let57 let55 let53 let51 let45 let41 let37 let33 let29 let25))
(define-fun let69 () Int (ite let1 let11 let14))
(define-fun let70 () Bool (= (mod (- let48 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (ite let8 let11 let14))
(define-fun let72 () Bool (= (mod (- let43 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (ite let4 let11 let14))
(define-fun let74 () Bool (= (mod (- let30 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (ite let5 let11 let14))
(define-fun let76 () Bool (= (mod (- let34 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (ite let0 let11 let14))
(define-fun let78 () Bool (= (mod (- let46 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (ite let7 let11 let14))
(define-fun let80 () Bool (= (mod (- let42 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (ite let3 let11 let14))
(define-fun let82 () Bool (= (mod (- let26 let81) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (ite let6 let11 let14))
(define-fun let84 () Bool (= (mod (- let38 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Bool (and let84 let82 let80 let78 let76 let74 let72 let70))
(define-fun let86 () Bool (and let85 let68))
(define-fun let87 () Bool (=> let86 let17))
(define-fun let88 () Bool (not let87))
(define-fun let38!p () (Poly Int) (PConst _2))
(define-fun let11!p () (Poly Int) (PConst 1))
(define-fun let14!p () (Poly Int) (PConst 0))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_1) let11!p) (PMul (PSub (PConst 1) (PConst sel_1)) let14!p)))
(define-fun let26!p () (Poly Int) (PConst _7))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_2) let11!p) (PMul (PSub (PConst 1) (PConst sel_2)) let14!p)))
(define-fun let42!p () (Poly Int) (PConst _1))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_3) let11!p) (PMul (PSub (PConst 1) (PConst sel_3)) let14!p)))
(define-fun let46!p () (Poly Int) (PConst _4))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_4) let11!p) (PMul (PSub (PConst 1) (PConst sel_4)) let14!p)))
(define-fun let34!p () (Poly Int) (PConst _5))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_5) let11!p) (PMul (PSub (PConst 1) (PConst sel_5)) let14!p)))
(define-fun let30!p () (Poly Int) (PConst _6))
(define-fun let73!p () (Poly Int) (PAdd (PMul (PConst sel_6) let11!p) (PMul (PSub (PConst 1) (PConst sel_6)) let14!p)))
(define-fun let43!p () (Poly Int) (PConst _0))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_7) let11!p) (PMul (PSub (PConst 1) (PConst sel_7)) let14!p)))
(define-fun let48!p () (Poly Int) (PConst _3))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_8) let11!p) (PMul (PSub (PConst 1) (PConst sel_8)) let14!p)))
(define-fun let66!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let64!p () (Poly Int) (PMul let42!p let42!p))
(define-fun let62!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let60!p () (Poly Int) (PMul let48!p let48!p))
(define-fun let58!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let56!p () (Poly Int) (PMul let34!p let34!p))
(define-fun let54!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let52!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let19!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let47!p () (Poly Int) (PMul let46!p let19!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let47!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let20!p () (Poly Int) (PConst _8))
(define-fun let44!p () (Poly Int) (PMul let43!p let42!p))
(define-fun let39!p () (Poly Int) (PConst _10))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let35!p () (Poly Int) (PConst _11))
(define-fun let36!p () (Poly Int) (PMul let35!p let34!p))
(define-fun let31!p () (Poly Int) (PConst _12))
(define-fun let32!p () (Poly Int) (PMul let31!p let30!p))
(define-fun let27!p () (Poly Int) (PConst _13))
(define-fun let28!p () (Poly Int) (PMul let27!p let26!p))
(define-fun let23!p () (Poly Int) (PConst _14))
(define-fun let21!p () (Poly Int) (PMul let20!p let19!p))
(define-fun let22!p () (Poly Int) (PAdd let21!p let11!p))
(define-fun let24!p () (Poly Int) (PMul let23!p let22!p))
(define-fun let18!p () (Poly Int) (PConst _15))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _15 0)) ; native 2
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _8 0)) ; native 4
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _14 0)) ; native 6
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _7 0)) ; native 8
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _13 0)) ; native 10
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _6 0)) ; native 12
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _12 0)) ; native 14
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _5 0)) ; native 16
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _11 0)) ; native 18
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _2 0)) ; native 20
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _10 0)) ; native 22
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _1 0)) ; native 24
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _0 0)) ; native 26
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _4 0)) ; native 28
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _3 0)) ; native 30
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let84) ; native 32
(assert let82) ; native 33
(assert let80) ; native 34
(assert let78) ; native 35
(assert let76) ; native 36
(assert let74) ; native 37
(assert let72) ; native 38
(assert let70) ; native 39
(assert let67) ; native 40
(assert let65) ; native 41
(assert let63) ; native 42
(assert let61) ; native 43
(assert let59) ; native 44
(assert let57) ; native 45
(assert let55) ; native 46
(assert let53) ; native 47
(assert let51) ; native 48
(assert let45) ; native 49
(assert let41) ; native 50
(assert let37) ; native 51
(assert let33) ; native 52
(assert let29) ; native 53
(assert let25) ; native 54
(assert (not let17)) ; native 55
; selector definitions
(assert (= sel_1 (ite let6 1 0))) ; def sel_1
(assert (= sel_2 (ite let3 1 0))) ; def sel_2
(assert (= sel_3 (ite let7 1 0))) ; def sel_3
(assert (= sel_4 (ite let0 1 0))) ; def sel_4
(assert (= sel_5 (ite let5 1 0))) ; def sel_5
(assert (= sel_6 (ite let4 1 0))) ; def sel_6
(assert (= sel_7 (ite let8 1 0))) ; def sel_7
(assert (= sel_8 (ite let1 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let38!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let26!p let81!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let42!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let46!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let34!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let30!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let43!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let48!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let66!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let64!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let62!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let60!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let58!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let56!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let54!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let52!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let50!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let44!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let40!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let36!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let32!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let28!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let24!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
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
