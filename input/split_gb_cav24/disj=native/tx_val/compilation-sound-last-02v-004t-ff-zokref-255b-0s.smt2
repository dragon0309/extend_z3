; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-02v-004t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 2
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
(declare-fun a () Bool)
(declare-fun b () Bool)
(declare-fun out () Int)
(declare-fun _10 () Int)
(declare-fun _2 () Int)
(declare-fun _8 () Int)
(declare-fun _7 () Int)
(declare-fun _0 () Int)
(declare-fun _1 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool b)
(define-fun let2 () Bool (=> let1 let0))
(define-fun let3 () Bool (not let2))
(define-fun let4 () Bool (ite let2 let1 let0))
(define-fun let5 () Bool (and let4 let3))
(define-fun let6 () Int out)
(define-fun let7 () Int 1)
(define-fun let8 () Bool (= (mod (- let7 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (= let8 let5))
(define-fun let10 () Int 0)
(define-fun let11 () Bool (= (mod (- let10 let6) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let12 () Bool (or let8 let11))
(define-fun let13 () Bool (and let12 let9))
(define-fun let14 () Int _10)
(define-fun let15 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let16 () Int _2)
(define-fun let17 () Int (* let16 let15))
(define-fun let18 () Int (+ let17 let7))
(define-fun let19 () Int _8)
(define-fun let20 () Int _7)
(define-fun let21 () Int (+ let20 let19))
(define-fun let22 () Int (* let21 let18))
(define-fun let23 () Bool (= (mod (- let22 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Int _0)
(define-fun let25 () Int (* let18 let24))
(define-fun let26 () Bool (= (mod (- let25 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int _1)
(define-fun let28 () Int (* let16 let27))
(define-fun let29 () Bool (= (mod (- let28 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let30 () Int (* let27 let15))
(define-fun let31 () Int (+ let24 let30 let17 let7))
(define-fun let32 () Int (+ let30 let7))
(define-fun let33 () Int (* let32 let24))
(define-fun let34 () Bool (= (mod (- let33 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int (* let27 let27))
(define-fun let36 () Bool (= (mod (- let35 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let37 () Int (* let24 let24))
(define-fun let38 () Bool (= (mod (- let37 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Bool (and let38 let36 let34 let29 let26 let23))
(define-fun let40 () Int (ite let0 let7 let10))
(define-fun let41 () Bool (= (mod (- let24 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (ite let1 let7 let10))
(define-fun let43 () Bool (= (mod (- let27 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Bool (and let43 let41))
(define-fun let45 () Bool (and let44 let39))
(define-fun let46 () Bool (=> let45 let13))
(define-fun let47 () Bool (not let46))
(define-fun let27!p () (Poly Int) (PConst _1))
(define-fun let7!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let42!p () (Poly Int) (PAdd (PMul (PConst sel_1) let7!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst _0))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_2) let7!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let37!p () (Poly Int) (PMul let24!p let24!p))
(define-fun let35!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let15!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let30!p () (Poly Int) (PMul let27!p let15!p))
(define-fun let32!p () (Poly Int) (PAdd let30!p let7!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let24!p))
(define-fun let16!p () (Poly Int) (PConst _2))
(define-fun let17!p () (Poly Int) (PMul let16!p let15!p))
(define-fun let31!p () (Poly Int) (PAdd (PAdd (PAdd let24!p let30!p) let17!p) let7!p))
(define-fun let28!p () (Poly Int) (PMul let16!p let27!p))
(define-fun let20!p () (Poly Int) (PConst _7))
(define-fun let18!p () (Poly Int) (PAdd let17!p let7!p))
(define-fun let25!p () (Poly Int) (PMul let18!p let24!p))
(define-fun let19!p () (Poly Int) (PConst _8))
(define-fun let21!p () (Poly Int) (PAdd let20!p let19!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let18!p))
(define-fun let14!p () (Poly Int) (PConst _10))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _10 0)) ; native 2
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _2 0)) ; native 4
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _8 0)) ; native 6
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _7 0)) ; native 8
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _0 0)) ; native 10
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _1 0)) ; native 12
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let43) ; native 14
(assert let41) ; native 15
(assert let38) ; native 16
(assert let36) ; native 17
(assert let34) ; native 18
(assert let29) ; native 19
(assert let26) ; native 20
(assert let23) ; native 21
(assert (not let13)) ; native 22
; selector definitions
(assert (= sel_1 (ite let1 1 0))) ; def sel_1
(assert (= sel_2 (ite let0 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let27!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let24!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let37!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let35!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let33!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let28!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let25!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let22!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
