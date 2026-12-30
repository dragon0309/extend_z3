; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-last-02v-004t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/1/1/1 other 32/0/32/0; selectors 0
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
(declare-fun _6_alt () Int)
(declare-fun _5_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun _4_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _6 () Int)
(declare-fun _5 () Int)
(declare-fun _0 () Int)
(declare-fun _4 () Int)
(declare-fun _3 () Int)
(declare-fun _1 () Int)
(declare-fun _2 () Int)
(declare-fun out_alt () Int)
(declare-fun out () Int)
(define-fun let0 () Int _6_alt)
(define-fun let1 () Int _5_alt)
(define-fun let2 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let3 () Int _0_alt)
(define-fun let4 () Int (* let3 let2))
(define-fun let5 () Int (+ let4 let1))
(define-fun let6 () Int (* let5 let5))
(define-fun let7 () Bool (= (mod (- let6 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let8 () Int _4_alt)
(define-fun let9 () Int (* let8 let3))
(define-fun let10 () Bool (= (mod (- let9 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int _3_alt)
(define-fun let12 () Int (* let11 let3))
(define-fun let13 () Bool (= (mod (- let12 let8) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Int _1_alt)
(define-fun let15 () Int _2_alt)
(define-fun let16 () Int (* let15 let14))
(define-fun let17 () Bool (= (mod (- let16 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let18 () Int (* let14 let3))
(define-fun let19 () Bool (= (mod (- let18 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int (* let14 let14))
(define-fun let21 () Bool (= (mod (- let20 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Int (* let3 let3))
(define-fun let23 () Bool (= (mod (- let22 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (and let23 let21 let19 let17 let13 let10 let7))
(define-fun let25 () Int _6)
(define-fun let26 () Int _5)
(define-fun let27 () Int _0)
(define-fun let28 () Int (* let27 let2))
(define-fun let29 () Int (+ let28 let26))
(define-fun let30 () Int (* let29 let29))
(define-fun let31 () Bool (= (mod (- let30 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let32 () Int _4)
(define-fun let33 () Int (* let32 let27))
(define-fun let34 () Bool (= (mod (- let33 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int _3)
(define-fun let36 () Int (* let35 let27))
(define-fun let37 () Bool (= (mod (- let36 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int _1)
(define-fun let39 () Int _2)
(define-fun let40 () Int (* let39 let38))
(define-fun let41 () Bool (= (mod (- let40 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int (* let38 let27))
(define-fun let43 () Bool (= (mod (- let42 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let44 () Int (* let38 let38))
(define-fun let45 () Bool (= (mod (- let44 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int (* let27 let27))
(define-fun let47 () Bool (= (mod (- let46 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let48 () Bool (and let47 let45 let43 let41 let37 let34 let31))
(define-fun let49 () Int out_alt)
(define-fun let50 () Int out)
(define-fun let51 () Bool (= (mod (- let50 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Bool (not let51))
(define-fun let53 () Bool (= (mod (- let38 let14) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Bool (= (mod (- let27 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Bool (and let54 let53))
(define-fun let56 () Bool (and let55 let52 let48 let24))
(define-fun let27!p () (Poly Int) (PConst _0))
(define-fun let3!p () (Poly Int) (PConst _0_alt))
(define-fun let38!p () (Poly Int) (PConst _1))
(define-fun let14!p () (Poly Int) (PConst _1_alt))
(define-fun let50!p () (Poly Int) (PConst out))
(define-fun let49!p () (Poly Int) (PConst out_alt))
(define-fun let46!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let44!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let42!p () (Poly Int) (PMul let38!p let27!p))
(define-fun let39!p () (Poly Int) (PConst _2))
(define-fun let40!p () (Poly Int) (PMul let39!p let38!p))
(define-fun let35!p () (Poly Int) (PConst _3))
(define-fun let36!p () (Poly Int) (PMul let35!p let27!p))
(define-fun let32!p () (Poly Int) (PConst _4))
(define-fun let33!p () (Poly Int) (PMul let32!p let27!p))
(define-fun let26!p () (Poly Int) (PConst _5))
(define-fun let2!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let28!p () (Poly Int) (PMul let27!p let2!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let26!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let29!p))
(define-fun let25!p () (Poly Int) (PConst _6))
(define-fun let22!p () (Poly Int) (PMul let3!p let3!p))
(define-fun let20!p () (Poly Int) (PMul let14!p let14!p))
(define-fun let18!p () (Poly Int) (PMul let14!p let3!p))
(define-fun let15!p () (Poly Int) (PConst _2_alt))
(define-fun let16!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let11!p () (Poly Int) (PConst _3_alt))
(define-fun let12!p () (Poly Int) (PMul let11!p let3!p))
(define-fun let8!p () (Poly Int) (PConst _4_alt))
(define-fun let9!p () (Poly Int) (PMul let8!p let3!p))
(define-fun let1!p () (Poly Int) (PConst _5_alt))
(define-fun let4!p () (Poly Int) (PMul let3!p let2!p))
(define-fun let5!p () (Poly Int) (PAdd let4!p let1!p))
(define-fun let6!p () (Poly Int) (PMul let5!p let5!p))
(define-fun let0!p () (Poly Int) (PConst _6_alt))
; native part
(assert (>= _6_alt 0)) ; native 0
(assert (< _6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _5_alt 0)) ; native 2
(assert (< _5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _0_alt 0)) ; native 4
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _4_alt 0)) ; native 6
(assert (< _4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _3_alt 0)) ; native 8
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _1_alt 0)) ; native 10
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _2_alt 0)) ; native 12
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _6 0)) ; native 14
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _5 0)) ; native 16
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _0 0)) ; native 18
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _4 0)) ; native 20
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _3 0)) ; native 22
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _1 0)) ; native 24
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _2 0)) ; native 26
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= out_alt 0)) ; native 28
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= out 0)) ; native 30
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let54) ; native 32
(assert let53) ; native 33
(assert let52) ; native 34
(assert let47) ; native 35
(assert let45) ; native 36
(assert let43) ; native 37
(assert let41) ; native 38
(assert let37) ; native 39
(assert let34) ; native 40
(assert let31) ; native 41
(assert let23) ; native 42
(assert let21) ; native 43
(assert let19) ; native 44
(assert let17) ; native 45
(assert let13) ; native 46
(assert let10) ; native 47
(assert let7) ; native 48
; algebraic part
(assert (eqmodP1 let27!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let38!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (not (eqmodP1 let50!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 34
(assert (eqmodP1 let46!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let44!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let42!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let40!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let36!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let33!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let30!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let22!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let20!p let14!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let18!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let16!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let12!p let8!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let9!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let6!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(check-sat)
(exit)
