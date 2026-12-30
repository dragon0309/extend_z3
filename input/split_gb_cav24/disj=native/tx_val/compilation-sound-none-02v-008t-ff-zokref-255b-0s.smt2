; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-02v-008t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 11/11/11/11 disj 0/0/0/0 neg 1/0/1/0 other 18/0/18/0; selectors 2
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
(declare-fun _20 () Int)
(declare-fun _17 () Int)
(declare-fun _6 () Int)
(declare-fun _4 () Int)
(declare-fun _12 () Int)
(declare-fun _11 () Int)
(declare-fun _0 () Int)
(declare-fun _1 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool (not let0))
(define-fun let2 () Bool (not let1))
(define-fun let3 () Bool (= let2 let0))
(define-fun let4 () Bool b)
(define-fun let5 () Bool (= let4 let4))
(define-fun let6 () Bool (= let2 let4))
(define-fun let7 () Bool (ite let1 let0 let6))
(define-fun let8 () Bool (ite let6 let7 let5))
(define-fun let9 () Bool (or let8 let3))
(define-fun let10 () Int out)
(define-fun let11 () Int 1)
(define-fun let12 () Bool (= (mod (- let11 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Bool (= let12 let9))
(define-fun let14 () Int 0)
(define-fun let15 () Bool (= (mod (- let14 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (or let12 let15))
(define-fun let17 () Bool (and let16 let13))
(define-fun let18 () Int _20)
(define-fun let19 () Bool (= (mod (- let18 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let20 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let21 () Int (* let18 let20))
(define-fun let22 () Int _17)
(define-fun let23 () Int _6)
(define-fun let24 () Int _4)
(define-fun let25 () Int (* let24 let20))
(define-fun let26 () Int (+ let25 let23 let22 let21 let11))
(define-fun let27 () Int (+ let25 let11))
(define-fun let28 () Int (+ let23 let22))
(define-fun let29 () Int (* let28 let27))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int _12)
(define-fun let32 () Int _11)
(define-fun let33 () Int (+ let32 let31))
(define-fun let34 () Int (* let23 let20))
(define-fun let35 () Int (+ let34 let11))
(define-fun let36 () Int (* let35 let33))
(define-fun let37 () Bool (= (mod (- let36 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let38 () Int _0)
(define-fun let39 () Int (* let38 let35))
(define-fun let40 () Bool (= (mod (- let39 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let38 let20))
(define-fun let42 () Int (+ let41 let11))
(define-fun let43 () Int (* let42 let38))
(define-fun let44 () Bool (= (mod (- let43 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int _1)
(define-fun let46 () Int (* let45 let20))
(define-fun let47 () Int (+ let38 let46))
(define-fun let48 () Int (* let47 let47))
(define-fun let49 () Bool (= (mod (- let48 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Bool (= (mod (- let14 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let45 let45))
(define-fun let52 () Bool (= (mod (- let51 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int (* let38 let38))
(define-fun let54 () Bool (= (mod (- let53 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Bool (and let54 let52 let50 let49 let44 let40 let37 let30 let19))
(define-fun let56 () Int (ite let4 let11 let14))
(define-fun let57 () Bool (= (mod (- let45 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (ite let0 let11 let14))
(define-fun let59 () Bool (= (mod (- let38 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Bool (and let59 let57))
(define-fun let61 () Bool (and let60 let55))
(define-fun let62 () Bool (=> let61 let17))
(define-fun let63 () Bool (not let62))
(define-fun let38!p () (Poly Int) (PConst _0))
(define-fun let11!p () (Poly Int) (PConst 1))
(define-fun let14!p () (Poly Int) (PConst 0))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_1) let11!p) (PMul (PSub (PConst 1) (PConst sel_1)) let14!p)))
(define-fun let45!p () (Poly Int) (PConst _1))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_2) let11!p) (PMul (PSub (PConst 1) (PConst sel_2)) let14!p)))
(define-fun let53!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let51!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let24!p () (Poly Int) (PConst _4))
(define-fun let20!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let46!p () (Poly Int) (PMul let45!p let20!p))
(define-fun let47!p () (Poly Int) (PAdd let38!p let46!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let23!p () (Poly Int) (PConst _6))
(define-fun let41!p () (Poly Int) (PMul let38!p let20!p))
(define-fun let42!p () (Poly Int) (PAdd let41!p let11!p))
(define-fun let43!p () (Poly Int) (PMul let42!p let38!p))
(define-fun let32!p () (Poly Int) (PConst _11))
(define-fun let34!p () (Poly Int) (PMul let23!p let20!p))
(define-fun let35!p () (Poly Int) (PAdd let34!p let11!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let35!p))
(define-fun let31!p () (Poly Int) (PConst _12))
(define-fun let33!p () (Poly Int) (PAdd let32!p let31!p))
(define-fun let36!p () (Poly Int) (PMul let35!p let33!p))
(define-fun let22!p () (Poly Int) (PConst _17))
(define-fun let28!p () (Poly Int) (PAdd let23!p let22!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let20!p))
(define-fun let27!p () (Poly Int) (PAdd let25!p let11!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let27!p))
(define-fun let18!p () (Poly Int) (PConst _20))
(define-fun let21!p () (Poly Int) (PMul let18!p let20!p))
(define-fun let26!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let25!p let23!p) let22!p) let21!p) let11!p))
(define-fun let10!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _20 0)) ; native 2
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _17 0)) ; native 4
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _6 0)) ; native 6
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _4 0)) ; native 8
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _12 0)) ; native 10
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _11 0)) ; native 12
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _0 0)) ; native 14
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _1 0)) ; native 16
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert let59) ; native 18
(assert let57) ; native 19
(assert let54) ; native 20
(assert let52) ; native 21
(assert let50) ; native 22
(assert let49) ; native 23
(assert let44) ; native 24
(assert let40) ; native 25
(assert let37) ; native 26
(assert let30) ; native 27
(assert let19) ; native 28
(assert (not let17)) ; native 29
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let4 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let38!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let45!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let53!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let51!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let14!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let48!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let43!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let39!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let36!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let29!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let18!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
