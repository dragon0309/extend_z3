; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/6 disj 0/0/0/0 neg 1/0/1/0 other 10/0/10/0; selectors 8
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
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun b () (_ BitVec 4))
(declare-fun a () (_ BitVec 4))
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Int fresh_pf3_sub_bit3)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 4) b)
(define-fun let5 () (_ BitVec 4) a)
(define-fun let6 () (_ BitVec 4) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf2_sub_bit2)
(define-fun let12 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf1_sub_bit1)
(define-fun let17 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf0_sub_bit0)
(define-fun let22 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let20 let15 let10))
(define-fun let27 () Int 16)
(define-fun let28 () Int 8)
(define-fun let29 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let30 () Bool (= let29 let3))
(define-fun let31 () Int (ite let30 let28 let1))
(define-fun let32 () Int 4)
(define-fun let33 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let34 () Bool (= let33 let3))
(define-fun let35 () Int (ite let34 let32 let1))
(define-fun let36 () Int 2)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let36 let1))
(define-fun let40 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let41 () Bool (= let40 let3))
(define-fun let42 () Int (ite let41 let2 let1))
(define-fun let43 () Int (+ let42 let39 let35 let31))
(define-fun let44 () Int (- let43))
(define-fun let45 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let46 () Bool (= let45 let3))
(define-fun let47 () Int (ite let46 let28 let1))
(define-fun let48 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let32 let1))
(define-fun let51 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let52 () Bool (= let51 let3))
(define-fun let53 () Int (ite let52 let36 let1))
(define-fun let54 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let55 () Bool (= let54 let3))
(define-fun let56 () Int (ite let55 let2 let1))
(define-fun let57 () Int (+ let56 let53 let50 let47))
(define-fun let58 () Int (+ let57 let44 let27))
(define-fun let59 () Int fresh_pf4_sub_bit4)
(define-fun let60 () Int (* let59 let27))
(define-fun let61 () Int (* let0 let28))
(define-fun let62 () Int (* let11 let32))
(define-fun let63 () Int (* let16 let36))
(define-fun let64 () Int (+ let21 let63 let62 let61 let60))
(define-fun let65 () Bool (= (mod (- let64 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let59 let59))
(define-fun let67 () Bool (= (mod (- let66 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let0 let0))
(define-fun let69 () Bool (= (mod (- let68 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Int (* let11 let11))
(define-fun let71 () Bool (= (mod (- let70 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int (* let16 let16))
(define-fun let73 () Bool (= (mod (- let72 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let21 let21))
(define-fun let75 () Bool (= (mod (- let74 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let73 let71 let69 let67 let65))
(define-fun let77 () Bool (=> let76 let26))
(define-fun let78 () Bool (not let77))
(define-fun let21!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let74!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let72!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let70!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let68!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let66!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let36!p () (Poly Int) (PConst 2))
(define-fun let63!p () (Poly Int) (PMul let16!p let36!p))
(define-fun let32!p () (Poly Int) (PConst 4))
(define-fun let62!p () (Poly Int) (PMul let11!p let32!p))
(define-fun let28!p () (Poly Int) (PConst 8))
(define-fun let61!p () (Poly Int) (PMul let0!p let28!p))
(define-fun let27!p () (Poly Int) (PConst 16))
(define-fun let60!p () (Poly Int) (PMul let59!p let27!p))
(define-fun let64!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let21!p let63!p) let62!p) let61!p) let60!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let53!p () (Poly Int) (PAdd (PMul (PConst sel_2) let36!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_3) let32!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_4) let28!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let57!p () (Poly Int) (PAdd (PAdd (PAdd let56!p let53!p) let50!p) let47!p))
(define-fun let42!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_6) let36!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_7) let32!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_8) let28!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let43!p () (Poly Int) (PAdd (PAdd (PAdd let42!p let39!p) let35!p) let31!p))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let57!p let44!p) let27!p))
; native part
(assert (>= fresh_pf3_sub_bit3 0)) ; native 0
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_sub_bit2 0)) ; native 2
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_sub_bit1 0)) ; native 4
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_sub_bit0 0)) ; native 6
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf4_sub_bit4 0)) ; native 8
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert let75) ; native 10
(assert let73) ; native 11
(assert let71) ; native 12
(assert let69) ; native 13
(assert let67) ; native 14
(assert let65) ; native 15
(assert (not let26)) ; native 16
; selector definitions
(assert (= sel_1 (ite let55 1 0))) ; def sel_1
(assert (= sel_2 (ite let52 1 0))) ; def sel_2
(assert (= sel_3 (ite let49 1 0))) ; def sel_3
(assert (= sel_4 (ite let46 1 0))) ; def sel_4
(assert (= sel_5 (ite let41 1 0))) ; def sel_5
(assert (= sel_6 (ite let38 1 0))) ; def sel_6
(assert (= sel_7 (ite let34 1 0))) ; def sel_7
(assert (= sel_8 (ite let30 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let74!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 10
(assert (eqmodP1 let72!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 11
(assert (eqmodP1 let70!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let68!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let66!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let64!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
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
