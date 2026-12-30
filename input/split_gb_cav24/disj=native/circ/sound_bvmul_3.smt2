; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvmul_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 7/7/7/7 disj 0/0/0/0 neg 1/0/1/0 other 12/0/12/0; selectors 6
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
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun b () (_ BitVec 3))
(declare-fun a () (_ BitVec 3))
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Int fresh_pf2_sum_bit2)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 3) b)
(define-fun let5 () (_ BitVec 3) a)
(define-fun let6 () (_ BitVec 3) (bvmul let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf1_sum_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf0_sum_bit0)
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let15 let10))
(define-fun let22 () Int 4)
(define-fun let23 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let24 () Bool (= let23 let3))
(define-fun let25 () Int (ite let24 let22 let1))
(define-fun let26 () Int 2)
(define-fun let27 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let26 let1))
(define-fun let30 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let31 () Bool (= let30 let3))
(define-fun let32 () Int (ite let31 let2 let1))
(define-fun let33 () Int (+ let32 let29 let25))
(define-fun let34 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let35 () Bool (= let34 let3))
(define-fun let36 () Int (ite let35 let22 let1))
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let26 let1))
(define-fun let40 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let41 () Bool (= let40 let3))
(define-fun let42 () Int (ite let41 let2 let1))
(define-fun let43 () Int (+ let42 let39 let36))
(define-fun let44 () Int (* let43 let33))
(define-fun let45 () Int 32)
(define-fun let46 () Int fresh_pf5_sum_bit5)
(define-fun let47 () Int (* let46 let45))
(define-fun let48 () Int 16)
(define-fun let49 () Int fresh_pf4_sum_bit4)
(define-fun let50 () Int (* let49 let48))
(define-fun let51 () Int 8)
(define-fun let52 () Int fresh_pf3_sum_bit3)
(define-fun let53 () Int (* let52 let51))
(define-fun let54 () Int (* let0 let22))
(define-fun let55 () Int (* let11 let26))
(define-fun let56 () Int (+ let16 let55 let54 let53 let50 let47))
(define-fun let57 () Bool (= (mod (- let56 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let46 let46))
(define-fun let59 () Bool (= (mod (- let58 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let49 let49))
(define-fun let61 () Bool (= (mod (- let60 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int (* let52 let52))
(define-fun let63 () Bool (= (mod (- let62 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let0 let0))
(define-fun let65 () Bool (= (mod (- let64 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let11 let11))
(define-fun let67 () Bool (= (mod (- let66 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let16 let16))
(define-fun let69 () Bool (= (mod (- let68 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let70 () Bool (and let69 let67 let65 let63 let61 let59 let57))
(define-fun let71 () Bool (=> let70 let21))
(define-fun let72 () Bool (not let71))
(define-fun let16!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let68!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let66!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let64!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let62!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let60!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let58!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let26!p () (Poly Int) (PConst 2))
(define-fun let55!p () (Poly Int) (PMul let11!p let26!p))
(define-fun let22!p () (Poly Int) (PConst 4))
(define-fun let54!p () (Poly Int) (PMul let0!p let22!p))
(define-fun let51!p () (Poly Int) (PConst 8))
(define-fun let53!p () (Poly Int) (PMul let52!p let51!p))
(define-fun let48!p () (Poly Int) (PConst 16))
(define-fun let50!p () (Poly Int) (PMul let49!p let48!p))
(define-fun let45!p () (Poly Int) (PConst 32))
(define-fun let47!p () (Poly Int) (PMul let46!p let45!p))
(define-fun let56!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let16!p let55!p) let54!p) let53!p) let50!p) let47!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let42!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_2) let26!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_3) let22!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let39!p) let36!p))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let29!p () (Poly Int) (PAdd (PMul (PConst sel_5) let26!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let25!p () (Poly Int) (PAdd (PMul (PConst sel_6) let22!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let32!p let29!p) let25!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let33!p))
; native part
(assert (>= fresh_pf2_sum_bit2 0)) ; native 0
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_sum_bit1 0)) ; native 2
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf0_sum_bit0 0)) ; native 4
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_sum_bit5 0)) ; native 6
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf4_sum_bit4 0)) ; native 8
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf3_sum_bit3 0)) ; native 10
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let69) ; native 12
(assert let67) ; native 13
(assert let65) ; native 14
(assert let63) ; native 15
(assert let61) ; native 16
(assert let59) ; native 17
(assert let57) ; native 18
(assert (not let21)) ; native 19
; selector definitions
(assert (= sel_1 (ite let41 1 0))) ; def sel_1
(assert (= sel_2 (ite let38 1 0))) ; def sel_2
(assert (= sel_3 (ite let35 1 0))) ; def sel_3
(assert (= sel_4 (ite let31 1 0))) ; def sel_4
(assert (= sel_5 (ite let28 1 0))) ; def sel_5
(assert (= sel_6 (ite let24 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let68!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let66!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let64!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let62!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let60!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let58!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let56!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
