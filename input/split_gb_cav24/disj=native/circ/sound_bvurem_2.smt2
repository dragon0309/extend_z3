; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_2.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/0/1/0 other 22/0/22/0; selectors 4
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
(declare-fun fresh_pf5_div_r_bit1 () Int)
(declare-fun b () (_ BitVec 2))
(declare-fun a () (_ BitVec 2))
(declare-fun fresh_pf4_div_r_bit0 () Int)
(declare-fun fresh_pf10_cmp_bit2 () Int)
(declare-fun fresh_pf7_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf9_cmp_bit1 () Int)
(declare-fun fresh_pf8_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf6_is_zero_inv () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Int fresh_pf5_div_r_bit1)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 2) b)
(define-fun let5 () (_ BitVec 2) a)
(define-fun let6 () (_ BitVec 2) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf4_div_r_bit0)
(define-fun let12 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Bool (and let15 let10))
(define-fun let17 () Int fresh_pf10_cmp_bit2)
(define-fun let18 () Int fresh_pf7_is_zero)
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let19 let2))
(define-fun let21 () Int (* let20 let17))
(define-fun let22 () Bool (= (mod (- let21 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let23 () Int 4)
(define-fun let24 () Int 2)
(define-fun let25 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let26 () Bool (= let25 let3))
(define-fun let27 () Int (ite let26 let24 let1))
(define-fun let28 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let29 () Bool (= let28 let3))
(define-fun let30 () Int (ite let29 let2 let1))
(define-fun let31 () Int (+ let30 let27))
(define-fun let32 () Int (- let31))
(define-fun let33 () Int fresh_pf1_div_r)
(define-fun let34 () Int (+ let33 let32 let23))
(define-fun let35 () Int (* let17 let23))
(define-fun let36 () Int fresh_pf9_cmp_bit1)
(define-fun let37 () Int (* let36 let24))
(define-fun let38 () Int fresh_pf8_cmp_bit0)
(define-fun let39 () Int (+ let38 let37 let35))
(define-fun let40 () Bool (= (mod (- let39 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int (* let17 let17))
(define-fun let42 () Bool (= (mod (- let41 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int (* let36 let36))
(define-fun let44 () Bool (= (mod (- let43 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let38 let38))
(define-fun let46 () Bool (= (mod (- let45 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184510)
(define-fun let48 () Int fresh_pf0_div_q)
(define-fun let49 () Int (+ let48 let47))
(define-fun let50 () Int (* let18 let49))
(define-fun let51 () Bool (= (mod (- let50 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int fresh_pf6_is_zero_inv)
(define-fun let53 () Int (* let52 let49))
(define-fun let54 () Bool (= (mod (- let53 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let55 () Int (- let33))
(define-fun let56 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let57 () Bool (= let56 let3))
(define-fun let58 () Int (ite let57 let24 let1))
(define-fun let59 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let60 () Bool (= let59 let3))
(define-fun let61 () Int (ite let60 let2 let1))
(define-fun let62 () Int (+ let61 let58))
(define-fun let63 () Int (+ let62 let55))
(define-fun let64 () Int (* let48 let31))
(define-fun let65 () Bool (= (mod (- let64 let63) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int (* let0 let24))
(define-fun let67 () Int (+ let11 let66))
(define-fun let68 () Bool (= (mod (- let67 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let0 let0))
(define-fun let70 () Bool (= (mod (- let69 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let11 let11))
(define-fun let72 () Bool (= (mod (- let71 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int fresh_pf3_div_q_bit1)
(define-fun let74 () Int (* let73 let24))
(define-fun let75 () Int fresh_pf2_div_q_bit0)
(define-fun let76 () Int (+ let75 let74))
(define-fun let77 () Bool (= (mod (- let76 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let73 let73))
(define-fun let79 () Bool (= (mod (- let78 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let75 let75))
(define-fun let81 () Bool (= (mod (- let80 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Bool (and let81 let79 let77 let72 let70 let68 let65 let54 let51 let46 let44 let42 let40 let22))
(define-fun let83 () Bool (=> let82 let16))
(define-fun let84 () Bool (not let83))
(define-fun let75!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let80!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let78!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let24!p () (Poly Int) (PConst 2))
(define-fun let74!p () (Poly Int) (PMul let73!p let24!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let74!p))
(define-fun let48!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let11!p () (Poly Int) (PConst fresh_pf4_div_r_bit0))
(define-fun let71!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_div_r_bit1))
(define-fun let69!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let66!p () (Poly Int) (PMul let0!p let24!p))
(define-fun let67!p () (Poly Int) (PAdd let11!p let66!p))
(define-fun let33!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_2) let24!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let31!p () (Poly Int) (PAdd let30!p let27!p))
(define-fun let64!p () (Poly Int) (PMul let48!p let31!p))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_4) let24!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd let61!p let58!p))
(define-fun let55!p () (Poly Int) (PNeg let33!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let55!p))
(define-fun let52!p () (Poly Int) (PConst fresh_pf6_is_zero_inv))
(define-fun let47!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184510))
(define-fun let49!p () (Poly Int) (PAdd let48!p let47!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let49!p))
(define-fun let18!p () (Poly Int) (PConst fresh_pf7_is_zero))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd let19!p let2!p))
(define-fun let50!p () (Poly Int) (PMul let18!p let49!p))
(define-fun let38!p () (Poly Int) (PConst fresh_pf8_cmp_bit0))
(define-fun let45!p () (Poly Int) (PMul let38!p let38!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf9_cmp_bit1))
(define-fun let43!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let17!p () (Poly Int) (PConst fresh_pf10_cmp_bit2))
(define-fun let41!p () (Poly Int) (PMul let17!p let17!p))
(define-fun let37!p () (Poly Int) (PMul let36!p let24!p))
(define-fun let23!p () (Poly Int) (PConst 4))
(define-fun let35!p () (Poly Int) (PMul let17!p let23!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd let38!p let37!p) let35!p))
(define-fun let32!p () (Poly Int) (PNeg let31!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let33!p let32!p) let23!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let17!p))
; native part
(assert (>= fresh_pf5_div_r_bit1 0)) ; native 0
(assert (< fresh_pf5_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_div_r_bit0 0)) ; native 2
(assert (< fresh_pf4_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf10_cmp_bit2 0)) ; native 4
(assert (< fresh_pf10_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_is_zero 0)) ; native 6
(assert (< fresh_pf7_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_div_r 0)) ; native 8
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf9_cmp_bit1 0)) ; native 10
(assert (< fresh_pf9_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_cmp_bit0 0)) ; native 12
(assert (< fresh_pf8_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_div_q 0)) ; native 14
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf6_is_zero_inv 0)) ; native 16
(assert (< fresh_pf6_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 18
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 20
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert let81) ; native 22
(assert let79) ; native 23
(assert let77) ; native 24
(assert let72) ; native 25
(assert let70) ; native 26
(assert let68) ; native 27
(assert let65) ; native 28
(assert let54) ; native 29
(assert let51) ; native 30
(assert let46) ; native 31
(assert let44) ; native 32
(assert let42) ; native 33
(assert let40) ; native 34
(assert let22) ; native 35
(assert (not let16)) ; native 36
; selector definitions
(assert (= sel_1 (ite let29 1 0))) ; def sel_1
(assert (= sel_2 (ite let26 1 0))) ; def sel_2
(assert (= sel_3 (ite let60 1 0))) ; def sel_3
(assert (= sel_4 (ite let57 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let80!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let78!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let76!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let71!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let69!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let67!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let64!p let63!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let53!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let50!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let45!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let43!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let41!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let39!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let21!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
