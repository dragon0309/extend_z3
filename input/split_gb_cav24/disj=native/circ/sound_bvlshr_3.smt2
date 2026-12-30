; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_3.smt2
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
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b () (_ BitVec 3))
(declare-fun a () (_ BitVec 3))
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Int fresh_pf0_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 3) b)
(define-fun let5 () (_ BitVec 3) a)
(define-fun let6 () (_ BitVec 3) (bvlshr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf1_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf2_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let15 let10))
(define-fun let22 () Int 4)
(define-fun let23 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let24 () Bool (= let23 let3))
(define-fun let25 () Int (ite let24 let2 let1))
(define-fun let26 () Int (* let25 let22))
(define-fun let27 () Int 2)
(define-fun let28 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let29 () Bool (= let28 let3))
(define-fun let30 () Int (ite let29 let2 let1))
(define-fun let31 () Int (* let30 let27))
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Int (+ let34 let31 let26))
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (* let35 let27))
(define-fun let38 () Int (+ let37 let36))
(define-fun let39 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let2 let1))
(define-fun let42 () Int (* let41 let38))
(define-fun let43 () Int (+ let42 let35))
(define-fun let44 () Int (- let43))
(define-fun let45 () Int (* let43 let22))
(define-fun let46 () Int (+ let45 let44))
(define-fun let47 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Int (* let49 let46))
(define-fun let51 () Int (+ let50 let43))
(define-fun let52 () Int (- let51))
(define-fun let53 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let54 () Bool (= let53 let3))
(define-fun let55 () Int (ite let54 let2 let1))
(define-fun let56 () Int (* let55 let52))
(define-fun let57 () Int (+ let56 let51))
(define-fun let58 () Int 32)
(define-fun let59 () Int fresh_pf5_shift_bit5)
(define-fun let60 () Int (* let59 let58))
(define-fun let61 () Int 16)
(define-fun let62 () Int fresh_pf4_shift_bit4)
(define-fun let63 () Int (* let62 let61))
(define-fun let64 () Int 8)
(define-fun let65 () Int fresh_pf3_shift_bit3)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Int (* let16 let22))
(define-fun let68 () Int (* let11 let27))
(define-fun let69 () Int (+ let0 let68 let67 let66 let63 let60))
(define-fun let70 () Bool (= (mod (- let69 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let59 let59))
(define-fun let72 () Bool (= (mod (- let71 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let62 let62))
(define-fun let74 () Bool (= (mod (- let73 let62) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let65 let65))
(define-fun let76 () Bool (= (mod (- let75 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int (* let16 let16))
(define-fun let78 () Bool (= (mod (- let77 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let11 let11))
(define-fun let80 () Bool (= (mod (- let79 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let0 let0))
(define-fun let82 () Bool (= (mod (- let81 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Bool (and let82 let80 let78 let76 let74 let72 let70))
(define-fun let84 () Bool (=> let83 let21))
(define-fun let85 () Bool (not let84))
(define-fun let0!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let81!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let79!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let77!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let75!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let62!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let73!p () (Poly Int) (PMul let62!p let62!p))
(define-fun let59!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let71!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let27!p () (Poly Int) (PConst 2))
(define-fun let68!p () (Poly Int) (PMul let11!p let27!p))
(define-fun let22!p () (Poly Int) (PConst 4))
(define-fun let67!p () (Poly Int) (PMul let16!p let22!p))
(define-fun let64!p () (Poly Int) (PConst 8))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let61!p () (Poly Int) (PConst 16))
(define-fun let63!p () (Poly Int) (PMul let62!p let61!p))
(define-fun let58!p () (Poly Int) (PConst 32))
(define-fun let60!p () (Poly Int) (PMul let59!p let58!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let68!p) let67!p) let66!p) let63!p) let60!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let31!p () (Poly Int) (PMul let30!p let27!p))
(define-fun let25!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let26!p () (Poly Int) (PMul let25!p let22!p))
(define-fun let35!p () (Poly Int) (PAdd (PAdd let34!p let31!p) let26!p))
(define-fun let37!p () (Poly Int) (PMul let35!p let27!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let38!p () (Poly Int) (PAdd let37!p let36!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let38!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let35!p))
(define-fun let45!p () (Poly Int) (PMul let43!p let22!p))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let46!p () (Poly Int) (PAdd let45!p let44!p))
(define-fun let50!p () (Poly Int) (PMul let49!p let46!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let43!p))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let52!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let51!p))
; native part
(assert (>= fresh_pf0_shift_bit0 0)) ; native 0
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_shift_bit1 0)) ; native 2
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_shift_bit2 0)) ; native 4
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_shift_bit5 0)) ; native 6
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf4_shift_bit4 0)) ; native 8
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf3_shift_bit3 0)) ; native 10
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let82) ; native 12
(assert let80) ; native 13
(assert let78) ; native 14
(assert let76) ; native 15
(assert let74) ; native 16
(assert let72) ; native 17
(assert let70) ; native 18
(assert (not let21)) ; native 19
; selector definitions
(assert (= sel_1 (ite let54 1 0))) ; def sel_1
(assert (= sel_2 (ite let48 1 0))) ; def sel_2
(assert (= sel_3 (ite let40 1 0))) ; def sel_3
(assert (= sel_4 (ite let33 1 0))) ; def sel_4
(assert (= sel_5 (ite let29 1 0))) ; def sel_5
(assert (= sel_6 (ite let24 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let81!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let79!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let77!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let75!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let73!p let62!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let71!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let69!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
