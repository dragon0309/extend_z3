; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvmul_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 9/9/9/9 disj 0/0/0/0 neg 1/0/1/0 other 16/0/16/0; selectors 8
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
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun b () (_ BitVec 4))
(declare-fun a () (_ BitVec 4))
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Int fresh_pf3_sum_bit3)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 4) b)
(define-fun let5 () (_ BitVec 4) a)
(define-fun let6 () (_ BitVec 4) (bvmul let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf2_sum_bit2)
(define-fun let12 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf1_sum_bit1)
(define-fun let17 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf0_sum_bit0)
(define-fun let22 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let20 let15 let10))
(define-fun let27 () Int 8)
(define-fun let28 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let29 () Bool (= let28 let3))
(define-fun let30 () Int (ite let29 let27 let1))
(define-fun let31 () Int 4)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let31 let1))
(define-fun let35 () Int 2)
(define-fun let36 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let37 () Bool (= let36 let3))
(define-fun let38 () Int (ite let37 let35 let1))
(define-fun let39 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let2 let1))
(define-fun let42 () Int (+ let41 let38 let34 let30))
(define-fun let43 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let44 () Bool (= let43 let3))
(define-fun let45 () Int (ite let44 let27 let1))
(define-fun let46 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let47 () Bool (= let46 let3))
(define-fun let48 () Int (ite let47 let31 let1))
(define-fun let49 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let50 () Bool (= let49 let3))
(define-fun let51 () Int (ite let50 let35 let1))
(define-fun let52 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Int (+ let54 let51 let48 let45))
(define-fun let56 () Int (* let55 let42))
(define-fun let57 () Int 128)
(define-fun let58 () Int fresh_pf7_sum_bit7)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Int 64)
(define-fun let61 () Int fresh_pf6_sum_bit6)
(define-fun let62 () Int (* let61 let60))
(define-fun let63 () Int 32)
(define-fun let64 () Int fresh_pf5_sum_bit5)
(define-fun let65 () Int (* let64 let63))
(define-fun let66 () Int 16)
(define-fun let67 () Int fresh_pf4_sum_bit4)
(define-fun let68 () Int (* let67 let66))
(define-fun let69 () Int (* let0 let27))
(define-fun let70 () Int (* let11 let31))
(define-fun let71 () Int (* let16 let35))
(define-fun let72 () Int (+ let21 let71 let70 let69 let68 let65 let62 let59))
(define-fun let73 () Bool (= (mod (- let72 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let58 let58))
(define-fun let75 () Bool (= (mod (- let74 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int (* let61 let61))
(define-fun let77 () Bool (= (mod (- let76 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int (* let64 let64))
(define-fun let79 () Bool (= (mod (- let78 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int (* let67 let67))
(define-fun let81 () Bool (= (mod (- let80 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int (* let0 let0))
(define-fun let83 () Bool (= (mod (- let82 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int (* let11 let11))
(define-fun let85 () Bool (= (mod (- let84 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let16 let16))
(define-fun let87 () Bool (= (mod (- let86 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let21 let21))
(define-fun let89 () Bool (= (mod (- let88 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Bool (and let89 let87 let85 let83 let81 let79 let77 let75 let73))
(define-fun let91 () Bool (=> let90 let26))
(define-fun let92 () Bool (not let91))
(define-fun let21!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let88!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let86!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let84!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let82!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let67!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let80!p () (Poly Int) (PMul let67!p let67!p))
(define-fun let64!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let78!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let76!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let74!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let35!p () (Poly Int) (PConst 2))
(define-fun let71!p () (Poly Int) (PMul let16!p let35!p))
(define-fun let31!p () (Poly Int) (PConst 4))
(define-fun let70!p () (Poly Int) (PMul let11!p let31!p))
(define-fun let27!p () (Poly Int) (PConst 8))
(define-fun let69!p () (Poly Int) (PMul let0!p let27!p))
(define-fun let66!p () (Poly Int) (PConst 16))
(define-fun let68!p () (Poly Int) (PMul let67!p let66!p))
(define-fun let63!p () (Poly Int) (PConst 32))
(define-fun let65!p () (Poly Int) (PMul let64!p let63!p))
(define-fun let60!p () (Poly Int) (PConst 64))
(define-fun let62!p () (Poly Int) (PMul let61!p let60!p))
(define-fun let57!p () (Poly Int) (PConst 128))
(define-fun let59!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let71!p) let70!p) let69!p) let68!p) let65!p) let62!p) let59!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_2) let35!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_3) let31!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_4) let27!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let55!p () (Poly Int) (PAdd (PAdd (PAdd let54!p let51!p) let48!p) let45!p))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_6) let35!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_7) let31!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_8) let27!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let41!p let38!p) let34!p) let30!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let42!p))
; native part
(assert (>= fresh_pf3_sum_bit3 0)) ; native 0
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_sum_bit2 0)) ; native 2
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_sum_bit1 0)) ; native 4
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_sum_bit0 0)) ; native 6
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf7_sum_bit7 0)) ; native 8
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf6_sum_bit6 0)) ; native 10
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf5_sum_bit5 0)) ; native 12
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf4_sum_bit4 0)) ; native 14
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let89) ; native 16
(assert let87) ; native 17
(assert let85) ; native 18
(assert let83) ; native 19
(assert let81) ; native 20
(assert let79) ; native 21
(assert let77) ; native 22
(assert let75) ; native 23
(assert let73) ; native 24
(assert (not let26)) ; native 25
; selector definitions
(assert (= sel_1 (ite let53 1 0))) ; def sel_1
(assert (= sel_2 (ite let50 1 0))) ; def sel_2
(assert (= sel_3 (ite let47 1 0))) ; def sel_3
(assert (= sel_4 (ite let44 1 0))) ; def sel_4
(assert (= sel_5 (ite let40 1 0))) ; def sel_5
(assert (= sel_6 (ite let37 1 0))) ; def sel_6
(assert (= sel_7 (ite let33 1 0))) ; def sel_7
(assert (= sel_8 (ite let29 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let88!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let86!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let84!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let82!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let80!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let78!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let76!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let74!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let72!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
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
