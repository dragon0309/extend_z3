; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 7/7/7/7 disj 0/0/0/0 neg 1/0/1/0 other 12/0/12/0; selectors 10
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
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun b () (_ BitVec 5))
(declare-fun a () (_ BitVec 5))
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(declare-fun sel_9 () Int)
(declare-fun sel_10 () Int)
(define-fun let0 () Int fresh_pf4_sub_bit4)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 5) b)
(define-fun let5 () (_ BitVec 5) a)
(define-fun let6 () (_ BitVec 5) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_sub_bit3)
(define-fun let12 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf2_sub_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf1_sub_bit1)
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf0_sub_bit0)
(define-fun let27 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25 let20 let15 let10))
(define-fun let32 () Int 32)
(define-fun let33 () Int 16)
(define-fun let34 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let35 () Bool (= let34 let3))
(define-fun let36 () Int (ite let35 let33 let1))
(define-fun let37 () Int 8)
(define-fun let38 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let39 () Bool (= let38 let3))
(define-fun let40 () Int (ite let39 let37 let1))
(define-fun let41 () Int 4)
(define-fun let42 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let41 let1))
(define-fun let45 () Int 2)
(define-fun let46 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let47 () Bool (= let46 let3))
(define-fun let48 () Int (ite let47 let45 let1))
(define-fun let49 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let50 () Bool (= let49 let3))
(define-fun let51 () Int (ite let50 let2 let1))
(define-fun let52 () Int (+ let51 let48 let44 let40 let36))
(define-fun let53 () Int (- let52))
(define-fun let54 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let55 () Bool (= let54 let3))
(define-fun let56 () Int (ite let55 let33 let1))
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let37 let1))
(define-fun let60 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let41 let1))
(define-fun let63 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let45 let1))
(define-fun let66 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let67 () Bool (= let66 let3))
(define-fun let68 () Int (ite let67 let2 let1))
(define-fun let69 () Int (+ let68 let65 let62 let59 let56))
(define-fun let70 () Int (+ let69 let53 let32))
(define-fun let71 () Int fresh_pf5_sub_bit5)
(define-fun let72 () Int (* let71 let32))
(define-fun let73 () Int (* let0 let33))
(define-fun let74 () Int (* let11 let37))
(define-fun let75 () Int (* let16 let41))
(define-fun let76 () Int (* let21 let45))
(define-fun let77 () Int (+ let26 let76 let75 let74 let73 let72))
(define-fun let78 () Bool (= (mod (- let77 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int (* let71 let71))
(define-fun let80 () Bool (= (mod (- let79 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let0 let0))
(define-fun let82 () Bool (= (mod (- let81 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Int (* let11 let11))
(define-fun let84 () Bool (= (mod (- let83 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let85 () Int (* let16 let16))
(define-fun let86 () Bool (= (mod (- let85 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Int (* let21 let21))
(define-fun let88 () Bool (= (mod (- let87 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let26 let26))
(define-fun let90 () Bool (= (mod (- let89 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (and let90 let88 let86 let84 let82 let80 let78))
(define-fun let92 () Bool (=> let91 let31))
(define-fun let93 () Bool (not let92))
(define-fun let26!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let89!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let87!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let85!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let83!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let81!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let79!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let45!p () (Poly Int) (PConst 2))
(define-fun let76!p () (Poly Int) (PMul let21!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 4))
(define-fun let75!p () (Poly Int) (PMul let16!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 8))
(define-fun let74!p () (Poly Int) (PMul let11!p let37!p))
(define-fun let33!p () (Poly Int) (PConst 16))
(define-fun let73!p () (Poly Int) (PMul let0!p let33!p))
(define-fun let32!p () (Poly Int) (PConst 32))
(define-fun let72!p () (Poly Int) (PMul let71!p let32!p))
(define-fun let77!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let26!p let76!p) let75!p) let74!p) let73!p) let72!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_2) let45!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_3) let41!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_4) let37!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_5) let33!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let69!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let68!p let65!p) let62!p) let59!p) let56!p))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_7) let45!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_8) let41!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_9) let37!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_10) let33!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let52!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let51!p let48!p) let44!p) let40!p) let36!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let70!p () (Poly Int) (PAdd (PAdd let69!p let53!p) let32!p))
; native part
(assert (>= fresh_pf4_sub_bit4 0)) ; native 0
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_sub_bit3 0)) ; native 2
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_sub_bit2 0)) ; native 4
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf1_sub_bit1 0)) ; native 6
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf0_sub_bit0 0)) ; native 8
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf5_sub_bit5 0)) ; native 10
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert let90) ; native 12
(assert let88) ; native 13
(assert let86) ; native 14
(assert let84) ; native 15
(assert let82) ; native 16
(assert let80) ; native 17
(assert let78) ; native 18
(assert (not let31)) ; native 19
; selector definitions
(assert (= sel_1 (ite let67 1 0))) ; def sel_1
(assert (= sel_2 (ite let64 1 0))) ; def sel_2
(assert (= sel_3 (ite let61 1 0))) ; def sel_3
(assert (= sel_4 (ite let58 1 0))) ; def sel_4
(assert (= sel_5 (ite let55 1 0))) ; def sel_5
(assert (= sel_6 (ite let50 1 0))) ; def sel_6
(assert (= sel_7 (ite let47 1 0))) ; def sel_7
(assert (= sel_8 (ite let43 1 0))) ; def sel_8
(assert (= sel_9 (ite let39 1 0))) ; def sel_9
(assert (= sel_10 (ite let35 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let89!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 12
(assert (eqmodP1 let87!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 13
(assert (eqmodP1 let85!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let83!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let81!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let79!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let77!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(assert (eqP (PMul (PConst sel_9) (PSub (PConst sel_9) (PConst 1))) (PConst 0))) ; selfact sel_9
(assert (eqP (PMul (PConst sel_10) (PSub (PConst sel_10) (PConst 1))) (PConst 0))) ; selfact sel_10
(check-sat)
(exit)
