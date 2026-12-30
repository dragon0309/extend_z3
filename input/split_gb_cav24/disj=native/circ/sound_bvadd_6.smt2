; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvadd_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 12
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
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun b () (_ BitVec 6))
(declare-fun a () (_ BitVec 6))
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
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
(declare-fun sel_11 () Int)
(declare-fun sel_12 () Int)
(define-fun let0 () Int fresh_pf5_sum_bit5)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 6) b)
(define-fun let5 () (_ BitVec 6) a)
(define-fun let6 () (_ BitVec 6) (bvadd let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf4_sum_bit4)
(define-fun let12 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf3_sum_bit3)
(define-fun let17 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf2_sum_bit2)
(define-fun let22 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf1_sum_bit1)
(define-fun let27 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf0_sum_bit0)
(define-fun let32 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let30 let25 let20 let15 let10))
(define-fun let37 () Int 32)
(define-fun let38 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let39 () Bool (= let38 let3))
(define-fun let40 () Int (ite let39 let37 let1))
(define-fun let41 () Int 16)
(define-fun let42 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let41 let1))
(define-fun let45 () Int 8)
(define-fun let46 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let47 () Bool (= let46 let3))
(define-fun let48 () Int (ite let47 let45 let1))
(define-fun let49 () Int 4)
(define-fun let50 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let51 () Bool (= let50 let3))
(define-fun let52 () Int (ite let51 let49 let1))
(define-fun let53 () Int 2)
(define-fun let54 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let55 () Bool (= let54 let3))
(define-fun let56 () Int (ite let55 let53 let1))
(define-fun let57 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Int (+ let59 let56 let52 let48 let44 let40))
(define-fun let61 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let62 () Bool (= let61 let3))
(define-fun let63 () Int (ite let62 let37 let1))
(define-fun let64 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let41 let1))
(define-fun let67 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let45 let1))
(define-fun let70 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let49 let1))
(define-fun let73 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let53 let1))
(define-fun let76 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let77 () Bool (= let76 let3))
(define-fun let78 () Int (ite let77 let2 let1))
(define-fun let79 () Int (+ let78 let75 let72 let69 let66 let63))
(define-fun let80 () Int (+ let79 let60))
(define-fun let81 () Int 64)
(define-fun let82 () Int fresh_pf6_sum_bit6)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int (* let0 let37))
(define-fun let85 () Int (* let11 let41))
(define-fun let86 () Int (* let16 let45))
(define-fun let87 () Int (* let21 let49))
(define-fun let88 () Int (* let26 let53))
(define-fun let89 () Int (+ let31 let88 let87 let86 let85 let84 let83))
(define-fun let90 () Bool (= (mod (- let89 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let82 let82))
(define-fun let92 () Bool (= (mod (- let91 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let0 let0))
(define-fun let94 () Bool (= (mod (- let93 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let11 let11))
(define-fun let96 () Bool (= (mod (- let95 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let16 let16))
(define-fun let98 () Bool (= (mod (- let97 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let21 let21))
(define-fun let100 () Bool (= (mod (- let99 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let26 let26))
(define-fun let102 () Bool (= (mod (- let101 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let31 let31))
(define-fun let104 () Bool (= (mod (- let103 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let102 let100 let98 let96 let94 let92 let90))
(define-fun let106 () Bool (=> let105 let36))
(define-fun let107 () Bool (not let106))
(define-fun let31!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let103!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let101!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let99!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let97!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let95!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let93!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let91!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let53!p () (Poly Int) (PConst 2))
(define-fun let88!p () (Poly Int) (PMul let26!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 4))
(define-fun let87!p () (Poly Int) (PMul let21!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 8))
(define-fun let86!p () (Poly Int) (PMul let16!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 16))
(define-fun let85!p () (Poly Int) (PMul let11!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 32))
(define-fun let84!p () (Poly Int) (PMul let0!p let37!p))
(define-fun let81!p () (Poly Int) (PConst 64))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let31!p let88!p) let87!p) let86!p) let85!p) let84!p) let83!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_2) let53!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_3) let49!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_4) let45!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_5) let41!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_6) let37!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let79!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let78!p let75!p) let72!p) let69!p) let66!p) let63!p))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_8) let53!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_9) let49!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_10) let45!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let44!p () (Poly Int) (PAdd (PMul (PConst sel_11) let41!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_12) let37!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let60!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let59!p let56!p) let52!p) let48!p) let44!p) let40!p))
(define-fun let80!p () (Poly Int) (PAdd let79!p let60!p))
; native part
(assert (>= fresh_pf5_sum_bit5 0)) ; native 0
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_sum_bit4 0)) ; native 2
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf3_sum_bit3 0)) ; native 4
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_sum_bit2 0)) ; native 6
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_sum_bit1 0)) ; native 8
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_sum_bit0 0)) ; native 10
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf6_sum_bit6 0)) ; native 12
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let104) ; native 14
(assert let102) ; native 15
(assert let100) ; native 16
(assert let98) ; native 17
(assert let96) ; native 18
(assert let94) ; native 19
(assert let92) ; native 20
(assert let90) ; native 21
(assert (not let36)) ; native 22
; selector definitions
(assert (= sel_1 (ite let77 1 0))) ; def sel_1
(assert (= sel_2 (ite let74 1 0))) ; def sel_2
(assert (= sel_3 (ite let71 1 0))) ; def sel_3
(assert (= sel_4 (ite let68 1 0))) ; def sel_4
(assert (= sel_5 (ite let65 1 0))) ; def sel_5
(assert (= sel_6 (ite let62 1 0))) ; def sel_6
(assert (= sel_7 (ite let58 1 0))) ; def sel_7
(assert (= sel_8 (ite let55 1 0))) ; def sel_8
(assert (= sel_9 (ite let51 1 0))) ; def sel_9
(assert (= sel_10 (ite let47 1 0))) ; def sel_10
(assert (= sel_11 (ite let43 1 0))) ; def sel_11
(assert (= sel_12 (ite let39 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let103!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let101!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let99!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let97!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let95!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let93!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let91!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let89!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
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
(assert (eqP (PMul (PConst sel_11) (PSub (PConst sel_11) (PConst 1))) (PConst 0))) ; selfact sel_11
(assert (eqP (PMul (PConst sel_12) (PSub (PConst sel_12) (PConst 1))) (PConst 0))) ; selfact sel_12
(check-sat)
(exit)
