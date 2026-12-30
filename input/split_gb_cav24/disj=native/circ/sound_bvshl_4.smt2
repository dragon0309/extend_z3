; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvshl_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/0/1/0 other 14/0/14/0; selectors 8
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
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun b () (_ BitVec 4))
(declare-fun a () (_ BitVec 4))
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Int fresh_pf3_shift_bit3)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 4) b)
(define-fun let5 () (_ BitVec 4) a)
(define-fun let6 () (_ BitVec 4) (bvshl let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf2_shift_bit2)
(define-fun let12 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf1_shift_bit1)
(define-fun let17 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf0_shift_bit0)
(define-fun let22 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let20 let15 let10))
(define-fun let27 () Int 8)
(define-fun let28 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let29 () Bool (= let28 let3))
(define-fun let30 () Int (ite let29 let27 let1))
(define-fun let31 () Int 4)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let31 let1))
(define-fun let35 () Int 2)
(define-fun let36 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let37 () Bool (= let36 let3))
(define-fun let38 () Int (ite let37 let35 let1))
(define-fun let39 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let2 let1))
(define-fun let42 () Int (+ let41 let38 let34 let30))
(define-fun let43 () Int (- let42))
(define-fun let44 () Int (* let42 let35))
(define-fun let45 () Int (+ let44 let43))
(define-fun let46 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let47 () Bool (= let46 let3))
(define-fun let48 () Int (ite let47 let2 let1))
(define-fun let49 () Int (* let48 let45))
(define-fun let50 () Int (+ let49 let42))
(define-fun let51 () Int (- let50))
(define-fun let52 () Int (* let50 let31))
(define-fun let53 () Int (+ let52 let51))
(define-fun let54 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let55 () Bool (= let54 let3))
(define-fun let56 () Int (ite let55 let2 let1))
(define-fun let57 () Int (* let56 let53))
(define-fun let58 () Int (+ let57 let50))
(define-fun let59 () Int (- let58))
(define-fun let60 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let2 let1))
(define-fun let63 () Int (- let62))
(define-fun let64 () Int (+ let63 let2))
(define-fun let65 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let66 () Bool (= let65 let3))
(define-fun let67 () Int (ite let66 let2 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let68 let2))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int (- let70))
(define-fun let72 () Int (+ let71 let2))
(define-fun let73 () Int (* let72 let59))
(define-fun let74 () Int (+ let73 let58))
(define-fun let75 () Int 64)
(define-fun let76 () Int fresh_pf6_shift_bit6)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 32)
(define-fun let79 () Int fresh_pf5_shift_bit5)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int 16)
(define-fun let82 () Int fresh_pf4_shift_bit4)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int (* let0 let27))
(define-fun let85 () Int (* let11 let31))
(define-fun let86 () Int (* let16 let35))
(define-fun let87 () Int (+ let21 let86 let85 let84 let83 let80 let77))
(define-fun let88 () Bool (= (mod (- let87 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let76 let76))
(define-fun let90 () Bool (= (mod (- let89 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let79 let79))
(define-fun let92 () Bool (= (mod (- let91 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let82 let82))
(define-fun let94 () Bool (= (mod (- let93 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let0 let0))
(define-fun let96 () Bool (= (mod (- let95 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (* let11 let11))
(define-fun let98 () Bool (= (mod (- let97 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let16 let16))
(define-fun let100 () Bool (= (mod (- let99 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let21 let21))
(define-fun let102 () Bool (= (mod (- let101 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Bool (and let102 let100 let98 let96 let94 let92 let90 let88))
(define-fun let104 () Bool (=> let103 let26))
(define-fun let105 () Bool (not let104))
(define-fun let21!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let101!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let99!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let97!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let95!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let93!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let91!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let89!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let35!p () (Poly Int) (PConst 2))
(define-fun let86!p () (Poly Int) (PMul let16!p let35!p))
(define-fun let31!p () (Poly Int) (PConst 4))
(define-fun let85!p () (Poly Int) (PMul let11!p let31!p))
(define-fun let27!p () (Poly Int) (PConst 8))
(define-fun let84!p () (Poly Int) (PMul let0!p let27!p))
(define-fun let81!p () (Poly Int) (PConst 16))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let78!p () (Poly Int) (PConst 32))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 64))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let21!p let86!p) let85!p) let84!p) let83!p) let80!p) let77!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd let68!p let2!p))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let63!p () (Poly Int) (PNeg let62!p))
(define-fun let64!p () (Poly Int) (PAdd let63!p let2!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let64!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let2!p))
(define-fun let56!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let38!p () (Poly Int) (PAdd (PMul (PConst sel_6) let35!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let34!p () (Poly Int) (PAdd (PMul (PConst sel_7) let31!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let30!p () (Poly Int) (PAdd (PMul (PConst sel_8) let27!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let42!p () (Poly Int) (PAdd (PAdd (PAdd let41!p let38!p) let34!p) let30!p))
(define-fun let44!p () (Poly Int) (PMul let42!p let35!p))
(define-fun let43!p () (Poly Int) (PNeg let42!p))
(define-fun let45!p () (Poly Int) (PAdd let44!p let43!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let45!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let42!p))
(define-fun let52!p () (Poly Int) (PMul let50!p let31!p))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let51!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let53!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let50!p))
(define-fun let59!p () (Poly Int) (PNeg let58!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let59!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let58!p))
; native part
(assert (>= fresh_pf3_shift_bit3 0)) ; native 0
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf2_shift_bit2 0)) ; native 2
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf1_shift_bit1 0)) ; native 4
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf0_shift_bit0 0)) ; native 6
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_shift_bit6 0)) ; native 8
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf5_shift_bit5 0)) ; native 10
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf4_shift_bit4 0)) ; native 12
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let102) ; native 14
(assert let100) ; native 15
(assert let98) ; native 16
(assert let96) ; native 17
(assert let94) ; native 18
(assert let92) ; native 19
(assert let90) ; native 20
(assert let88) ; native 21
(assert (not let26)) ; native 22
; selector definitions
(assert (= sel_1 (ite let66 1 0))) ; def sel_1
(assert (= sel_2 (ite let61 1 0))) ; def sel_2
(assert (= sel_3 (ite let55 1 0))) ; def sel_3
(assert (= sel_4 (ite let47 1 0))) ; def sel_4
(assert (= sel_5 (ite let40 1 0))) ; def sel_5
(assert (= sel_6 (ite let37 1 0))) ; def sel_6
(assert (= sel_7 (ite let33 1 0))) ; def sel_7
(assert (= sel_8 (ite let29 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let101!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let99!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let97!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let95!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let93!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let91!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let89!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let87!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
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
