; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvmul_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 11/11/11/11 disj 0/0/0/0 neg 1/0/1/0 other 20/0/20/0; selectors 10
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
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun b () (_ BitVec 5))
(declare-fun a () (_ BitVec 5))
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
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
(define-fun let0 () Int fresh_pf4_sum_bit4)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 5) b)
(define-fun let5 () (_ BitVec 5) a)
(define-fun let6 () (_ BitVec 5) (bvmul let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_sum_bit3)
(define-fun let12 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf2_sum_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf1_sum_bit1)
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf0_sum_bit0)
(define-fun let27 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25 let20 let15 let10))
(define-fun let32 () Int 16)
(define-fun let33 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let34 () Bool (= let33 let3))
(define-fun let35 () Int (ite let34 let32 let1))
(define-fun let36 () Int 8)
(define-fun let37 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let36 let1))
(define-fun let40 () Int 4)
(define-fun let41 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let42 () Bool (= let41 let3))
(define-fun let43 () Int (ite let42 let40 let1))
(define-fun let44 () Int 2)
(define-fun let45 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let46 () Bool (= let45 let3))
(define-fun let47 () Int (ite let46 let44 let1))
(define-fun let48 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let2 let1))
(define-fun let51 () Int (+ let50 let47 let43 let39 let35))
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let32 let1))
(define-fun let55 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let56 () Bool (= let55 let3))
(define-fun let57 () Int (ite let56 let36 let1))
(define-fun let58 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let40 let1))
(define-fun let61 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let62 () Bool (= let61 let3))
(define-fun let63 () Int (ite let62 let44 let1))
(define-fun let64 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let2 let1))
(define-fun let67 () Int (+ let66 let63 let60 let57 let54))
(define-fun let68 () Int (* let67 let51))
(define-fun let69 () Int 512)
(define-fun let70 () Int fresh_pf9_sum_bit9)
(define-fun let71 () Int (* let70 let69))
(define-fun let72 () Int 256)
(define-fun let73 () Int fresh_pf8_sum_bit8)
(define-fun let74 () Int (* let73 let72))
(define-fun let75 () Int 128)
(define-fun let76 () Int fresh_pf7_sum_bit7)
(define-fun let77 () Int (* let76 let75))
(define-fun let78 () Int 64)
(define-fun let79 () Int fresh_pf6_sum_bit6)
(define-fun let80 () Int (* let79 let78))
(define-fun let81 () Int 32)
(define-fun let82 () Int fresh_pf5_sum_bit5)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int (* let0 let32))
(define-fun let85 () Int (* let11 let36))
(define-fun let86 () Int (* let16 let40))
(define-fun let87 () Int (* let21 let44))
(define-fun let88 () Int (+ let26 let87 let86 let85 let84 let83 let80 let77 let74 let71))
(define-fun let89 () Bool (= (mod (- let88 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int (* let70 let70))
(define-fun let91 () Bool (= (mod (- let90 let70) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let73 let73))
(define-fun let93 () Bool (= (mod (- let92 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let76 let76))
(define-fun let95 () Bool (= (mod (- let94 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let79 let79))
(define-fun let97 () Bool (= (mod (- let96 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let82 let82))
(define-fun let99 () Bool (= (mod (- let98 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let0 let0))
(define-fun let101 () Bool (= (mod (- let100 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let11 let11))
(define-fun let103 () Bool (= (mod (- let102 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let16 let16))
(define-fun let105 () Bool (= (mod (- let104 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let21 let21))
(define-fun let107 () Bool (= (mod (- let106 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let26 let26))
(define-fun let109 () Bool (= (mod (- let108 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (and let109 let107 let105 let103 let101 let99 let97 let95 let93 let91 let89))
(define-fun let111 () Bool (=> let110 let31))
(define-fun let112 () Bool (not let111))
(define-fun let26!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let108!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let106!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let104!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let102!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let100!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let98!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let79!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let96!p () (Poly Int) (PMul let79!p let79!p))
(define-fun let76!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let94!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let73!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let92!p () (Poly Int) (PMul let73!p let73!p))
(define-fun let70!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let90!p () (Poly Int) (PMul let70!p let70!p))
(define-fun let44!p () (Poly Int) (PConst 2))
(define-fun let87!p () (Poly Int) (PMul let21!p let44!p))
(define-fun let40!p () (Poly Int) (PConst 4))
(define-fun let86!p () (Poly Int) (PMul let16!p let40!p))
(define-fun let36!p () (Poly Int) (PConst 8))
(define-fun let85!p () (Poly Int) (PMul let11!p let36!p))
(define-fun let32!p () (Poly Int) (PConst 16))
(define-fun let84!p () (Poly Int) (PMul let0!p let32!p))
(define-fun let81!p () (Poly Int) (PConst 32))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let78!p () (Poly Int) (PConst 64))
(define-fun let80!p () (Poly Int) (PMul let79!p let78!p))
(define-fun let75!p () (Poly Int) (PConst 128))
(define-fun let77!p () (Poly Int) (PMul let76!p let75!p))
(define-fun let72!p () (Poly Int) (PConst 256))
(define-fun let74!p () (Poly Int) (PMul let73!p let72!p))
(define-fun let69!p () (Poly Int) (PConst 512))
(define-fun let71!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let26!p let87!p) let86!p) let85!p) let84!p) let83!p) let80!p) let77!p) let74!p) let71!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_2) let44!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_3) let40!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_4) let36!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_5) let32!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let66!p let63!p) let60!p) let57!p) let54!p))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_7) let44!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_8) let40!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_9) let36!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_10) let32!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let51!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let50!p let47!p) let43!p) let39!p) let35!p))
(define-fun let68!p () (Poly Int) (PMul let67!p let51!p))
; native part
(assert (>= fresh_pf4_sum_bit4 0)) ; native 0
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_sum_bit3 0)) ; native 2
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_sum_bit2 0)) ; native 4
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf1_sum_bit1 0)) ; native 6
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf0_sum_bit0 0)) ; native 8
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf9_sum_bit9 0)) ; native 10
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_sum_bit8 0)) ; native 12
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf7_sum_bit7 0)) ; native 14
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf6_sum_bit6 0)) ; native 16
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_sum_bit5 0)) ; native 18
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert let109) ; native 20
(assert let107) ; native 21
(assert let105) ; native 22
(assert let103) ; native 23
(assert let101) ; native 24
(assert let99) ; native 25
(assert let97) ; native 26
(assert let95) ; native 27
(assert let93) ; native 28
(assert let91) ; native 29
(assert let89) ; native 30
(assert (not let31)) ; native 31
; selector definitions
(assert (= sel_1 (ite let65 1 0))) ; def sel_1
(assert (= sel_2 (ite let62 1 0))) ; def sel_2
(assert (= sel_3 (ite let59 1 0))) ; def sel_3
(assert (= sel_4 (ite let56 1 0))) ; def sel_4
(assert (= sel_5 (ite let53 1 0))) ; def sel_5
(assert (= sel_6 (ite let49 1 0))) ; def sel_6
(assert (= sel_7 (ite let46 1 0))) ; def sel_7
(assert (= sel_8 (ite let42 1 0))) ; def sel_8
(assert (= sel_9 (ite let38 1 0))) ; def sel_9
(assert (= sel_10 (ite let34 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let108!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let106!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let104!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let102!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let100!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let98!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let96!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let94!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let92!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let90!p let70!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let88!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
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
