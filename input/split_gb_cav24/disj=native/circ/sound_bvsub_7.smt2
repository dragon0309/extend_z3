; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 9/9/9/9 disj 0/0/0/0 neg 1/0/1/0 other 16/0/16/0; selectors 14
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
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun b () (_ BitVec 7))
(declare-fun a () (_ BitVec 7))
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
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
(declare-fun sel_13 () Int)
(declare-fun sel_14 () Int)
(define-fun let0 () Int fresh_pf6_sub_bit6)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 7) b)
(define-fun let5 () (_ BitVec 7) a)
(define-fun let6 () (_ BitVec 7) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf5_sub_bit5)
(define-fun let12 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_sub_bit4)
(define-fun let17 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf3_sub_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf2_sub_bit2)
(define-fun let27 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf1_sub_bit1)
(define-fun let32 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf0_sub_bit0)
(define-fun let37 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let35 let30 let25 let20 let15 let10))
(define-fun let42 () Int 128)
(define-fun let43 () Int 64)
(define-fun let44 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let45 () Bool (= let44 let3))
(define-fun let46 () Int (ite let45 let43 let1))
(define-fun let47 () Int 32)
(define-fun let48 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let47 let1))
(define-fun let51 () Int 16)
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let51 let1))
(define-fun let55 () Int 8)
(define-fun let56 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let57 () Bool (= let56 let3))
(define-fun let58 () Int (ite let57 let55 let1))
(define-fun let59 () Int 4)
(define-fun let60 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let59 let1))
(define-fun let63 () Int 2)
(define-fun let64 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let63 let1))
(define-fun let67 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Int (+ let69 let66 let62 let58 let54 let50 let46))
(define-fun let71 () Int (- let70))
(define-fun let72 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let43 let1))
(define-fun let75 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let47 let1))
(define-fun let78 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let51 let1))
(define-fun let81 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let55 let1))
(define-fun let84 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let59 let1))
(define-fun let87 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let63 let1))
(define-fun let90 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let2 let1))
(define-fun let93 () Int (+ let92 let89 let86 let83 let80 let77 let74))
(define-fun let94 () Int (+ let93 let71 let42))
(define-fun let95 () Int fresh_pf7_sub_bit7)
(define-fun let96 () Int (* let95 let42))
(define-fun let97 () Int (* let0 let43))
(define-fun let98 () Int (* let11 let47))
(define-fun let99 () Int (* let16 let51))
(define-fun let100 () Int (* let21 let55))
(define-fun let101 () Int (* let26 let59))
(define-fun let102 () Int (* let31 let63))
(define-fun let103 () Int (+ let36 let102 let101 let100 let99 let98 let97 let96))
(define-fun let104 () Bool (= (mod (- let103 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let95 let95))
(define-fun let106 () Bool (= (mod (- let105 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let0 let0))
(define-fun let108 () Bool (= (mod (- let107 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let11 let11))
(define-fun let110 () Bool (= (mod (- let109 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (* let16 let16))
(define-fun let112 () Bool (= (mod (- let111 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (* let21 let21))
(define-fun let114 () Bool (= (mod (- let113 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let26 let26))
(define-fun let116 () Bool (= (mod (- let115 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let31 let31))
(define-fun let118 () Bool (= (mod (- let117 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let36 let36))
(define-fun let120 () Bool (= (mod (- let119 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Bool (and let120 let118 let116 let114 let112 let110 let108 let106 let104))
(define-fun let122 () Bool (=> let121 let41))
(define-fun let123 () Bool (not let122))
(define-fun let36!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let119!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let117!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let115!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let113!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let111!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let109!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let107!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let95!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let105!p () (Poly Int) (PMul let95!p let95!p))
(define-fun let63!p () (Poly Int) (PConst 2))
(define-fun let102!p () (Poly Int) (PMul let31!p let63!p))
(define-fun let59!p () (Poly Int) (PConst 4))
(define-fun let101!p () (Poly Int) (PMul let26!p let59!p))
(define-fun let55!p () (Poly Int) (PConst 8))
(define-fun let100!p () (Poly Int) (PMul let21!p let55!p))
(define-fun let51!p () (Poly Int) (PConst 16))
(define-fun let99!p () (Poly Int) (PMul let16!p let51!p))
(define-fun let47!p () (Poly Int) (PConst 32))
(define-fun let98!p () (Poly Int) (PMul let11!p let47!p))
(define-fun let43!p () (Poly Int) (PConst 64))
(define-fun let97!p () (Poly Int) (PMul let0!p let43!p))
(define-fun let42!p () (Poly Int) (PConst 128))
(define-fun let96!p () (Poly Int) (PMul let95!p let42!p))
(define-fun let103!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let36!p let102!p) let101!p) let100!p) let99!p) let98!p) let97!p) let96!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_2) let63!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_3) let59!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_4) let55!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_5) let51!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_6) let47!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_7) let43!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let93!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let92!p let89!p) let86!p) let83!p) let80!p) let77!p) let74!p))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_9) let63!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_10) let59!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_11) let55!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_12) let51!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_13) let47!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let46!p () (Poly Int) (PAdd (PMul (PConst sel_14) let43!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let70!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let69!p let66!p) let62!p) let58!p) let54!p) let50!p) let46!p))
(define-fun let71!p () (Poly Int) (PNeg let70!p))
(define-fun let94!p () (Poly Int) (PAdd (PAdd let93!p let71!p) let42!p))
; native part
(assert (>= fresh_pf6_sub_bit6 0)) ; native 0
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf5_sub_bit5 0)) ; native 2
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf4_sub_bit4 0)) ; native 4
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf3_sub_bit3 0)) ; native 6
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf2_sub_bit2 0)) ; native 8
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf1_sub_bit1 0)) ; native 10
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf0_sub_bit0 0)) ; native 12
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf7_sub_bit7 0)) ; native 14
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert let120) ; native 16
(assert let118) ; native 17
(assert let116) ; native 18
(assert let114) ; native 19
(assert let112) ; native 20
(assert let110) ; native 21
(assert let108) ; native 22
(assert let106) ; native 23
(assert let104) ; native 24
(assert (not let41)) ; native 25
; selector definitions
(assert (= sel_1 (ite let91 1 0))) ; def sel_1
(assert (= sel_2 (ite let88 1 0))) ; def sel_2
(assert (= sel_3 (ite let85 1 0))) ; def sel_3
(assert (= sel_4 (ite let82 1 0))) ; def sel_4
(assert (= sel_5 (ite let79 1 0))) ; def sel_5
(assert (= sel_6 (ite let76 1 0))) ; def sel_6
(assert (= sel_7 (ite let73 1 0))) ; def sel_7
(assert (= sel_8 (ite let68 1 0))) ; def sel_8
(assert (= sel_9 (ite let65 1 0))) ; def sel_9
(assert (= sel_10 (ite let61 1 0))) ; def sel_10
(assert (= sel_11 (ite let57 1 0))) ; def sel_11
(assert (= sel_12 (ite let53 1 0))) ; def sel_12
(assert (= sel_13 (ite let49 1 0))) ; def sel_13
(assert (= sel_14 (ite let45 1 0))) ; def sel_14
; algebraic part
(assert (eqmodP1 let119!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let117!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let115!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let113!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let111!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let109!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let107!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let105!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let103!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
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
(assert (eqP (PMul (PConst sel_13) (PSub (PConst sel_13) (PConst 1))) (PConst 0))) ; selfact sel_13
(assert (eqP (PMul (PConst sel_14) (PSub (PConst sel_14) (PConst 1))) (PConst 0))) ; selfact sel_14
(check-sat)
(exit)
