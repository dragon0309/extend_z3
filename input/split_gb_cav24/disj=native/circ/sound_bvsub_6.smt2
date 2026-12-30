; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_6.smt2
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
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun b () (_ BitVec 6))
(declare-fun a () (_ BitVec 6))
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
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
(define-fun let0 () Int fresh_pf5_sub_bit5)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 6) b)
(define-fun let5 () (_ BitVec 6) a)
(define-fun let6 () (_ BitVec 6) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf4_sub_bit4)
(define-fun let12 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf3_sub_bit3)
(define-fun let17 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf2_sub_bit2)
(define-fun let22 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf1_sub_bit1)
(define-fun let27 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf0_sub_bit0)
(define-fun let32 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Bool (and let35 let30 let25 let20 let15 let10))
(define-fun let37 () Int 64)
(define-fun let38 () Int 32)
(define-fun let39 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let38 let1))
(define-fun let42 () Int 16)
(define-fun let43 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let44 () Bool (= let43 let3))
(define-fun let45 () Int (ite let44 let42 let1))
(define-fun let46 () Int 8)
(define-fun let47 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let46 let1))
(define-fun let50 () Int 4)
(define-fun let51 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let52 () Bool (= let51 let3))
(define-fun let53 () Int (ite let52 let50 let1))
(define-fun let54 () Int 2)
(define-fun let55 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let56 () Bool (= let55 let3))
(define-fun let57 () Int (ite let56 let54 let1))
(define-fun let58 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let2 let1))
(define-fun let61 () Int (+ let60 let57 let53 let49 let45 let41))
(define-fun let62 () Int (- let61))
(define-fun let63 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let38 let1))
(define-fun let66 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let67 () Bool (= let66 let3))
(define-fun let68 () Int (ite let67 let42 let1))
(define-fun let69 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let70 () Bool (= let69 let3))
(define-fun let71 () Int (ite let70 let46 let1))
(define-fun let72 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let50 let1))
(define-fun let75 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let54 let1))
(define-fun let78 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let2 let1))
(define-fun let81 () Int (+ let80 let77 let74 let71 let68 let65))
(define-fun let82 () Int (+ let81 let62 let37))
(define-fun let83 () Int fresh_pf6_sub_bit6)
(define-fun let84 () Int (* let83 let37))
(define-fun let85 () Int (* let0 let38))
(define-fun let86 () Int (* let11 let42))
(define-fun let87 () Int (* let16 let46))
(define-fun let88 () Int (* let21 let50))
(define-fun let89 () Int (* let26 let54))
(define-fun let90 () Int (+ let31 let89 let88 let87 let86 let85 let84))
(define-fun let91 () Bool (= (mod (- let90 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let92 () Int (* let83 let83))
(define-fun let93 () Bool (= (mod (- let92 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int (* let0 let0))
(define-fun let95 () Bool (= (mod (- let94 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let11 let11))
(define-fun let97 () Bool (= (mod (- let96 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let16 let16))
(define-fun let99 () Bool (= (mod (- let98 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (* let21 let21))
(define-fun let101 () Bool (= (mod (- let100 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let26 let26))
(define-fun let103 () Bool (= (mod (- let102 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let31 let31))
(define-fun let105 () Bool (= (mod (- let104 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (and let105 let103 let101 let99 let97 let95 let93 let91))
(define-fun let107 () Bool (=> let106 let36))
(define-fun let108 () Bool (not let107))
(define-fun let31!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let104!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let102!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let100!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let98!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let96!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let94!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let83!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let92!p () (Poly Int) (PMul let83!p let83!p))
(define-fun let54!p () (Poly Int) (PConst 2))
(define-fun let89!p () (Poly Int) (PMul let26!p let54!p))
(define-fun let50!p () (Poly Int) (PConst 4))
(define-fun let88!p () (Poly Int) (PMul let21!p let50!p))
(define-fun let46!p () (Poly Int) (PConst 8))
(define-fun let87!p () (Poly Int) (PMul let16!p let46!p))
(define-fun let42!p () (Poly Int) (PConst 16))
(define-fun let86!p () (Poly Int) (PMul let11!p let42!p))
(define-fun let38!p () (Poly Int) (PConst 32))
(define-fun let85!p () (Poly Int) (PMul let0!p let38!p))
(define-fun let37!p () (Poly Int) (PConst 64))
(define-fun let84!p () (Poly Int) (PMul let83!p let37!p))
(define-fun let90!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let31!p let89!p) let88!p) let87!p) let86!p) let85!p) let84!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_2) let54!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_3) let50!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_4) let46!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_5) let42!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_6) let38!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let80!p let77!p) let74!p) let71!p) let68!p) let65!p))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_8) let54!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let53!p () (Poly Int) (PAdd (PMul (PConst sel_9) let50!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let49!p () (Poly Int) (PAdd (PMul (PConst sel_10) let46!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_11) let42!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_12) let38!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let60!p let57!p) let53!p) let49!p) let45!p) let41!p))
(define-fun let62!p () (Poly Int) (PNeg let61!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd let81!p let62!p) let37!p))
; native part
(assert (>= fresh_pf5_sub_bit5 0)) ; native 0
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf4_sub_bit4 0)) ; native 2
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf3_sub_bit3 0)) ; native 4
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf2_sub_bit2 0)) ; native 6
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf1_sub_bit1 0)) ; native 8
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf0_sub_bit0 0)) ; native 10
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf6_sub_bit6 0)) ; native 12
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert let105) ; native 14
(assert let103) ; native 15
(assert let101) ; native 16
(assert let99) ; native 17
(assert let97) ; native 18
(assert let95) ; native 19
(assert let93) ; native 20
(assert let91) ; native 21
(assert (not let36)) ; native 22
; selector definitions
(assert (= sel_1 (ite let79 1 0))) ; def sel_1
(assert (= sel_2 (ite let76 1 0))) ; def sel_2
(assert (= sel_3 (ite let73 1 0))) ; def sel_3
(assert (= sel_4 (ite let70 1 0))) ; def sel_4
(assert (= sel_5 (ite let67 1 0))) ; def sel_5
(assert (= sel_6 (ite let64 1 0))) ; def sel_6
(assert (= sel_7 (ite let59 1 0))) ; def sel_7
(assert (= sel_8 (ite let56 1 0))) ; def sel_8
(assert (= sel_9 (ite let52 1 0))) ; def sel_9
(assert (= sel_10 (ite let48 1 0))) ; def sel_10
(assert (= sel_11 (ite let44 1 0))) ; def sel_11
(assert (= sel_12 (ite let40 1 0))) ; def sel_12
; algebraic part
(assert (eqmodP1 let104!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 14
(assert (eqmodP1 let102!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 15
(assert (eqmodP1 let100!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 16
(assert (eqmodP1 let98!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 17
(assert (eqmodP1 let96!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let94!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let92!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let90!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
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
