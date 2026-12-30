; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvudiv_3.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 28/0/28/0; selectors 6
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
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun b () (_ BitVec 3))
(declare-fun a () (_ BitVec 3))
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun fresh_pf13_cmp_bit3 () Int)
(declare-fun fresh_pf9_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf12_cmp_bit2 () Int)
(declare-fun fresh_pf11_cmp_bit1 () Int)
(declare-fun fresh_pf10_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf8_is_zero_inv () Int)
(declare-fun fresh_pf7_div_r_bit2 () Int)
(declare-fun fresh_pf6_div_r_bit1 () Int)
(declare-fun fresh_pf5_div_r_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(define-fun let0 () Int fresh_pf4_div_q_bit2)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 3) b)
(define-fun let5 () (_ BitVec 3) a)
(define-fun let6 () (_ BitVec 3) (bvudiv let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_div_q_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf2_div_q_bit0)
(define-fun let17 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (and let20 let15 let10))
(define-fun let22 () Int fresh_pf13_cmp_bit3)
(define-fun let23 () Int fresh_pf9_is_zero)
(define-fun let24 () Int (- let23))
(define-fun let25 () Int (+ let24 let2))
(define-fun let26 () Int (* let25 let22))
(define-fun let27 () Bool (= (mod (- let26 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int 8)
(define-fun let29 () Int 4)
(define-fun let30 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let31 () Bool (= let30 let3))
(define-fun let32 () Int (ite let31 let29 let1))
(define-fun let33 () Int 2)
(define-fun let34 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let35 () Bool (= let34 let3))
(define-fun let36 () Int (ite let35 let33 let1))
(define-fun let37 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Int (+ let39 let36 let32))
(define-fun let41 () Int (- let40))
(define-fun let42 () Int fresh_pf1_div_r)
(define-fun let43 () Int (+ let42 let41 let28))
(define-fun let44 () Int (* let22 let28))
(define-fun let45 () Int fresh_pf12_cmp_bit2)
(define-fun let46 () Int (* let45 let29))
(define-fun let47 () Int fresh_pf11_cmp_bit1)
(define-fun let48 () Int (* let47 let33))
(define-fun let49 () Int fresh_pf10_cmp_bit0)
(define-fun let50 () Int (+ let49 let48 let46 let44))
(define-fun let51 () Bool (= (mod (- let50 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let52 () Int (* let22 let22))
(define-fun let53 () Bool (= (mod (- let52 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int (* let45 let45))
(define-fun let55 () Bool (= (mod (- let54 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let47 let47))
(define-fun let57 () Bool (= (mod (- let56 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let58 () Int (* let49 let49))
(define-fun let59 () Bool (= (mod (- let58 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184506)
(define-fun let61 () Int fresh_pf0_div_q)
(define-fun let62 () Int (+ let61 let60))
(define-fun let63 () Int (* let23 let62))
(define-fun let64 () Bool (= (mod (- let63 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int fresh_pf8_is_zero_inv)
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Bool (= (mod (- let66 let25) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (- let42))
(define-fun let69 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let70 () Bool (= let69 let3))
(define-fun let71 () Int (ite let70 let29 let1))
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let33 let1))
(define-fun let75 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let2 let1))
(define-fun let78 () Int (+ let77 let74 let71))
(define-fun let79 () Int (+ let78 let68))
(define-fun let80 () Int (* let61 let40))
(define-fun let81 () Bool (= (mod (- let80 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int fresh_pf7_div_r_bit2)
(define-fun let83 () Int (* let82 let29))
(define-fun let84 () Int fresh_pf6_div_r_bit1)
(define-fun let85 () Int (* let84 let33))
(define-fun let86 () Int fresh_pf5_div_r_bit0)
(define-fun let87 () Int (+ let86 let85 let83))
(define-fun let88 () Bool (= (mod (- let87 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let82 let82))
(define-fun let90 () Bool (= (mod (- let89 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let84 let84))
(define-fun let92 () Bool (= (mod (- let91 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let93 () Int (* let86 let86))
(define-fun let94 () Bool (= (mod (- let93 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let0 let29))
(define-fun let96 () Int (* let11 let33))
(define-fun let97 () Int (+ let16 let96 let95))
(define-fun let98 () Bool (= (mod (- let97 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let99 () Int (* let0 let0))
(define-fun let100 () Bool (= (mod (- let99 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int (* let11 let11))
(define-fun let102 () Bool (= (mod (- let101 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let16 let16))
(define-fun let104 () Bool (= (mod (- let103 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let102 let100 let98 let94 let92 let90 let88 let81 let67 let64 let59 let57 let55 let53 let51 let27))
(define-fun let106 () Bool (=> let105 let21))
(define-fun let107 () Bool (not let106))
(define-fun let16!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let103!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let101!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let99!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let33!p () (Poly Int) (PConst 2))
(define-fun let96!p () (Poly Int) (PMul let11!p let33!p))
(define-fun let29!p () (Poly Int) (PConst 4))
(define-fun let95!p () (Poly Int) (PMul let0!p let29!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd let16!p let96!p) let95!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let86!p () (Poly Int) (PConst fresh_pf5_div_r_bit0))
(define-fun let93!p () (Poly Int) (PMul let86!p let86!p))
(define-fun let84!p () (Poly Int) (PConst fresh_pf6_div_r_bit1))
(define-fun let91!p () (Poly Int) (PMul let84!p let84!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf7_div_r_bit2))
(define-fun let89!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let33!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let29!p))
(define-fun let87!p () (Poly Int) (PAdd (PAdd let86!p let85!p) let83!p))
(define-fun let42!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let36!p () (Poly Int) (PAdd (PMul (PConst sel_2) let33!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let32!p () (Poly Int) (PAdd (PMul (PConst sel_3) let29!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let40!p () (Poly Int) (PAdd (PAdd let39!p let36!p) let32!p))
(define-fun let80!p () (Poly Int) (PMul let61!p let40!p))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_5) let33!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_6) let29!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let78!p () (Poly Int) (PAdd (PAdd let77!p let74!p) let71!p))
(define-fun let68!p () (Poly Int) (PNeg let42!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let68!p))
(define-fun let65!p () (Poly Int) (PConst fresh_pf8_is_zero_inv))
(define-fun let60!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184506))
(define-fun let62!p () (Poly Int) (PAdd let61!p let60!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
(define-fun let23!p () (Poly Int) (PConst fresh_pf9_is_zero))
(define-fun let24!p () (Poly Int) (PNeg let23!p))
(define-fun let25!p () (Poly Int) (PAdd let24!p let2!p))
(define-fun let63!p () (Poly Int) (PMul let23!p let62!p))
(define-fun let49!p () (Poly Int) (PConst fresh_pf10_cmp_bit0))
(define-fun let58!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let47!p () (Poly Int) (PConst fresh_pf11_cmp_bit1))
(define-fun let56!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let45!p () (Poly Int) (PConst fresh_pf12_cmp_bit2))
(define-fun let54!p () (Poly Int) (PMul let45!p let45!p))
(define-fun let22!p () (Poly Int) (PConst fresh_pf13_cmp_bit3))
(define-fun let52!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let33!p))
(define-fun let46!p () (Poly Int) (PMul let45!p let29!p))
(define-fun let28!p () (Poly Int) (PConst 8))
(define-fun let44!p () (Poly Int) (PMul let22!p let28!p))
(define-fun let50!p () (Poly Int) (PAdd (PAdd (PAdd let49!p let48!p) let46!p) let44!p))
(define-fun let41!p () (Poly Int) (PNeg let40!p))
(define-fun let43!p () (Poly Int) (PAdd (PAdd let42!p let41!p) let28!p))
(define-fun let26!p () (Poly Int) (PMul let25!p let22!p))
; native part
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 0
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 2
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 4
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf13_cmp_bit3 0)) ; native 6
(assert (< fresh_pf13_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf9_is_zero 0)) ; native 8
(assert (< fresh_pf9_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf1_div_r 0)) ; native 10
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf12_cmp_bit2 0)) ; native 12
(assert (< fresh_pf12_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf11_cmp_bit1 0)) ; native 14
(assert (< fresh_pf11_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf10_cmp_bit0 0)) ; native 16
(assert (< fresh_pf10_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_div_q 0)) ; native 18
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf8_is_zero_inv 0)) ; native 20
(assert (< fresh_pf8_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf7_div_r_bit2 0)) ; native 22
(assert (< fresh_pf7_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf6_div_r_bit1 0)) ; native 24
(assert (< fresh_pf6_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf5_div_r_bit0 0)) ; native 26
(assert (< fresh_pf5_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let104) ; native 28
(assert let102) ; native 29
(assert let100) ; native 30
(assert let98) ; native 31
(assert let94) ; native 32
(assert let92) ; native 33
(assert let90) ; native 34
(assert let88) ; native 35
(assert let81) ; native 36
(assert let67) ; native 37
(assert let64) ; native 38
(assert let59) ; native 39
(assert let57) ; native 40
(assert let55) ; native 41
(assert let53) ; native 42
(assert let51) ; native 43
(assert let27) ; native 44
(assert (not let21)) ; native 45
; selector definitions
(assert (= sel_1 (ite let38 1 0))) ; def sel_1
(assert (= sel_2 (ite let35 1 0))) ; def sel_2
(assert (= sel_3 (ite let31 1 0))) ; def sel_3
(assert (= sel_4 (ite let76 1 0))) ; def sel_4
(assert (= sel_5 (ite let73 1 0))) ; def sel_5
(assert (= sel_6 (ite let70 1 0))) ; def sel_6
; algebraic part
(assert (eqmodP1 let103!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let101!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let99!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let97!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let93!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let91!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let89!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let87!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let80!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let66!p let25!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let63!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let58!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let56!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let54!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let52!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let50!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let26!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(check-sat)
(exit)
