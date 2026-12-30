; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvurem_4.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/0/1/0 other 34/0/34/0; selectors 8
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
(declare-fun fresh_pf9_div_r_bit3 () Int)
(declare-fun b () (_ BitVec 4))
(declare-fun a () (_ BitVec 4))
(declare-fun fresh_pf8_div_r_bit2 () Int)
(declare-fun fresh_pf7_div_r_bit1 () Int)
(declare-fun fresh_pf6_div_r_bit0 () Int)
(declare-fun fresh_pf16_cmp_bit4 () Int)
(declare-fun fresh_pf11_is_zero () Int)
(declare-fun fresh_pf1_div_r () Int)
(declare-fun fresh_pf15_cmp_bit3 () Int)
(declare-fun fresh_pf14_cmp_bit2 () Int)
(declare-fun fresh_pf13_cmp_bit1 () Int)
(declare-fun fresh_pf12_cmp_bit0 () Int)
(declare-fun fresh_pf0_div_q () Int)
(declare-fun fresh_pf10_is_zero_inv () Int)
(declare-fun fresh_pf5_div_q_bit3 () Int)
(declare-fun fresh_pf4_div_q_bit2 () Int)
(declare-fun fresh_pf3_div_q_bit1 () Int)
(declare-fun fresh_pf2_div_q_bit0 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Int fresh_pf9_div_r_bit3)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 4) b)
(define-fun let5 () (_ BitVec 4) a)
(define-fun let6 () (_ BitVec 4) (bvurem let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf8_div_r_bit2)
(define-fun let12 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf7_div_r_bit1)
(define-fun let17 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf6_div_r_bit0)
(define-fun let22 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (and let25 let20 let15 let10))
(define-fun let27 () Int fresh_pf16_cmp_bit4)
(define-fun let28 () Int fresh_pf11_is_zero)
(define-fun let29 () Int (- let28))
(define-fun let30 () Int (+ let29 let2))
(define-fun let31 () Int (* let30 let27))
(define-fun let32 () Bool (= (mod (- let31 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int 16)
(define-fun let34 () Int 8)
(define-fun let35 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let36 () Bool (= let35 let3))
(define-fun let37 () Int (ite let36 let34 let1))
(define-fun let38 () Int 4)
(define-fun let39 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let40 () Bool (= let39 let3))
(define-fun let41 () Int (ite let40 let38 let1))
(define-fun let42 () Int 2)
(define-fun let43 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let44 () Bool (= let43 let3))
(define-fun let45 () Int (ite let44 let42 let1))
(define-fun let46 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let47 () Bool (= let46 let3))
(define-fun let48 () Int (ite let47 let2 let1))
(define-fun let49 () Int (+ let48 let45 let41 let37))
(define-fun let50 () Int (- let49))
(define-fun let51 () Int fresh_pf1_div_r)
(define-fun let52 () Int (+ let51 let50 let33))
(define-fun let53 () Int (* let27 let33))
(define-fun let54 () Int fresh_pf15_cmp_bit3)
(define-fun let55 () Int (* let54 let34))
(define-fun let56 () Int fresh_pf14_cmp_bit2)
(define-fun let57 () Int (* let56 let38))
(define-fun let58 () Int fresh_pf13_cmp_bit1)
(define-fun let59 () Int (* let58 let42))
(define-fun let60 () Int fresh_pf12_cmp_bit0)
(define-fun let61 () Int (+ let60 let59 let57 let55 let53))
(define-fun let62 () Bool (= (mod (- let61 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let27 let27))
(define-fun let64 () Bool (= (mod (- let63 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let54 let54))
(define-fun let66 () Bool (= (mod (- let65 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let56 let56))
(define-fun let68 () Bool (= (mod (- let67 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let58 let58))
(define-fun let70 () Bool (= (mod (- let69 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let60 let60))
(define-fun let72 () Bool (= (mod (- let71 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184498)
(define-fun let74 () Int fresh_pf0_div_q)
(define-fun let75 () Int (+ let74 let73))
(define-fun let76 () Int (* let28 let75))
(define-fun let77 () Bool (= (mod (- let76 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int fresh_pf10_is_zero_inv)
(define-fun let79 () Int (* let78 let75))
(define-fun let80 () Bool (= (mod (- let79 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (- let51))
(define-fun let82 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let34 let1))
(define-fun let85 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let38 let1))
(define-fun let88 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let42 let1))
(define-fun let91 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let2 let1))
(define-fun let94 () Int (+ let93 let90 let87 let84))
(define-fun let95 () Int (+ let94 let81))
(define-fun let96 () Int (* let74 let49))
(define-fun let97 () Bool (= (mod (- let96 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int (* let0 let34))
(define-fun let99 () Int (* let11 let38))
(define-fun let100 () Int (* let16 let42))
(define-fun let101 () Int (+ let21 let100 let99 let98))
(define-fun let102 () Bool (= (mod (- let101 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let0 let0))
(define-fun let104 () Bool (= (mod (- let103 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let11 let11))
(define-fun let106 () Bool (= (mod (- let105 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int (* let16 let16))
(define-fun let108 () Bool (= (mod (- let107 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let21 let21))
(define-fun let110 () Bool (= (mod (- let109 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int fresh_pf5_div_q_bit3)
(define-fun let112 () Int (* let111 let34))
(define-fun let113 () Int fresh_pf4_div_q_bit2)
(define-fun let114 () Int (* let113 let38))
(define-fun let115 () Int fresh_pf3_div_q_bit1)
(define-fun let116 () Int (* let115 let42))
(define-fun let117 () Int fresh_pf2_div_q_bit0)
(define-fun let118 () Int (+ let117 let116 let114 let112))
(define-fun let119 () Bool (= (mod (- let118 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let111 let111))
(define-fun let121 () Bool (= (mod (- let120 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let113 let113))
(define-fun let123 () Bool (= (mod (- let122 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let115 let115))
(define-fun let125 () Bool (= (mod (- let124 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let117 let117))
(define-fun let127 () Bool (= (mod (- let126 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Bool (and let127 let125 let123 let121 let119 let110 let108 let106 let104 let102 let97 let80 let77 let72 let70 let68 let66 let64 let62 let32))
(define-fun let129 () Bool (=> let128 let26))
(define-fun let130 () Bool (not let129))
(define-fun let117!p () (Poly Int) (PConst fresh_pf2_div_q_bit0))
(define-fun let126!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf3_div_q_bit1))
(define-fun let124!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf4_div_q_bit2))
(define-fun let122!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf5_div_q_bit3))
(define-fun let120!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let42!p () (Poly Int) (PConst 2))
(define-fun let116!p () (Poly Int) (PMul let115!p let42!p))
(define-fun let38!p () (Poly Int) (PConst 4))
(define-fun let114!p () (Poly Int) (PMul let113!p let38!p))
(define-fun let34!p () (Poly Int) (PConst 8))
(define-fun let112!p () (Poly Int) (PMul let111!p let34!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd (PAdd let117!p let116!p) let114!p) let112!p))
(define-fun let74!p () (Poly Int) (PConst fresh_pf0_div_q))
(define-fun let21!p () (Poly Int) (PConst fresh_pf6_div_r_bit0))
(define-fun let109!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf7_div_r_bit1))
(define-fun let107!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf8_div_r_bit2))
(define-fun let105!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf9_div_r_bit3))
(define-fun let103!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let100!p () (Poly Int) (PMul let16!p let42!p))
(define-fun let99!p () (Poly Int) (PMul let11!p let38!p))
(define-fun let98!p () (Poly Int) (PMul let0!p let34!p))
(define-fun let101!p () (Poly Int) (PAdd (PAdd (PAdd let21!p let100!p) let99!p) let98!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf1_div_r))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let48!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_2) let42!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let41!p () (Poly Int) (PAdd (PMul (PConst sel_3) let38!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let37!p () (Poly Int) (PAdd (PMul (PConst sel_4) let34!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let49!p () (Poly Int) (PAdd (PAdd (PAdd let48!p let45!p) let41!p) let37!p))
(define-fun let96!p () (Poly Int) (PMul let74!p let49!p))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_6) let42!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_7) let38!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_8) let34!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PAdd (PAdd let93!p let90!p) let87!p) let84!p))
(define-fun let81!p () (Poly Int) (PNeg let51!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let81!p))
(define-fun let78!p () (Poly Int) (PConst fresh_pf10_is_zero_inv))
(define-fun let73!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184498))
(define-fun let75!p () (Poly Int) (PAdd let74!p let73!p))
(define-fun let79!p () (Poly Int) (PMul let78!p let75!p))
(define-fun let28!p () (Poly Int) (PConst fresh_pf11_is_zero))
(define-fun let29!p () (Poly Int) (PNeg let28!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let2!p))
(define-fun let76!p () (Poly Int) (PMul let28!p let75!p))
(define-fun let60!p () (Poly Int) (PConst fresh_pf12_cmp_bit0))
(define-fun let71!p () (Poly Int) (PMul let60!p let60!p))
(define-fun let58!p () (Poly Int) (PConst fresh_pf13_cmp_bit1))
(define-fun let69!p () (Poly Int) (PMul let58!p let58!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf14_cmp_bit2))
(define-fun let67!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let54!p () (Poly Int) (PConst fresh_pf15_cmp_bit3))
(define-fun let65!p () (Poly Int) (PMul let54!p let54!p))
(define-fun let27!p () (Poly Int) (PConst fresh_pf16_cmp_bit4))
(define-fun let63!p () (Poly Int) (PMul let27!p let27!p))
(define-fun let59!p () (Poly Int) (PMul let58!p let42!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let38!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let34!p))
(define-fun let33!p () (Poly Int) (PConst 16))
(define-fun let53!p () (Poly Int) (PMul let27!p let33!p))
(define-fun let61!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let60!p let59!p) let57!p) let55!p) let53!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let52!p () (Poly Int) (PAdd (PAdd let51!p let50!p) let33!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let27!p))
; native part
(assert (>= fresh_pf9_div_r_bit3 0)) ; native 0
(assert (< fresh_pf9_div_r_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_div_r_bit2 0)) ; native 2
(assert (< fresh_pf8_div_r_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf7_div_r_bit1 0)) ; native 4
(assert (< fresh_pf7_div_r_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf6_div_r_bit0 0)) ; native 6
(assert (< fresh_pf6_div_r_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf16_cmp_bit4 0)) ; native 8
(assert (< fresh_pf16_cmp_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf11_is_zero 0)) ; native 10
(assert (< fresh_pf11_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_div_r 0)) ; native 12
(assert (< fresh_pf1_div_r 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf15_cmp_bit3 0)) ; native 14
(assert (< fresh_pf15_cmp_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf14_cmp_bit2 0)) ; native 16
(assert (< fresh_pf14_cmp_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf13_cmp_bit1 0)) ; native 18
(assert (< fresh_pf13_cmp_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf12_cmp_bit0 0)) ; native 20
(assert (< fresh_pf12_cmp_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf0_div_q 0)) ; native 22
(assert (< fresh_pf0_div_q 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf10_is_zero_inv 0)) ; native 24
(assert (< fresh_pf10_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf5_div_q_bit3 0)) ; native 26
(assert (< fresh_pf5_div_q_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf4_div_q_bit2 0)) ; native 28
(assert (< fresh_pf4_div_q_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf3_div_q_bit1 0)) ; native 30
(assert (< fresh_pf3_div_q_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf2_div_q_bit0 0)) ; native 32
(assert (< fresh_pf2_div_q_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert let127) ; native 34
(assert let125) ; native 35
(assert let123) ; native 36
(assert let121) ; native 37
(assert let119) ; native 38
(assert let110) ; native 39
(assert let108) ; native 40
(assert let106) ; native 41
(assert let104) ; native 42
(assert let102) ; native 43
(assert let97) ; native 44
(assert let80) ; native 45
(assert let77) ; native 46
(assert let72) ; native 47
(assert let70) ; native 48
(assert let68) ; native 49
(assert let66) ; native 50
(assert let64) ; native 51
(assert let62) ; native 52
(assert let32) ; native 53
(assert (not let26)) ; native 54
; selector definitions
(assert (= sel_1 (ite let47 1 0))) ; def sel_1
(assert (= sel_2 (ite let44 1 0))) ; def sel_2
(assert (= sel_3 (ite let40 1 0))) ; def sel_3
(assert (= sel_4 (ite let36 1 0))) ; def sel_4
(assert (= sel_5 (ite let92 1 0))) ; def sel_5
(assert (= sel_6 (ite let89 1 0))) ; def sel_6
(assert (= sel_7 (ite let86 1 0))) ; def sel_7
(assert (= sel_8 (ite let83 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let126!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let124!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let122!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let120!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let118!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let109!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let107!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let105!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let103!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let101!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let96!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let79!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let76!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let71!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let69!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let67!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let65!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let63!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let61!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let31!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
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
