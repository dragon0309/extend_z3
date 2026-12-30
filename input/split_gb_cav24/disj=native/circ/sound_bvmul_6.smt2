; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvmul_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 13/13/13/13 disj 0/0/0/0 neg 1/0/1/0 other 24/0/24/0; selectors 12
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
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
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
(define-fun let6 () (_ BitVec 6) (bvmul let5 let4))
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
(define-fun let80 () Int (* let79 let60))
(define-fun let81 () Int 2048)
(define-fun let82 () Int fresh_pf11_sum_bit11)
(define-fun let83 () Int (* let82 let81))
(define-fun let84 () Int 1024)
(define-fun let85 () Int fresh_pf10_sum_bit10)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Int 512)
(define-fun let88 () Int fresh_pf9_sum_bit9)
(define-fun let89 () Int (* let88 let87))
(define-fun let90 () Int 256)
(define-fun let91 () Int fresh_pf8_sum_bit8)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Int 128)
(define-fun let94 () Int fresh_pf7_sum_bit7)
(define-fun let95 () Int (* let94 let93))
(define-fun let96 () Int 64)
(define-fun let97 () Int fresh_pf6_sum_bit6)
(define-fun let98 () Int (* let97 let96))
(define-fun let99 () Int (* let0 let37))
(define-fun let100 () Int (* let11 let41))
(define-fun let101 () Int (* let16 let45))
(define-fun let102 () Int (* let21 let49))
(define-fun let103 () Int (* let26 let53))
(define-fun let104 () Int (+ let31 let103 let102 let101 let100 let99 let98 let95 let92 let89 let86 let83))
(define-fun let105 () Bool (= (mod (- let104 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Int (* let82 let82))
(define-fun let107 () Bool (= (mod (- let106 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (* let85 let85))
(define-fun let109 () Bool (= (mod (- let108 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let88 let88))
(define-fun let111 () Bool (= (mod (- let110 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (* let91 let91))
(define-fun let113 () Bool (= (mod (- let112 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (* let94 let94))
(define-fun let115 () Bool (= (mod (- let114 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Int (* let97 let97))
(define-fun let117 () Bool (= (mod (- let116 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let0 let0))
(define-fun let119 () Bool (= (mod (- let118 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let11 let11))
(define-fun let121 () Bool (= (mod (- let120 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let16 let16))
(define-fun let123 () Bool (= (mod (- let122 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let21 let21))
(define-fun let125 () Bool (= (mod (- let124 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let26 let26))
(define-fun let127 () Bool (= (mod (- let126 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let31 let31))
(define-fun let129 () Bool (= (mod (- let128 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Bool (and let129 let127 let125 let123 let121 let119 let117 let115 let113 let111 let109 let107 let105))
(define-fun let131 () Bool (=> let130 let36))
(define-fun let132 () Bool (not let131))
(define-fun let31!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let128!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let126!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let124!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let122!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let120!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let118!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let116!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let94!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let114!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let91!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let112!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let88!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let110!p () (Poly Int) (PMul let88!p let88!p))
(define-fun let85!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let108!p () (Poly Int) (PMul let85!p let85!p))
(define-fun let82!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let106!p () (Poly Int) (PMul let82!p let82!p))
(define-fun let53!p () (Poly Int) (PConst 2))
(define-fun let103!p () (Poly Int) (PMul let26!p let53!p))
(define-fun let49!p () (Poly Int) (PConst 4))
(define-fun let102!p () (Poly Int) (PMul let21!p let49!p))
(define-fun let45!p () (Poly Int) (PConst 8))
(define-fun let101!p () (Poly Int) (PMul let16!p let45!p))
(define-fun let41!p () (Poly Int) (PConst 16))
(define-fun let100!p () (Poly Int) (PMul let11!p let41!p))
(define-fun let37!p () (Poly Int) (PConst 32))
(define-fun let99!p () (Poly Int) (PMul let0!p let37!p))
(define-fun let96!p () (Poly Int) (PConst 64))
(define-fun let98!p () (Poly Int) (PMul let97!p let96!p))
(define-fun let93!p () (Poly Int) (PConst 128))
(define-fun let95!p () (Poly Int) (PMul let94!p let93!p))
(define-fun let90!p () (Poly Int) (PConst 256))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let87!p () (Poly Int) (PConst 512))
(define-fun let89!p () (Poly Int) (PMul let88!p let87!p))
(define-fun let84!p () (Poly Int) (PConst 1024))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let81!p () (Poly Int) (PConst 2048))
(define-fun let83!p () (Poly Int) (PMul let82!p let81!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let31!p let103!p) let102!p) let101!p) let100!p) let99!p) let98!p) let95!p) let92!p) let89!p) let86!p) let83!p))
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
(define-fun let80!p () (Poly Int) (PMul let79!p let60!p))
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
(assert (>= fresh_pf11_sum_bit11 0)) ; native 12
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf10_sum_bit10 0)) ; native 14
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf9_sum_bit9 0)) ; native 16
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf8_sum_bit8 0)) ; native 18
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf7_sum_bit7 0)) ; native 20
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf6_sum_bit6 0)) ; native 22
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let129) ; native 24
(assert let127) ; native 25
(assert let125) ; native 26
(assert let123) ; native 27
(assert let121) ; native 28
(assert let119) ; native 29
(assert let117) ; native 30
(assert let115) ; native 31
(assert let113) ; native 32
(assert let111) ; native 33
(assert let109) ; native 34
(assert let107) ; native 35
(assert let105) ; native 36
(assert (not let36)) ; native 37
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
(assert (eqmodP1 let128!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let126!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let124!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let122!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let120!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let118!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let116!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let114!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let112!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let110!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let108!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let106!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let104!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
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
