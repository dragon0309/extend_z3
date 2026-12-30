; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/0/1/0 other 18/0/18/0; selectors 16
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
(declare-fun fresh_pf7_sub_bit7 () Int)
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf8_sub_bit8 () Int)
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
(declare-fun sel_15 () Int)
(declare-fun sel_16 () Int)
(define-fun let0 () Int fresh_pf7_sub_bit7)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 8) b)
(define-fun let5 () (_ BitVec 8) a)
(define-fun let6 () (_ BitVec 8) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf6_sub_bit6)
(define-fun let12 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf5_sub_bit5)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf4_sub_bit4)
(define-fun let22 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf3_sub_bit3)
(define-fun let27 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf2_sub_bit2)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf1_sub_bit1)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf0_sub_bit0)
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let47 () Int 256)
(define-fun let48 () Int 128)
(define-fun let49 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let50 () Bool (= let49 let3))
(define-fun let51 () Int (ite let50 let48 let1))
(define-fun let52 () Int 64)
(define-fun let53 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let54 () Bool (= let53 let3))
(define-fun let55 () Int (ite let54 let52 let1))
(define-fun let56 () Int 32)
(define-fun let57 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let56 let1))
(define-fun let60 () Int 16)
(define-fun let61 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let62 () Bool (= let61 let3))
(define-fun let63 () Int (ite let62 let60 let1))
(define-fun let64 () Int 8)
(define-fun let65 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let66 () Bool (= let65 let3))
(define-fun let67 () Int (ite let66 let64 let1))
(define-fun let68 () Int 4)
(define-fun let69 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let70 () Bool (= let69 let3))
(define-fun let71 () Int (ite let70 let68 let1))
(define-fun let72 () Int 2)
(define-fun let73 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let72 let1))
(define-fun let76 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let77 () Bool (= let76 let3))
(define-fun let78 () Int (ite let77 let2 let1))
(define-fun let79 () Int (+ let78 let75 let71 let67 let63 let59 let55 let51))
(define-fun let80 () Int (- let79))
(define-fun let81 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let48 let1))
(define-fun let84 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let52 let1))
(define-fun let87 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let56 let1))
(define-fun let90 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let60 let1))
(define-fun let93 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let64 let1))
(define-fun let96 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let97 () Bool (= let96 let3))
(define-fun let98 () Int (ite let97 let68 let1))
(define-fun let99 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let100 () Bool (= let99 let3))
(define-fun let101 () Int (ite let100 let72 let1))
(define-fun let102 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let2 let1))
(define-fun let105 () Int (+ let104 let101 let98 let95 let92 let89 let86 let83))
(define-fun let106 () Int (+ let105 let80 let47))
(define-fun let107 () Int fresh_pf8_sub_bit8)
(define-fun let108 () Int (* let107 let47))
(define-fun let109 () Int (* let0 let48))
(define-fun let110 () Int (* let11 let52))
(define-fun let111 () Int (* let16 let56))
(define-fun let112 () Int (* let21 let60))
(define-fun let113 () Int (* let26 let64))
(define-fun let114 () Int (* let31 let68))
(define-fun let115 () Int (* let36 let72))
(define-fun let116 () Int (+ let41 let115 let114 let113 let112 let111 let110 let109 let108))
(define-fun let117 () Bool (= (mod (- let116 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int (* let107 let107))
(define-fun let119 () Bool (= (mod (- let118 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let0 let0))
(define-fun let121 () Bool (= (mod (- let120 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (* let11 let11))
(define-fun let123 () Bool (= (mod (- let122 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let124 () Int (* let16 let16))
(define-fun let125 () Bool (= (mod (- let124 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int (* let21 let21))
(define-fun let127 () Bool (= (mod (- let126 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let26 let26))
(define-fun let129 () Bool (= (mod (- let128 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let130 () Int (* let31 let31))
(define-fun let131 () Bool (= (mod (- let130 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let36 let36))
(define-fun let133 () Bool (= (mod (- let132 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let134 () Int (* let41 let41))
(define-fun let135 () Bool (= (mod (- let134 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Bool (and let135 let133 let131 let129 let127 let125 let123 let121 let119 let117))
(define-fun let137 () Bool (=> let136 let46))
(define-fun let138 () Bool (not let137))
(define-fun let41!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let134!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let132!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let130!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let128!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let126!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let124!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let122!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let120!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let107!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let118!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let72!p () (Poly Int) (PConst 2))
(define-fun let115!p () (Poly Int) (PMul let36!p let72!p))
(define-fun let68!p () (Poly Int) (PConst 4))
(define-fun let114!p () (Poly Int) (PMul let31!p let68!p))
(define-fun let64!p () (Poly Int) (PConst 8))
(define-fun let113!p () (Poly Int) (PMul let26!p let64!p))
(define-fun let60!p () (Poly Int) (PConst 16))
(define-fun let112!p () (Poly Int) (PMul let21!p let60!p))
(define-fun let56!p () (Poly Int) (PConst 32))
(define-fun let111!p () (Poly Int) (PMul let16!p let56!p))
(define-fun let52!p () (Poly Int) (PConst 64))
(define-fun let110!p () (Poly Int) (PMul let11!p let52!p))
(define-fun let48!p () (Poly Int) (PConst 128))
(define-fun let109!p () (Poly Int) (PMul let0!p let48!p))
(define-fun let47!p () (Poly Int) (PConst 256))
(define-fun let108!p () (Poly Int) (PMul let107!p let47!p))
(define-fun let116!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let41!p let115!p) let114!p) let113!p) let112!p) let111!p) let110!p) let109!p) let108!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_2) let72!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_3) let68!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_4) let64!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_5) let60!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_6) let56!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_7) let52!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_8) let48!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let104!p let101!p) let98!p) let95!p) let92!p) let89!p) let86!p) let83!p))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_10) let72!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_11) let68!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_12) let64!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_13) let60!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_14) let56!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_15) let52!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_16) let48!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let79!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let78!p let75!p) let71!p) let67!p) let63!p) let59!p) let55!p) let51!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd let105!p let80!p) let47!p))
; native part
(assert (>= fresh_pf7_sub_bit7 0)) ; native 0
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf6_sub_bit6 0)) ; native 2
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf5_sub_bit5 0)) ; native 4
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf4_sub_bit4 0)) ; native 6
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_sub_bit3 0)) ; native 8
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_sub_bit2 0)) ; native 10
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_sub_bit1 0)) ; native 12
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_sub_bit0 0)) ; native 14
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_sub_bit8 0)) ; native 16
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert let135) ; native 18
(assert let133) ; native 19
(assert let131) ; native 20
(assert let129) ; native 21
(assert let127) ; native 22
(assert let125) ; native 23
(assert let123) ; native 24
(assert let121) ; native 25
(assert let119) ; native 26
(assert let117) ; native 27
(assert (not let46)) ; native 28
; selector definitions
(assert (= sel_1 (ite let103 1 0))) ; def sel_1
(assert (= sel_2 (ite let100 1 0))) ; def sel_2
(assert (= sel_3 (ite let97 1 0))) ; def sel_3
(assert (= sel_4 (ite let94 1 0))) ; def sel_4
(assert (= sel_5 (ite let91 1 0))) ; def sel_5
(assert (= sel_6 (ite let88 1 0))) ; def sel_6
(assert (= sel_7 (ite let85 1 0))) ; def sel_7
(assert (= sel_8 (ite let82 1 0))) ; def sel_8
(assert (= sel_9 (ite let77 1 0))) ; def sel_9
(assert (= sel_10 (ite let74 1 0))) ; def sel_10
(assert (= sel_11 (ite let70 1 0))) ; def sel_11
(assert (= sel_12 (ite let66 1 0))) ; def sel_12
(assert (= sel_13 (ite let62 1 0))) ; def sel_13
(assert (= sel_14 (ite let58 1 0))) ; def sel_14
(assert (= sel_15 (ite let54 1 0))) ; def sel_15
(assert (= sel_16 (ite let50 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let134!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 18
(assert (eqmodP1 let132!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 19
(assert (eqmodP1 let130!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 20
(assert (eqmodP1 let128!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 21
(assert (eqmodP1 let126!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let124!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let122!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let120!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let118!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let116!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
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
(assert (eqP (PMul (PConst sel_15) (PSub (PConst sel_15) (PConst 1))) (PConst 0))) ; selfact sel_15
(assert (eqP (PMul (PConst sel_16) (PSub (PConst sel_16) (PConst 1))) (PConst 0))) ; selfact sel_16
(check-sat)
(exit)
