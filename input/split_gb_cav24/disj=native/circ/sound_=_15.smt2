; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 30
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
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf0_is_zero_inv () Int)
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
(declare-fun sel_17 () Int)
(declare-fun sel_18 () Int)
(declare-fun sel_19 () Int)
(declare-fun sel_20 () Int)
(declare-fun sel_21 () Int)
(declare-fun sel_22 () Int)
(declare-fun sel_23 () Int)
(declare-fun sel_24 () Int)
(declare-fun sel_25 () Int)
(declare-fun sel_26 () Int)
(declare-fun sel_27 () Int)
(declare-fun sel_28 () Int)
(declare-fun sel_29 () Int)
(declare-fun sel_30 () Int)
(define-fun let0 () (_ BitVec 15) b)
(define-fun let1 () (_ BitVec 15) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 16384)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 8192)
(define-fun let17 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 4096)
(define-fun let21 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () Int 2048)
(define-fun let25 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let24 let10))
(define-fun let28 () Int 1024)
(define-fun let29 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let30 () Bool (= let29 let12))
(define-fun let31 () Int (ite let30 let28 let10))
(define-fun let32 () Int 512)
(define-fun let33 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let34 () Bool (= let33 let12))
(define-fun let35 () Int (ite let34 let32 let10))
(define-fun let36 () Int 256)
(define-fun let37 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let38 () Bool (= let37 let12))
(define-fun let39 () Int (ite let38 let36 let10))
(define-fun let40 () Int 128)
(define-fun let41 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let42 () Bool (= let41 let12))
(define-fun let43 () Int (ite let42 let40 let10))
(define-fun let44 () Int 64)
(define-fun let45 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let46 () Bool (= let45 let12))
(define-fun let47 () Int (ite let46 let44 let10))
(define-fun let48 () Int 32)
(define-fun let49 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let50 () Bool (= let49 let12))
(define-fun let51 () Int (ite let50 let48 let10))
(define-fun let52 () Int 16)
(define-fun let53 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let54 () Bool (= let53 let12))
(define-fun let55 () Int (ite let54 let52 let10))
(define-fun let56 () Int 8)
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let58 () Bool (= let57 let12))
(define-fun let59 () Int (ite let58 let56 let10))
(define-fun let60 () Int 4)
(define-fun let61 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let62 () Bool (= let61 let12))
(define-fun let63 () Int (ite let62 let60 let10))
(define-fun let64 () Int 2)
(define-fun let65 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let66 () Bool (= let65 let12))
(define-fun let67 () Int (ite let66 let64 let10))
(define-fun let68 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let69 () Bool (= let68 let12))
(define-fun let70 () Int (ite let69 let4 let10))
(define-fun let71 () Int (+ let70 let67 let63 let59 let55 let51 let47 let43 let39 let35 let31 let27 let23 let19 let15))
(define-fun let72 () Int (- let71))
(define-fun let73 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let74 () Bool (= let73 let12))
(define-fun let75 () Int (ite let74 let11 let10))
(define-fun let76 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let77 () Bool (= let76 let12))
(define-fun let78 () Int (ite let77 let16 let10))
(define-fun let79 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let80 () Bool (= let79 let12))
(define-fun let81 () Int (ite let80 let20 let10))
(define-fun let82 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let83 () Bool (= let82 let12))
(define-fun let84 () Int (ite let83 let24 let10))
(define-fun let85 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let86 () Bool (= let85 let12))
(define-fun let87 () Int (ite let86 let28 let10))
(define-fun let88 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let89 () Bool (= let88 let12))
(define-fun let90 () Int (ite let89 let32 let10))
(define-fun let91 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let92 () Bool (= let91 let12))
(define-fun let93 () Int (ite let92 let36 let10))
(define-fun let94 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let95 () Bool (= let94 let12))
(define-fun let96 () Int (ite let95 let40 let10))
(define-fun let97 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let98 () Bool (= let97 let12))
(define-fun let99 () Int (ite let98 let44 let10))
(define-fun let100 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let101 () Bool (= let100 let12))
(define-fun let102 () Int (ite let101 let48 let10))
(define-fun let103 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let104 () Bool (= let103 let12))
(define-fun let105 () Int (ite let104 let52 let10))
(define-fun let106 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let107 () Bool (= let106 let12))
(define-fun let108 () Int (ite let107 let56 let10))
(define-fun let109 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let110 () Bool (= let109 let12))
(define-fun let111 () Int (ite let110 let60 let10))
(define-fun let112 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let113 () Bool (= let112 let12))
(define-fun let114 () Int (ite let113 let64 let10))
(define-fun let115 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let116 () Bool (= let115 let12))
(define-fun let117 () Int (ite let116 let4 let10))
(define-fun let118 () Int (+ let117 let114 let111 let108 let105 let102 let99 let96 let93 let90 let87 let84 let81 let78 let75))
(define-fun let119 () Int (+ let118 let72))
(define-fun let120 () Int (* let3 let119))
(define-fun let121 () Bool (= (mod (- let120 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int (- let3))
(define-fun let123 () Int (+ let122 let4))
(define-fun let124 () Int fresh_pf0_is_zero_inv)
(define-fun let125 () Int (* let124 let119))
(define-fun let126 () Bool (= (mod (- let125 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Bool (and let126 let121))
(define-fun let128 () Bool (=> let127 let9))
(define-fun let129 () Bool (not let128))
(define-fun let124!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let64!p () (Poly Int) (PConst 2))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_2) let64!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let60!p () (Poly Int) (PConst 4))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_3) let60!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let56!p () (Poly Int) (PConst 8))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_4) let56!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let52!p () (Poly Int) (PConst 16))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_5) let52!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let48!p () (Poly Int) (PConst 32))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_6) let48!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let44!p () (Poly Int) (PConst 64))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_7) let44!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let40!p () (Poly Int) (PConst 128))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_8) let40!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let36!p () (Poly Int) (PConst 256))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_9) let36!p) (PMul (PSub (PConst 1) (PConst sel_9)) let10!p)))
(define-fun let32!p () (Poly Int) (PConst 512))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_10) let32!p) (PMul (PSub (PConst 1) (PConst sel_10)) let10!p)))
(define-fun let28!p () (Poly Int) (PConst 1024))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_11) let28!p) (PMul (PSub (PConst 1) (PConst sel_11)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst 2048))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_12) let24!p) (PMul (PSub (PConst 1) (PConst sel_12)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 4096))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_13) let20!p) (PMul (PSub (PConst 1) (PConst sel_13)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 8192))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_14) let16!p) (PMul (PSub (PConst 1) (PConst sel_14)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 16384))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_15) let11!p) (PMul (PSub (PConst 1) (PConst sel_15)) let10!p)))
(define-fun let118!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let117!p let114!p) let111!p) let108!p) let105!p) let102!p) let99!p) let96!p) let93!p) let90!p) let87!p) let84!p) let81!p) let78!p) let75!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_16) let4!p) (PMul (PSub (PConst 1) (PConst sel_16)) let10!p)))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_17) let64!p) (PMul (PSub (PConst 1) (PConst sel_17)) let10!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_18) let60!p) (PMul (PSub (PConst 1) (PConst sel_18)) let10!p)))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_19) let56!p) (PMul (PSub (PConst 1) (PConst sel_19)) let10!p)))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_20) let52!p) (PMul (PSub (PConst 1) (PConst sel_20)) let10!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_21) let48!p) (PMul (PSub (PConst 1) (PConst sel_21)) let10!p)))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_22) let44!p) (PMul (PSub (PConst 1) (PConst sel_22)) let10!p)))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_23) let40!p) (PMul (PSub (PConst 1) (PConst sel_23)) let10!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_24) let36!p) (PMul (PSub (PConst 1) (PConst sel_24)) let10!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_25) let32!p) (PMul (PSub (PConst 1) (PConst sel_25)) let10!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_26) let28!p) (PMul (PSub (PConst 1) (PConst sel_26)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_27) let24!p) (PMul (PSub (PConst 1) (PConst sel_27)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_28) let20!p) (PMul (PSub (PConst 1) (PConst sel_28)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_29) let16!p) (PMul (PSub (PConst 1) (PConst sel_29)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_30) let11!p) (PMul (PSub (PConst 1) (PConst sel_30)) let10!p)))
(define-fun let71!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let70!p let67!p) let63!p) let59!p) let55!p) let51!p) let47!p) let43!p) let39!p) let35!p) let31!p) let27!p) let23!p) let19!p) let15!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let119!p () (Poly Int) (PAdd let118!p let72!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let119!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let122!p () (Poly Int) (PNeg let3!p))
(define-fun let123!p () (Poly Int) (PAdd let122!p let4!p))
(define-fun let120!p () (Poly Int) (PMul let3!p let119!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let126) ; native 4
(assert let121) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let116 1 0))) ; def sel_1
(assert (= sel_2 (ite let113 1 0))) ; def sel_2
(assert (= sel_3 (ite let110 1 0))) ; def sel_3
(assert (= sel_4 (ite let107 1 0))) ; def sel_4
(assert (= sel_5 (ite let104 1 0))) ; def sel_5
(assert (= sel_6 (ite let101 1 0))) ; def sel_6
(assert (= sel_7 (ite let98 1 0))) ; def sel_7
(assert (= sel_8 (ite let95 1 0))) ; def sel_8
(assert (= sel_9 (ite let92 1 0))) ; def sel_9
(assert (= sel_10 (ite let89 1 0))) ; def sel_10
(assert (= sel_11 (ite let86 1 0))) ; def sel_11
(assert (= sel_12 (ite let83 1 0))) ; def sel_12
(assert (= sel_13 (ite let80 1 0))) ; def sel_13
(assert (= sel_14 (ite let77 1 0))) ; def sel_14
(assert (= sel_15 (ite let74 1 0))) ; def sel_15
(assert (= sel_16 (ite let69 1 0))) ; def sel_16
(assert (= sel_17 (ite let66 1 0))) ; def sel_17
(assert (= sel_18 (ite let62 1 0))) ; def sel_18
(assert (= sel_19 (ite let58 1 0))) ; def sel_19
(assert (= sel_20 (ite let54 1 0))) ; def sel_20
(assert (= sel_21 (ite let50 1 0))) ; def sel_21
(assert (= sel_22 (ite let46 1 0))) ; def sel_22
(assert (= sel_23 (ite let42 1 0))) ; def sel_23
(assert (= sel_24 (ite let38 1 0))) ; def sel_24
(assert (= sel_25 (ite let34 1 0))) ; def sel_25
(assert (= sel_26 (ite let30 1 0))) ; def sel_26
(assert (= sel_27 (ite let26 1 0))) ; def sel_27
(assert (= sel_28 (ite let22 1 0))) ; def sel_28
(assert (= sel_29 (ite let18 1 0))) ; def sel_29
(assert (= sel_30 (ite let14 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let125!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let120!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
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
(assert (eqP (PMul (PConst sel_17) (PSub (PConst sel_17) (PConst 1))) (PConst 0))) ; selfact sel_17
(assert (eqP (PMul (PConst sel_18) (PSub (PConst sel_18) (PConst 1))) (PConst 0))) ; selfact sel_18
(assert (eqP (PMul (PConst sel_19) (PSub (PConst sel_19) (PConst 1))) (PConst 0))) ; selfact sel_19
(assert (eqP (PMul (PConst sel_20) (PSub (PConst sel_20) (PConst 1))) (PConst 0))) ; selfact sel_20
(assert (eqP (PMul (PConst sel_21) (PSub (PConst sel_21) (PConst 1))) (PConst 0))) ; selfact sel_21
(assert (eqP (PMul (PConst sel_22) (PSub (PConst sel_22) (PConst 1))) (PConst 0))) ; selfact sel_22
(assert (eqP (PMul (PConst sel_23) (PSub (PConst sel_23) (PConst 1))) (PConst 0))) ; selfact sel_23
(assert (eqP (PMul (PConst sel_24) (PSub (PConst sel_24) (PConst 1))) (PConst 0))) ; selfact sel_24
(assert (eqP (PMul (PConst sel_25) (PSub (PConst sel_25) (PConst 1))) (PConst 0))) ; selfact sel_25
(assert (eqP (PMul (PConst sel_26) (PSub (PConst sel_26) (PConst 1))) (PConst 0))) ; selfact sel_26
(assert (eqP (PMul (PConst sel_27) (PSub (PConst sel_27) (PConst 1))) (PConst 0))) ; selfact sel_27
(assert (eqP (PMul (PConst sel_28) (PSub (PConst sel_28) (PConst 1))) (PConst 0))) ; selfact sel_28
(assert (eqP (PMul (PConst sel_29) (PSub (PConst sel_29) (PConst 1))) (PConst 0))) ; selfact sel_29
(assert (eqP (PMul (PConst sel_30) (PSub (PConst sel_30) (PConst 1))) (PConst 0))) ; selfact sel_30
(check-sat)
(exit)
