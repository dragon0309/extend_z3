; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 10/10/10/10 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 16)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit4)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit4)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 8)
(define-fun let13 () Int b_def_2_bit3)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit3)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 4)
(define-fun let24 () Int b_def_2_bit2)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit2)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 2)
(define-fun let35 () Int b_def_2_bit1)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit1)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int b_def_2_bit0)
(define-fun let46 () Int (- let45))
(define-fun let47 () Int (+ let46 let1))
(define-fun let48 () Int a_def_2_bit0)
(define-fun let49 () Int (- let48))
(define-fun let50 () Int (+ let49 let1))
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () Int (- let51))
(define-fun let53 () Int (+ let52 let1))
(define-fun let54 () Int (+ let53 let44 let33 let22 let11))
(define-fun let55 () Int b_def_1_bit4)
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (+ let56 let1))
(define-fun let58 () Int a_def_1_bit4)
(define-fun let59 () Int (- let58))
(define-fun let60 () Int (+ let59 let1))
(define-fun let61 () Int (* let60 let57))
(define-fun let62 () Int (- let61))
(define-fun let63 () Int (+ let62 let1))
(define-fun let64 () Int (* let63 let0))
(define-fun let65 () Int b_def_1_bit3)
(define-fun let66 () Int (- let65))
(define-fun let67 () Int (+ let66 let1))
(define-fun let68 () Int a_def_1_bit3)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let12))
(define-fun let75 () Int b_def_1_bit2)
(define-fun let76 () Int (- let75))
(define-fun let77 () Int (+ let76 let1))
(define-fun let78 () Int a_def_1_bit2)
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (+ let79 let1))
(define-fun let81 () Int (* let80 let77))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let82 let1))
(define-fun let84 () Int (* let83 let23))
(define-fun let85 () Int b_def_1_bit1)
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int a_def_1_bit1)
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let89 let1))
(define-fun let91 () Int (* let90 let87))
(define-fun let92 () Int (- let91))
(define-fun let93 () Int (+ let92 let1))
(define-fun let94 () Int (* let93 let34))
(define-fun let95 () Int b_def_1_bit0)
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let96 let1))
(define-fun let98 () Int a_def_1_bit0)
(define-fun let99 () Int (- let98))
(define-fun let100 () Int (+ let99 let1))
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (+ let102 let1))
(define-fun let104 () Int (+ let103 let94 let84 let74 let64))
(define-fun let105 () Bool (= (mod (- let104 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let106 () Bool (= (mod (- let55 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Bool (= (mod (- let65 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Bool (= (mod (- let75 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Bool (= (mod (- let85 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (= (mod (- let95 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Bool (and let110 let109 let108 let107 let106))
(define-fun let112 () Bool (= (mod (- let58 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Bool (= (mod (- let68 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (= (mod (- let78 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Bool (= (mod (- let88 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let116 () Bool (= (mod (- let98 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Bool (and let116 let115 let114 let113 let112))
(define-fun let118 () Bool (and let117 let111))
(define-fun let119 () Bool (=> let118 let105))
(define-fun let120 () Bool (not let119))
(define-fun let98!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let48!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let88!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let78!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let68!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let58!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let95!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let85!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let75!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let65!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let55!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let99!p () (Poly Int) (PNeg let98!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let100!p () (Poly Int) (PAdd let99!p let1!p))
(define-fun let96!p () (Poly Int) (PNeg let95!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let1!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let103!p () (Poly Int) (PAdd let102!p let1!p))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let1!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let1!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let87!p))
(define-fun let92!p () (Poly Int) (PNeg let91!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 2))
(define-fun let94!p () (Poly Int) (PMul let93!p let34!p))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let80!p () (Poly Int) (PAdd let79!p let1!p))
(define-fun let76!p () (Poly Int) (PNeg let75!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let1!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let77!p))
(define-fun let82!p () (Poly Int) (PNeg let81!p))
(define-fun let83!p () (Poly Int) (PAdd let82!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 4))
(define-fun let84!p () (Poly Int) (PMul let83!p let23!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let1!p))
(define-fun let66!p () (Poly Int) (PNeg let65!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let1!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 8))
(define-fun let74!p () (Poly Int) (PMul let73!p let12!p))
(define-fun let59!p () (Poly Int) (PNeg let58!p))
(define-fun let60!p () (Poly Int) (PAdd let59!p let1!p))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let57!p () (Poly Int) (PAdd let56!p let1!p))
(define-fun let61!p () (Poly Int) (PMul let60!p let57!p))
(define-fun let62!p () (Poly Int) (PNeg let61!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 16))
(define-fun let64!p () (Poly Int) (PMul let63!p let0!p))
(define-fun let104!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let103!p let94!p) let84!p) let74!p) let64!p))
(define-fun let49!p () (Poly Int) (PNeg let48!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let1!p))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let47!p () (Poly Int) (PAdd let46!p let1!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
(define-fun let52!p () (Poly Int) (PNeg let51!p))
(define-fun let53!p () (Poly Int) (PAdd let52!p let1!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let1!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let34!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let23!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let1!p))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let1!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let12!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let54!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let53!p let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit4 0)) ; native 0
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit4 0)) ; native 2
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit3 0)) ; native 4
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit3 0)) ; native 6
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit2 0)) ; native 8
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit2 0)) ; native 10
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit1 0)) ; native 12
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit1 0)) ; native 14
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit0 0)) ; native 16
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit0 0)) ; native 18
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_1_bit4 0)) ; native 20
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_1_bit4 0)) ; native 22
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_1_bit3 0)) ; native 24
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_1_bit3 0)) ; native 26
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_1_bit2 0)) ; native 28
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_1_bit2 0)) ; native 30
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_1_bit1 0)) ; native 32
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_1_bit1 0)) ; native 34
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_1_bit0 0)) ; native 36
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit0 0)) ; native 38
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert let116) ; native 40
(assert let115) ; native 41
(assert let114) ; native 42
(assert let113) ; native 43
(assert let112) ; native 44
(assert let110) ; native 45
(assert let109) ; native 46
(assert let108) ; native 47
(assert let107) ; native 48
(assert let106) ; native 49
(assert (not let105)) ; native 50
; algebraic part
(assert (eqmodP1 let98!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let88!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let78!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let68!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let58!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let95!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let85!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let75!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let65!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let55!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (not (eqmodP1 let104!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 50
(check-sat)
(exit)
