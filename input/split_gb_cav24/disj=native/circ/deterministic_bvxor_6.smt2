; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_6.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/1/1/1 other 48/0/48/0; selectors 0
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
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 32)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit5)
(define-fun let3 () Int b_def_2_bit5)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 16)
(define-fun let9 () Int a_def_2_bit4)
(define-fun let10 () Int b_def_2_bit4)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 8)
(define-fun let16 () Int a_def_2_bit3)
(define-fun let17 () Int b_def_2_bit3)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 4)
(define-fun let23 () Int a_def_2_bit2)
(define-fun let24 () Int b_def_2_bit2)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int a_def_2_bit1)
(define-fun let30 () Int b_def_2_bit1)
(define-fun let31 () Int (* let30 let29 let1))
(define-fun let32 () Int (- let31))
(define-fun let33 () Int (+ let30 let29 let32))
(define-fun let34 () Int (* let33 let1))
(define-fun let35 () Int a_def_2_bit0)
(define-fun let36 () Int b_def_2_bit0)
(define-fun let37 () Int (* let36 let35 let1))
(define-fun let38 () Int (- let37))
(define-fun let39 () Int (+ let36 let35 let38))
(define-fun let40 () Int (+ let39 let34 let28 let21 let14 let7))
(define-fun let41 () Int a_def_1_bit5)
(define-fun let42 () Int b_def_1_bit5)
(define-fun let43 () Int (* let42 let41 let1))
(define-fun let44 () Int (- let43))
(define-fun let45 () Int (+ let42 let41 let44))
(define-fun let46 () Int (* let45 let0))
(define-fun let47 () Int a_def_1_bit4)
(define-fun let48 () Int b_def_1_bit4)
(define-fun let49 () Int (* let48 let47 let1))
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let48 let47 let50))
(define-fun let52 () Int (* let51 let8))
(define-fun let53 () Int a_def_1_bit3)
(define-fun let54 () Int b_def_1_bit3)
(define-fun let55 () Int (* let54 let53 let1))
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (+ let54 let53 let56))
(define-fun let58 () Int (* let57 let15))
(define-fun let59 () Int a_def_1_bit2)
(define-fun let60 () Int b_def_1_bit2)
(define-fun let61 () Int (* let60 let59 let1))
(define-fun let62 () Int (- let61))
(define-fun let63 () Int (+ let60 let59 let62))
(define-fun let64 () Int (* let63 let22))
(define-fun let65 () Int a_def_1_bit1)
(define-fun let66 () Int b_def_1_bit1)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let1))
(define-fun let71 () Int a_def_1_bit0)
(define-fun let72 () Int b_def_1_bit0)
(define-fun let73 () Int (* let72 let71 let1))
(define-fun let74 () Int (- let73))
(define-fun let75 () Int (+ let72 let71 let74))
(define-fun let76 () Int (+ let75 let70 let64 let58 let52 let46))
(define-fun let77 () Bool (= (mod (- let76 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Bool (= (mod (- let42 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Bool (= (mod (- let48 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Bool (= (mod (- let54 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (= (mod (- let60 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Bool (= (mod (- let66 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let83 () Bool (= (mod (- let72 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Bool (and let83 let82 let81 let80 let79 let78))
(define-fun let85 () Bool (= (mod (- let41 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Bool (= (mod (- let47 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let87 () Bool (= (mod (- let53 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Bool (= (mod (- let59 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Bool (= (mod (- let65 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Bool (= (mod (- let71 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Bool (and let90 let89 let88 let87 let86 let85))
(define-fun let92 () Bool (and let91 let84))
(define-fun let93 () Bool (=> let92 let77))
(define-fun let94 () Bool (not let93))
(define-fun let71!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let35!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let65!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let29!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let59!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let53!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let47!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let41!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let72!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let36!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let66!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let30!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let60!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let54!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let48!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let42!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let73!p () (Poly Int) (PMul (PMul let72!p let71!p) let1!p))
(define-fun let74!p () (Poly Int) (PNeg let73!p))
(define-fun let75!p () (Poly Int) (PAdd (PAdd let72!p let71!p) let74!p))
(define-fun let67!p () (Poly Int) (PMul (PMul let66!p let65!p) let1!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd let66!p let65!p) let68!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let1!p))
(define-fun let61!p () (Poly Int) (PMul (PMul let60!p let59!p) let1!p))
(define-fun let62!p () (Poly Int) (PNeg let61!p))
(define-fun let63!p () (Poly Int) (PAdd (PAdd let60!p let59!p) let62!p))
(define-fun let22!p () (Poly Int) (PConst 4))
(define-fun let64!p () (Poly Int) (PMul let63!p let22!p))
(define-fun let55!p () (Poly Int) (PMul (PMul let54!p let53!p) let1!p))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let57!p () (Poly Int) (PAdd (PAdd let54!p let53!p) let56!p))
(define-fun let15!p () (Poly Int) (PConst 8))
(define-fun let58!p () (Poly Int) (PMul let57!p let15!p))
(define-fun let49!p () (Poly Int) (PMul (PMul let48!p let47!p) let1!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd (PAdd let48!p let47!p) let50!p))
(define-fun let8!p () (Poly Int) (PConst 16))
(define-fun let52!p () (Poly Int) (PMul let51!p let8!p))
(define-fun let43!p () (Poly Int) (PMul (PMul let42!p let41!p) let1!p))
(define-fun let44!p () (Poly Int) (PNeg let43!p))
(define-fun let45!p () (Poly Int) (PAdd (PAdd let42!p let41!p) let44!p))
(define-fun let0!p () (Poly Int) (PConst 32))
(define-fun let46!p () (Poly Int) (PMul let45!p let0!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let75!p let70!p) let64!p) let58!p) let52!p) let46!p))
(define-fun let37!p () (Poly Int) (PMul (PMul let36!p let35!p) let1!p))
(define-fun let38!p () (Poly Int) (PNeg let37!p))
(define-fun let39!p () (Poly Int) (PAdd (PAdd let36!p let35!p) let38!p))
(define-fun let31!p () (Poly Int) (PMul (PMul let30!p let29!p) let1!p))
(define-fun let32!p () (Poly Int) (PNeg let31!p))
(define-fun let33!p () (Poly Int) (PAdd (PAdd let30!p let29!p) let32!p))
(define-fun let34!p () (Poly Int) (PMul let33!p let1!p))
(define-fun let25!p () (Poly Int) (PMul (PMul let24!p let23!p) let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let22!p))
(define-fun let18!p () (Poly Int) (PMul (PMul let17!p let16!p) let1!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let19!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let15!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let40!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd let39!p let34!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit5 0)) ; native 0
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit5 0)) ; native 2
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit4 0)) ; native 4
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit4 0)) ; native 6
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit3 0)) ; native 8
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit3 0)) ; native 10
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit2 0)) ; native 12
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit2 0)) ; native 14
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit1 0)) ; native 16
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit1 0)) ; native 18
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit0 0)) ; native 20
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit0 0)) ; native 22
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_1_bit5 0)) ; native 24
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_1_bit5 0)) ; native 26
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_1_bit4 0)) ; native 28
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_1_bit4 0)) ; native 30
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_1_bit3 0)) ; native 32
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_1_bit3 0)) ; native 34
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_1_bit2 0)) ; native 36
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_1_bit2 0)) ; native 38
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_1_bit1 0)) ; native 40
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_1_bit1 0)) ; native 42
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_1_bit0 0)) ; native 44
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_1_bit0 0)) ; native 46
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert let90) ; native 48
(assert let89) ; native 49
(assert let88) ; native 50
(assert let87) ; native 51
(assert let86) ; native 52
(assert let85) ; native 53
(assert let83) ; native 54
(assert let82) ; native 55
(assert let81) ; native 56
(assert let80) ; native 57
(assert let79) ; native 58
(assert let78) ; native 59
(assert (not let77)) ; native 60
; algebraic part
(assert (eqmodP1 let71!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let65!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let59!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let53!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let47!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let41!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let72!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let66!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let60!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let54!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let48!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let42!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (not (eqmodP1 let76!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 60
(check-sat)
(exit)
