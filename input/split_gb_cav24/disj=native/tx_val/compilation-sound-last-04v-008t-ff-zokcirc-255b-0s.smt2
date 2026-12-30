; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-04v-008t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 24/24/24/24 disj 0/0/0/0 neg 1/0/1/0 other 50/0/50/0; selectors 4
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
(declare-fun b () Bool)
(declare-fun d () Bool)
(declare-fun a () Bool)
(declare-fun c () Bool)
(declare-fun return_n2 () Int)
(declare-fun mul_n24 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n23 () Int)
(declare-fun mul_n15 () Int)
(declare-fun c_n1 () Int)
(declare-fun b_n3 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n6 () Int)
(declare-fun mul_n19 () Int)
(declare-fun mul_n18 () Int)
(declare-fun a_n4 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n8 () Int)
(declare-fun mul_n16 () Int)
(declare-fun d_n0 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n5 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n11 () Int)
(declare-fun mul_n10 () Int)
(declare-fun mul_n9 () Int)
(declare-fun mul_n7 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool d)
(define-fun let2 () Bool a)
(define-fun let3 () Bool (= let0 let2))
(define-fun let4 () Bool (not let2))
(define-fun let5 () Bool c)
(define-fun let6 () Bool (ite let5 let1 let5))
(define-fun let7 () Bool (and let3 let6 let1))
(define-fun let8 () Bool (or let0 let7 let4 let6 let4 let3 let1))
(define-fun let9 () Bool (= let0 let5))
(define-fun let10 () Bool (and let2 let8 let7 let4 let9 let6 let8 let5 let9 let8 let0))
(define-fun let11 () Int return_n2)
(define-fun let12 () Int 1)
(define-fun let13 () Bool (= (mod (- let12 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let14 () Bool (= let13 let10))
(define-fun let15 () Int 0)
(define-fun let16 () Bool (= (mod (- let15 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let17 () Bool (or let13 let16))
(define-fun let18 () Bool (and let17 let14))
(define-fun let19 () Int mul_n24)
(define-fun let20 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let21 () Int mul_n14)
(define-fun let22 () Int (* let21 let20))
(define-fun let23 () Int (+ let22 let12))
(define-fun let24 () Int mul_n23)
(define-fun let25 () Int (* let24 let23))
(define-fun let26 () Bool (= (mod (- let25 let19) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int mul_n15)
(define-fun let28 () Int c_n1)
(define-fun let29 () Int (* let28 let20))
(define-fun let30 () Int b_n3)
(define-fun let31 () Int (* let30 let20))
(define-fun let32 () Int (+ let31 let29 let27 let12))
(define-fun let33 () Int mul_n22)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Bool (= (mod (- let34 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int mul_n21)
(define-fun let37 () Int (* let36 let28))
(define-fun let38 () Bool (= (mod (- let37 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int mul_n20)
(define-fun let40 () Int (* let39 let23))
(define-fun let41 () Bool (= (mod (- let40 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let42 () Int mul_n6)
(define-fun let43 () Int (+ let28 let42))
(define-fun let44 () Int mul_n19)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int mul_n18)
(define-fun let48 () Int (* let47 let32))
(define-fun let49 () Bool (= (mod (- let48 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int a_n4)
(define-fun let51 () Int (* let50 let20))
(define-fun let52 () Int (+ let51 let12))
(define-fun let53 () Int mul_n17)
(define-fun let54 () Int (* let53 let52))
(define-fun let55 () Bool (= (mod (- let54 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int mul_n8)
(define-fun let57 () Int mul_n16)
(define-fun let58 () Int (* let57 let56))
(define-fun let59 () Bool (= (mod (- let58 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let60 () Int (* let50 let23))
(define-fun let61 () Bool (= (mod (- let60 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int 2)
(define-fun let63 () Int (* let30 let62))
(define-fun let64 () Int (* let63 let28))
(define-fun let65 () Bool (= (mod (- let64 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int d_n0)
(define-fun let67 () Int (* let66 let20))
(define-fun let68 () Int (+ let67 let12))
(define-fun let69 () Int mul_n13)
(define-fun let70 () Int (* let69 let68))
(define-fun let71 () Bool (= (mod (- let70 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let72 () Int mul_n5)
(define-fun let73 () Int (* let72 let20))
(define-fun let74 () Int (+ let50 let73 let30))
(define-fun let75 () Int mul_n12)
(define-fun let76 () Int (* let75 let74))
(define-fun let77 () Bool (= (mod (- let76 let69) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let78 () Int mul_n11)
(define-fun let79 () Int (* let78 let50))
(define-fun let80 () Bool (= (mod (- let79 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let42 let20))
(define-fun let82 () Int (+ let29 let81 let12))
(define-fun let83 () Int mul_n10)
(define-fun let84 () Int (* let83 let82))
(define-fun let85 () Bool (= (mod (- let84 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int mul_n9)
(define-fun let87 () Int (* let86 let50))
(define-fun let88 () Bool (= (mod (- let87 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let56 let20))
(define-fun let90 () Int (+ let89 let12))
(define-fun let91 () Int (+ let31 let12))
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Bool (= (mod (- let92 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int mul_n7)
(define-fun let95 () Int (* let94 let66))
(define-fun let96 () Bool (= (mod (- let95 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int (+ let51 let72 let31 let12))
(define-fun let98 () Int (* let97 let43))
(define-fun let99 () Bool (= (mod (- let98 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let100 () Int (+ let66 let29))
(define-fun let101 () Int (* let28 let100))
(define-fun let102 () Bool (= (mod (- let101 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int (* let63 let50))
(define-fun let104 () Bool (= (mod (- let103 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Bool (and let104 let102 let99 let96 let93 let88 let85 let80 let77 let71 let65 let61 let59 let55 let49 let46 let41 let38 let35 let26))
(define-fun let106 () Int (ite let1 let12 let15))
(define-fun let107 () Bool (= (mod (- let66 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let108 () Int (ite let2 let12 let15))
(define-fun let109 () Bool (= (mod (- let50 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (ite let5 let12 let15))
(define-fun let111 () Bool (= (mod (- let28 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let112 () Int (ite let0 let12 let15))
(define-fun let113 () Bool (= (mod (- let30 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Bool (and let113 let111 let109 let107))
(define-fun let115 () Bool (and let114 let105))
(define-fun let116 () Bool (=> let115 let18))
(define-fun let117 () Bool (not let116))
(define-fun let30!p () (Poly Int) (PConst b_n3))
(define-fun let12!p () (Poly Int) (PConst 1))
(define-fun let15!p () (Poly Int) (PConst 0))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_1) let12!p) (PMul (PSub (PConst 1) (PConst sel_1)) let15!p)))
(define-fun let28!p () (Poly Int) (PConst c_n1))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_2) let12!p) (PMul (PSub (PConst 1) (PConst sel_2)) let15!p)))
(define-fun let50!p () (Poly Int) (PConst a_n4))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_3) let12!p) (PMul (PSub (PConst 1) (PConst sel_3)) let15!p)))
(define-fun let66!p () (Poly Int) (PConst d_n0))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_4) let12!p) (PMul (PSub (PConst 1) (PConst sel_4)) let15!p)))
(define-fun let62!p () (Poly Int) (PConst 2))
(define-fun let63!p () (Poly Int) (PMul let30!p let62!p))
(define-fun let103!p () (Poly Int) (PMul let63!p let50!p))
(define-fun let72!p () (Poly Int) (PConst mul_n5))
(define-fun let20!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let29!p () (Poly Int) (PMul let28!p let20!p))
(define-fun let100!p () (Poly Int) (PAdd let66!p let29!p))
(define-fun let101!p () (Poly Int) (PMul let28!p let100!p))
(define-fun let42!p () (Poly Int) (PConst mul_n6))
(define-fun let51!p () (Poly Int) (PMul let50!p let20!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let20!p))
(define-fun let97!p () (Poly Int) (PAdd (PAdd (PAdd let51!p let72!p) let31!p) let12!p))
(define-fun let43!p () (Poly Int) (PAdd let28!p let42!p))
(define-fun let98!p () (Poly Int) (PMul let97!p let43!p))
(define-fun let94!p () (Poly Int) (PConst mul_n7))
(define-fun let95!p () (Poly Int) (PMul let94!p let66!p))
(define-fun let56!p () (Poly Int) (PConst mul_n8))
(define-fun let91!p () (Poly Int) (PAdd let31!p let12!p))
(define-fun let89!p () (Poly Int) (PMul let56!p let20!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let12!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let86!p () (Poly Int) (PConst mul_n9))
(define-fun let87!p () (Poly Int) (PMul let86!p let50!p))
(define-fun let83!p () (Poly Int) (PConst mul_n10))
(define-fun let81!p () (Poly Int) (PMul let42!p let20!p))
(define-fun let82!p () (Poly Int) (PAdd (PAdd let29!p let81!p) let12!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let82!p))
(define-fun let78!p () (Poly Int) (PConst mul_n11))
(define-fun let79!p () (Poly Int) (PMul let78!p let50!p))
(define-fun let75!p () (Poly Int) (PConst mul_n12))
(define-fun let73!p () (Poly Int) (PMul let72!p let20!p))
(define-fun let74!p () (Poly Int) (PAdd (PAdd let50!p let73!p) let30!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let74!p))
(define-fun let69!p () (Poly Int) (PConst mul_n13))
(define-fun let67!p () (Poly Int) (PMul let66!p let20!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let12!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let68!p))
(define-fun let21!p () (Poly Int) (PConst mul_n14))
(define-fun let64!p () (Poly Int) (PMul let63!p let28!p))
(define-fun let27!p () (Poly Int) (PConst mul_n15))
(define-fun let22!p () (Poly Int) (PMul let21!p let20!p))
(define-fun let23!p () (Poly Int) (PAdd let22!p let12!p))
(define-fun let60!p () (Poly Int) (PMul let50!p let23!p))
(define-fun let57!p () (Poly Int) (PConst mul_n16))
(define-fun let58!p () (Poly Int) (PMul let57!p let56!p))
(define-fun let53!p () (Poly Int) (PConst mul_n17))
(define-fun let52!p () (Poly Int) (PAdd let51!p let12!p))
(define-fun let54!p () (Poly Int) (PMul let53!p let52!p))
(define-fun let47!p () (Poly Int) (PConst mul_n18))
(define-fun let32!p () (Poly Int) (PAdd (PAdd (PAdd let31!p let29!p) let27!p) let12!p))
(define-fun let48!p () (Poly Int) (PMul let47!p let32!p))
(define-fun let44!p () (Poly Int) (PConst mul_n19))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let39!p () (Poly Int) (PConst mul_n20))
(define-fun let40!p () (Poly Int) (PMul let39!p let23!p))
(define-fun let36!p () (Poly Int) (PConst mul_n21))
(define-fun let37!p () (Poly Int) (PMul let36!p let28!p))
(define-fun let33!p () (Poly Int) (PConst mul_n22))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let24!p () (Poly Int) (PConst mul_n23))
(define-fun let25!p () (Poly Int) (PMul let24!p let23!p))
(define-fun let19!p () (Poly Int) (PConst mul_n24))
; native part
(assert (>= return_n2 0)) ; native 0
(assert (< return_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= mul_n24 0)) ; native 2
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n14 0)) ; native 4
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n23 0)) ; native 6
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= mul_n15 0)) ; native 8
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= c_n1 0)) ; native 10
(assert (< c_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_n3 0)) ; native 12
(assert (< b_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n22 0)) ; native 14
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n21 0)) ; native 16
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n20 0)) ; native 18
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n6 0)) ; native 20
(assert (< mul_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n19 0)) ; native 22
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n18 0)) ; native 24
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_n4 0)) ; native 26
(assert (< a_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= mul_n17 0)) ; native 28
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= mul_n8 0)) ; native 30
(assert (< mul_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= mul_n16 0)) ; native 32
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= d_n0 0)) ; native 34
(assert (< d_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n13 0)) ; native 36
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= mul_n5 0)) ; native 38
(assert (< mul_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= mul_n12 0)) ; native 40
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= mul_n11 0)) ; native 42
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n10 0)) ; native 44
(assert (< mul_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n9 0)) ; native 46
(assert (< mul_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n7 0)) ; native 48
(assert (< mul_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert let113) ; native 50
(assert let111) ; native 51
(assert let109) ; native 52
(assert let107) ; native 53
(assert let104) ; native 54
(assert let102) ; native 55
(assert let99) ; native 56
(assert let96) ; native 57
(assert let93) ; native 58
(assert let88) ; native 59
(assert let85) ; native 60
(assert let80) ; native 61
(assert let77) ; native 62
(assert let71) ; native 63
(assert let65) ; native 64
(assert let61) ; native 65
(assert let59) ; native 66
(assert let55) ; native 67
(assert let49) ; native 68
(assert let46) ; native 69
(assert let41) ; native 70
(assert let38) ; native 71
(assert let35) ; native 72
(assert let26) ; native 73
(assert (not let18)) ; native 74
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let5 1 0))) ; def sel_2
(assert (= sel_3 (ite let2 1 0))) ; def sel_3
(assert (= sel_4 (ite let1 1 0))) ; def sel_4
; algebraic part
(assert (eqmodP1 let30!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let28!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let50!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let66!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let103!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let101!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let98!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let95!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let92!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let87!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let84!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let79!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let76!p let69!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let70!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let64!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let60!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let58!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let54!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let48!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let45!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let40!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let37!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let34!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let25!p let19!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(check-sat)
(exit)
