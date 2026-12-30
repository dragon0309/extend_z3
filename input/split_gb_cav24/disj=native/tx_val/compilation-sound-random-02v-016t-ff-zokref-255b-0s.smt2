; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-02v-016t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 30/30/30/30 disj 0/0/0/0 neg 1/0/1/0 other 58/0/58/0; selectors 2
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
(declare-fun a () Bool)
(declare-fun out () Int)
(declare-fun _46 () Int)
(declare-fun _28 () Int)
(declare-fun _45 () Int)
(declare-fun _38 () Int)
(declare-fun _43 () Int)
(declare-fun _42 () Int)
(declare-fun _27 () Int)
(declare-fun _22 () Int)
(declare-fun _19 () Int)
(declare-fun _37 () Int)
(declare-fun _0 () Int)
(declare-fun _36 () Int)
(declare-fun _34 () Int)
(declare-fun _33 () Int)
(declare-fun _17 () Int)
(declare-fun _16 () Int)
(declare-fun _25 () Int)
(declare-fun _26 () Int)
(declare-fun _6 () Int)
(declare-fun _5 () Int)
(declare-fun _20 () Int)
(declare-fun _24 () Int)
(declare-fun _12 () Int)
(declare-fun _1 () Int)
(declare-fun _11 () Int)
(declare-fun _10 () Int)
(declare-fun _9 () Int)
(declare-fun _8 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool a)
(define-fun let2 () Bool (ite let0 let1 let0))
(define-fun let3 () Bool (and let0 let2 let1 let1 let1 let0))
(define-fun let4 () Bool (ite let2 let2 let3))
(define-fun let5 () Bool (=> let4 let3))
(define-fun let6 () Bool (= let3 let4))
(define-fun let7 () Bool (=> let6 let5))
(define-fun let8 () Bool (not let5))
(define-fun let9 () Bool (=> let8 let7))
(define-fun let10 () Bool (or let9 let4))
(define-fun let11 () Bool (and let6 let2))
(define-fun let12 () Bool (=> let11 let7))
(define-fun let13 () Bool (= let12 let10))
(define-fun let14 () Bool (ite let12 let8 let5))
(define-fun let15 () Bool (or let4 let7 let14 let1))
(define-fun let16 () Bool (ite let7 let5 let12))
(define-fun let17 () Bool (and let16 let15 let13))
(define-fun let18 () Int out)
(define-fun let19 () Int 1)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (= let20 let17))
(define-fun let22 () Int 0)
(define-fun let23 () Bool (= (mod (- let22 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (or let20 let23))
(define-fun let25 () Bool (and let24 let21))
(define-fun let26 () Int _46)
(define-fun let27 () Bool (= (mod (- let26 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let28 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let29 () Int _28)
(define-fun let30 () Int (* let29 let28))
(define-fun let31 () Int (+ let30 let19))
(define-fun let32 () Int _45)
(define-fun let33 () Int (* let32 let31))
(define-fun let34 () Bool (= (mod (- let33 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int _38)
(define-fun let36 () Int _43)
(define-fun let37 () Int _42)
(define-fun let38 () Int (+ let37 let36))
(define-fun let39 () Int (* let38 let35))
(define-fun let40 () Bool (= (mod (- let39 let32) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int _27)
(define-fun let42 () Int _22)
(define-fun let43 () Int (* let42 let28))
(define-fun let44 () Int (+ let43 let19))
(define-fun let45 () Int (* let44 let41))
(define-fun let46 () Bool (= (mod (- let45 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int _19)
(define-fun let48 () Int (* let42 let47))
(define-fun let49 () Bool (= (mod (- let48 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let50 () Int (* let35 let28))
(define-fun let51 () Int _37)
(define-fun let52 () Int _0)
(define-fun let53 () Int (+ let52 let51 let50))
(define-fun let54 () Int (* let51 let52))
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let51 let28))
(define-fun let57 () Int _36)
(define-fun let58 () Int _34)
(define-fun let59 () Int _33)
(define-fun let60 () Int (+ let59 let58 let57 let56))
(define-fun let61 () Int (+ let59 let58))
(define-fun let62 () Int (* let57 let61))
(define-fun let63 () Bool (= (mod (- let62 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int (* let57 let28))
(define-fun let65 () Int _17)
(define-fun let66 () Int _16)
(define-fun let67 () Int (+ let66 let65 let42 let64))
(define-fun let68 () Int (+ let66 let65))
(define-fun let69 () Int (* let68 let42))
(define-fun let70 () Bool (= (mod (- let69 let67) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let41 let28))
(define-fun let72 () Int (+ let71 let19))
(define-fun let73 () Int (* let72 let47))
(define-fun let74 () Bool (= (mod (- let73 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let47 let28))
(define-fun let76 () Int (+ let75 let19))
(define-fun let77 () Int (* let41 let76))
(define-fun let78 () Bool (= (mod (- let77 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let79 () Int _25)
(define-fun let80 () Int (* let79 let28))
(define-fun let81 () Int (+ let80 let41))
(define-fun let82 () Int (* let81 let81))
(define-fun let83 () Bool (= (mod (- let82 let29) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let84 () Int _26)
(define-fun let85 () Int (* let84 let28))
(define-fun let86 () Int (+ let42 let85 let71 let19))
(define-fun let87 () Int (+ let85 let19))
(define-fun let88 () Int (* let87 let42))
(define-fun let89 () Bool (= (mod (- let88 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let90 () Int _6)
(define-fun let91 () Int _5)
(define-fun let92 () Int (+ let91 let90))
(define-fun let93 () Int _20)
(define-fun let94 () Int (* let93 let28))
(define-fun let95 () Int (+ let94 let19))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Bool (= (mod (- let96 let84) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let98 () Int _24)
(define-fun let99 () Int (+ let66 let65 let98 let80))
(define-fun let100 () Int (* let98 let68))
(define-fun let101 () Bool (= (mod (- let100 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (+ let47 let93 let43))
(define-fun let103 () Int (* let93 let47))
(define-fun let104 () Bool (= (mod (- let103 let102) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let105 () Int (* let65 let28))
(define-fun let106 () Int (* let66 let28))
(define-fun let107 () Int _12)
(define-fun let108 () Int (+ let107 let106 let105))
(define-fun let109 () Int (* let108 let108))
(define-fun let110 () Bool (= (mod (- let109 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let111 () Int (+ let107 let106 let105 let75 let19))
(define-fun let112 () Int (+ let106 let105 let19))
(define-fun let113 () Int (* let112 let107))
(define-fun let114 () Bool (= (mod (- let113 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let90 let28))
(define-fun let116 () Int (* let91 let28))
(define-fun let117 () Int (+ let116 let115 let19))
(define-fun let118 () Int (* let117 let107))
(define-fun let119 () Bool (= (mod (- let118 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let120 () Int (* let92 let92))
(define-fun let121 () Bool (= (mod (- let120 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let122 () Int _1)
(define-fun let123 () Int _11)
(define-fun let124 () Int (* let123 let122))
(define-fun let125 () Bool (= (mod (- let124 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let126 () Int _10)
(define-fun let127 () Int (* let126 let52))
(define-fun let128 () Bool (= (mod (- let127 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int _9)
(define-fun let130 () Int (* let129 let52))
(define-fun let131 () Bool (= (mod (- let130 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int _8)
(define-fun let133 () Int (* let132 let52))
(define-fun let134 () Bool (= (mod (- let133 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let122 let92))
(define-fun let136 () Bool (= (mod (- let135 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let122 let28))
(define-fun let138 () Int (+ let137 let19))
(define-fun let139 () Int (* let138 let122))
(define-fun let140 () Bool (= (mod (- let139 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let122 let52))
(define-fun let142 () Bool (= (mod (- let141 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let122 let122))
(define-fun let144 () Bool (= (mod (- let143 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let52 let52))
(define-fun let146 () Bool (= (mod (- let145 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Bool (and let146 let144 let142 let140 let136 let134 let131 let128 let125 let121 let119 let114 let110 let104 let101 let97 let89 let83 let78 let74 let70 let63 let55 let49 let46 let40 let34 let27))
(define-fun let148 () Int (ite let1 let19 let22))
(define-fun let149 () Bool (= (mod (- let52 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (ite let0 let19 let22))
(define-fun let151 () Bool (= (mod (- let122 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Bool (and let151 let149))
(define-fun let153 () Bool (and let152 let147))
(define-fun let154 () Bool (=> let153 let25))
(define-fun let155 () Bool (not let154))
(define-fun let122!p () (Poly Int) (PConst _1))
(define-fun let19!p () (Poly Int) (PConst 1))
(define-fun let22!p () (Poly Int) (PConst 0))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_1) let19!p) (PMul (PSub (PConst 1) (PConst sel_1)) let22!p)))
(define-fun let52!p () (Poly Int) (PConst _0))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_2) let19!p) (PMul (PSub (PConst 1) (PConst sel_2)) let22!p)))
(define-fun let145!p () (Poly Int) (PMul let52!p let52!p))
(define-fun let143!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let141!p () (Poly Int) (PMul let122!p let52!p))
(define-fun let91!p () (Poly Int) (PConst _5))
(define-fun let28!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let137!p () (Poly Int) (PMul let122!p let28!p))
(define-fun let138!p () (Poly Int) (PAdd let137!p let19!p))
(define-fun let139!p () (Poly Int) (PMul let138!p let122!p))
(define-fun let90!p () (Poly Int) (PConst _6))
(define-fun let92!p () (Poly Int) (PAdd let91!p let90!p))
(define-fun let135!p () (Poly Int) (PMul let122!p let92!p))
(define-fun let132!p () (Poly Int) (PConst _8))
(define-fun let133!p () (Poly Int) (PMul let132!p let52!p))
(define-fun let129!p () (Poly Int) (PConst _9))
(define-fun let130!p () (Poly Int) (PMul let129!p let52!p))
(define-fun let126!p () (Poly Int) (PConst _10))
(define-fun let127!p () (Poly Int) (PMul let126!p let52!p))
(define-fun let123!p () (Poly Int) (PConst _11))
(define-fun let124!p () (Poly Int) (PMul let123!p let122!p))
(define-fun let107!p () (Poly Int) (PConst _12))
(define-fun let120!p () (Poly Int) (PMul let92!p let92!p))
(define-fun let66!p () (Poly Int) (PConst _16))
(define-fun let116!p () (Poly Int) (PMul let91!p let28!p))
(define-fun let115!p () (Poly Int) (PMul let90!p let28!p))
(define-fun let117!p () (Poly Int) (PAdd (PAdd let116!p let115!p) let19!p))
(define-fun let118!p () (Poly Int) (PMul let117!p let107!p))
(define-fun let65!p () (Poly Int) (PConst _17))
(define-fun let106!p () (Poly Int) (PMul let66!p let28!p))
(define-fun let105!p () (Poly Int) (PMul let65!p let28!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd let106!p let105!p) let19!p))
(define-fun let113!p () (Poly Int) (PMul let112!p let107!p))
(define-fun let47!p () (Poly Int) (PConst _19))
(define-fun let75!p () (Poly Int) (PMul let47!p let28!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let107!p let106!p) let105!p) let75!p) let19!p))
(define-fun let108!p () (Poly Int) (PAdd (PAdd let107!p let106!p) let105!p))
(define-fun let109!p () (Poly Int) (PMul let108!p let108!p))
(define-fun let93!p () (Poly Int) (PConst _20))
(define-fun let103!p () (Poly Int) (PMul let93!p let47!p))
(define-fun let42!p () (Poly Int) (PConst _22))
(define-fun let43!p () (Poly Int) (PMul let42!p let28!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd let47!p let93!p) let43!p))
(define-fun let98!p () (Poly Int) (PConst _24))
(define-fun let68!p () (Poly Int) (PAdd let66!p let65!p))
(define-fun let100!p () (Poly Int) (PMul let98!p let68!p))
(define-fun let79!p () (Poly Int) (PConst _25))
(define-fun let80!p () (Poly Int) (PMul let79!p let28!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd (PAdd let66!p let65!p) let98!p) let80!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let28!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let19!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let92!p))
(define-fun let84!p () (Poly Int) (PConst _26))
(define-fun let85!p () (Poly Int) (PMul let84!p let28!p))
(define-fun let87!p () (Poly Int) (PAdd let85!p let19!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let42!p))
(define-fun let41!p () (Poly Int) (PConst _27))
(define-fun let71!p () (Poly Int) (PMul let41!p let28!p))
(define-fun let86!p () (Poly Int) (PAdd (PAdd (PAdd let42!p let85!p) let71!p) let19!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let41!p))
(define-fun let82!p () (Poly Int) (PMul let81!p let81!p))
(define-fun let29!p () (Poly Int) (PConst _28))
(define-fun let76!p () (Poly Int) (PAdd let75!p let19!p))
(define-fun let77!p () (Poly Int) (PMul let41!p let76!p))
(define-fun let59!p () (Poly Int) (PConst _33))
(define-fun let72!p () (Poly Int) (PAdd let71!p let19!p))
(define-fun let73!p () (Poly Int) (PMul let72!p let47!p))
(define-fun let58!p () (Poly Int) (PConst _34))
(define-fun let69!p () (Poly Int) (PMul let68!p let42!p))
(define-fun let57!p () (Poly Int) (PConst _36))
(define-fun let64!p () (Poly Int) (PMul let57!p let28!p))
(define-fun let67!p () (Poly Int) (PAdd (PAdd (PAdd let66!p let65!p) let42!p) let64!p))
(define-fun let61!p () (Poly Int) (PAdd let59!p let58!p))
(define-fun let62!p () (Poly Int) (PMul let57!p let61!p))
(define-fun let51!p () (Poly Int) (PConst _37))
(define-fun let56!p () (Poly Int) (PMul let51!p let28!p))
(define-fun let60!p () (Poly Int) (PAdd (PAdd (PAdd let59!p let58!p) let57!p) let56!p))
(define-fun let54!p () (Poly Int) (PMul let51!p let52!p))
(define-fun let35!p () (Poly Int) (PConst _38))
(define-fun let50!p () (Poly Int) (PMul let35!p let28!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let50!p))
(define-fun let48!p () (Poly Int) (PMul let42!p let47!p))
(define-fun let37!p () (Poly Int) (PConst _42))
(define-fun let44!p () (Poly Int) (PAdd let43!p let19!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let41!p))
(define-fun let36!p () (Poly Int) (PConst _43))
(define-fun let38!p () (Poly Int) (PAdd let37!p let36!p))
(define-fun let39!p () (Poly Int) (PMul let38!p let35!p))
(define-fun let32!p () (Poly Int) (PConst _45))
(define-fun let30!p () (Poly Int) (PMul let29!p let28!p))
(define-fun let31!p () (Poly Int) (PAdd let30!p let19!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let31!p))
(define-fun let26!p () (Poly Int) (PConst _46))
(define-fun let18!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _46 0)) ; native 2
(assert (< _46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _28 0)) ; native 4
(assert (< _28 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _45 0)) ; native 6
(assert (< _45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _38 0)) ; native 8
(assert (< _38 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _43 0)) ; native 10
(assert (< _43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _42 0)) ; native 12
(assert (< _42 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _27 0)) ; native 14
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _22 0)) ; native 16
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _19 0)) ; native 18
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _37 0)) ; native 20
(assert (< _37 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _0 0)) ; native 22
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _36 0)) ; native 24
(assert (< _36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _34 0)) ; native 26
(assert (< _34 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _33 0)) ; native 28
(assert (< _33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _17 0)) ; native 30
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _16 0)) ; native 32
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _25 0)) ; native 34
(assert (< _25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _26 0)) ; native 36
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _6 0)) ; native 38
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _5 0)) ; native 40
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _20 0)) ; native 42
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _24 0)) ; native 44
(assert (< _24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _12 0)) ; native 46
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _1 0)) ; native 48
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _11 0)) ; native 50
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _10 0)) ; native 52
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _9 0)) ; native 54
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _8 0)) ; native 56
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert let151) ; native 58
(assert let149) ; native 59
(assert let146) ; native 60
(assert let144) ; native 61
(assert let142) ; native 62
(assert let140) ; native 63
(assert let136) ; native 64
(assert let134) ; native 65
(assert let131) ; native 66
(assert let128) ; native 67
(assert let125) ; native 68
(assert let121) ; native 69
(assert let119) ; native 70
(assert let114) ; native 71
(assert let110) ; native 72
(assert let104) ; native 73
(assert let101) ; native 74
(assert let97) ; native 75
(assert let89) ; native 76
(assert let83) ; native 77
(assert let78) ; native 78
(assert let74) ; native 79
(assert let70) ; native 80
(assert let63) ; native 81
(assert let55) ; native 82
(assert let49) ; native 83
(assert let46) ; native 84
(assert let40) ; native 85
(assert let34) ; native 86
(assert let27) ; native 87
(assert (not let25)) ; native 88
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let1 1 0))) ; def sel_2
; algebraic part
(assert (eqmodP1 let122!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let52!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let145!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let143!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let141!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let139!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let135!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let133!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let130!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let127!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let124!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let120!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let118!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let113!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let109!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let103!p let102!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let100!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let96!p let84!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let88!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let82!p let29!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let77!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let73!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let69!p let67!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let62!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let48!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let45!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let39!p let32!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let33!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let26!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(check-sat)
(exit)
