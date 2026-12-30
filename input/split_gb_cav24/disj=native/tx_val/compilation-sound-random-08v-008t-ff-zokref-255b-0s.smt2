; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-random-08v-008t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 35/35/35/35 disj 0/0/0/0 neg 1/0/1/0 other 56/0/56/0; selectors 8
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
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun a () Bool)
(declare-fun h () Bool)
(declare-fun f () Bool)
(declare-fun c () Bool)
(declare-fun g () Bool)
(declare-fun out () Int)
(declare-fun _32 () Int)
(declare-fun _31 () Int)
(declare-fun _11 () Int)
(declare-fun _30 () Int)
(declare-fun _13 () Int)
(declare-fun _5 () Int)
(declare-fun _29 () Int)
(declare-fun _4 () Int)
(declare-fun _27 () Int)
(declare-fun _26 () Int)
(declare-fun _0 () Int)
(declare-fun _22 () Int)
(declare-fun _21 () Int)
(declare-fun _1 () Int)
(declare-fun _20 () Int)
(declare-fun _2 () Int)
(declare-fun _19 () Int)
(declare-fun _7 () Int)
(declare-fun _18 () Int)
(declare-fun _6 () Int)
(declare-fun _17 () Int)
(declare-fun _16 () Int)
(declare-fun _15 () Int)
(declare-fun _14 () Int)
(declare-fun _8 () Int)
(declare-fun _12 () Int)
(declare-fun _3 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool b)
(define-fun let1 () Bool e)
(define-fun let2 () Bool d)
(define-fun let3 () Bool (= let2 let1))
(define-fun let4 () Bool (not let3))
(define-fun let5 () Bool (=> let4 let0))
(define-fun let6 () Bool a)
(define-fun let7 () Bool h)
(define-fun let8 () Bool (and let7 let2 let6))
(define-fun let9 () Bool f)
(define-fun let10 () Bool c)
(define-fun let11 () Bool g)
(define-fun let12 () Bool (or let3 let6 let10 let0 let11 let9 let11 let7 let10 let0))
(define-fun let13 () Bool (ite let1 let12 let6))
(define-fun let14 () Bool (and let13 let1 let9))
(define-fun let15 () Bool (or let14 let8 let5))
(define-fun let16 () Int out)
(define-fun let17 () Int 1)
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Bool (= let18 let15))
(define-fun let20 () Int 0)
(define-fun let21 () Bool (= (mod (- let20 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let22 () Bool (or let18 let21))
(define-fun let23 () Bool (and let22 let19))
(define-fun let24 () Int _32)
(define-fun let25 () Bool (= (mod (- let24 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let27 () Int (* let24 let26))
(define-fun let28 () Int _31)
(define-fun let29 () Int _11)
(define-fun let30 () Int (+ let29 let28 let27))
(define-fun let31 () Int (* let28 let29))
(define-fun let32 () Bool (= (mod (- let31 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let28 let26))
(define-fun let34 () Int _30)
(define-fun let35 () Int _13)
(define-fun let36 () Int (+ let35 let34 let33))
(define-fun let37 () Int (* let34 let35))
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int _5)
(define-fun let40 () Int _29)
(define-fun let41 () Int (* let40 let39))
(define-fun let42 () Bool (= (mod (- let41 let34) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let43 () Int _4)
(define-fun let44 () Int _27)
(define-fun let45 () Int _26)
(define-fun let46 () Int (+ let45 let44))
(define-fun let47 () Int (* let46 let43))
(define-fun let48 () Bool (= (mod (- let47 let40) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let49 () Int _0)
(define-fun let50 () Int (* let43 let26))
(define-fun let51 () Int (+ let50 let17))
(define-fun let52 () Int (* let51 let49))
(define-fun let53 () Bool (= (mod (- let52 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let54 () Int _22)
(define-fun let55 () Int (* let43 let54))
(define-fun let56 () Bool (= (mod (- let55 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int (* let54 let26))
(define-fun let58 () Int _21)
(define-fun let59 () Int _1)
(define-fun let60 () Int (+ let59 let58 let57))
(define-fun let61 () Int (* let58 let59))
(define-fun let62 () Bool (= (mod (- let61 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let58 let26))
(define-fun let64 () Int _20)
(define-fun let65 () Int _2)
(define-fun let66 () Int (+ let65 let64 let63))
(define-fun let67 () Int (* let64 let65))
(define-fun let68 () Bool (= (mod (- let67 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let64 let26))
(define-fun let70 () Int _19)
(define-fun let71 () Int _7)
(define-fun let72 () Int (+ let71 let70 let69))
(define-fun let73 () Int (* let70 let71))
(define-fun let74 () Bool (= (mod (- let73 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let70 let26))
(define-fun let76 () Int _18)
(define-fun let77 () Int _6)
(define-fun let78 () Int (+ let77 let76 let75))
(define-fun let79 () Int (* let76 let77))
(define-fun let80 () Bool (= (mod (- let79 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let76 let26))
(define-fun let82 () Int _17)
(define-fun let83 () Int (+ let39 let82 let81))
(define-fun let84 () Int (* let82 let39))
(define-fun let85 () Bool (= (mod (- let84 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let86 () Int (* let82 let26))
(define-fun let87 () Int _16)
(define-fun let88 () Int (+ let77 let87 let86))
(define-fun let89 () Int (* let87 let77))
(define-fun let90 () Bool (= (mod (- let89 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let91 () Int (* let87 let26))
(define-fun let92 () Int _15)
(define-fun let93 () Int (+ let59 let92 let91))
(define-fun let94 () Int (* let92 let59))
(define-fun let95 () Bool (= (mod (- let94 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int _14)
(define-fun let97 () Int (* let96 let26))
(define-fun let98 () Int _8)
(define-fun let99 () Int (* let98 let26))
(define-fun let100 () Int (+ let49 let99 let97 let17))
(define-fun let101 () Int (+ let99 let17))
(define-fun let102 () Int (* let101 let49))
(define-fun let103 () Bool (= (mod (- let102 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int _12)
(define-fun let105 () Int (* let104 let49))
(define-fun let106 () Bool (= (mod (- let105 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let107 () Int _3)
(define-fun let108 () Int (* let71 let107))
(define-fun let109 () Bool (= (mod (- let108 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Int (* let29 let26))
(define-fun let111 () Int (+ let59 let99 let110 let17))
(define-fun let112 () Int (* let101 let59))
(define-fun let113 () Bool (= (mod (- let112 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let114 () Int (+ let107 let50))
(define-fun let115 () Int (* let114 let114))
(define-fun let116 () Bool (= (mod (- let115 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (* let71 let71))
(define-fun let118 () Bool (= (mod (- let117 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (* let77 let77))
(define-fun let120 () Bool (= (mod (- let119 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let39 let39))
(define-fun let122 () Bool (= (mod (- let121 let39) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let43 let43))
(define-fun let124 () Bool (= (mod (- let123 let43) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let107 let107))
(define-fun let126 () Bool (= (mod (- let125 let107) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let65 let65))
(define-fun let128 () Bool (= (mod (- let127 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let59 let59))
(define-fun let130 () Bool (= (mod (- let129 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let49 let49))
(define-fun let132 () Bool (= (mod (- let131 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Bool (and let132 let130 let128 let126 let124 let122 let120 let118 let116 let113 let109 let106 let103 let95 let90 let85 let80 let74 let68 let62 let56 let53 let48 let42 let38 let32 let25))
(define-fun let134 () Int (ite let1 let17 let20))
(define-fun let135 () Bool (= (mod (- let43 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let136 () Int (ite let9 let17 let20))
(define-fun let137 () Bool (= (mod (- let39 let136) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (ite let11 let17 let20))
(define-fun let139 () Bool (= (mod (- let77 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (ite let7 let17 let20))
(define-fun let141 () Bool (= (mod (- let71 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (ite let6 let17 let20))
(define-fun let143 () Bool (= (mod (- let49 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (ite let2 let17 let20))
(define-fun let145 () Bool (= (mod (- let107 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (ite let10 let17 let20))
(define-fun let147 () Bool (= (mod (- let65 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (ite let0 let17 let20))
(define-fun let149 () Bool (= (mod (- let59 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Bool (and let149 let147 let145 let143 let141 let139 let137 let135))
(define-fun let151 () Bool (and let150 let133))
(define-fun let152 () Bool (=> let151 let23))
(define-fun let153 () Bool (not let152))
(define-fun let59!p () (Poly Int) (PConst _1))
(define-fun let17!p () (Poly Int) (PConst 1))
(define-fun let20!p () (Poly Int) (PConst 0))
(define-fun let148!p () (Poly Int) (PAdd (PMul (PConst sel_1) let17!p) (PMul (PSub (PConst 1) (PConst sel_1)) let20!p)))
(define-fun let65!p () (Poly Int) (PConst _2))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_2) let17!p) (PMul (PSub (PConst 1) (PConst sel_2)) let20!p)))
(define-fun let107!p () (Poly Int) (PConst _3))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_3) let17!p) (PMul (PSub (PConst 1) (PConst sel_3)) let20!p)))
(define-fun let49!p () (Poly Int) (PConst _0))
(define-fun let142!p () (Poly Int) (PAdd (PMul (PConst sel_4) let17!p) (PMul (PSub (PConst 1) (PConst sel_4)) let20!p)))
(define-fun let71!p () (Poly Int) (PConst _7))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_5) let17!p) (PMul (PSub (PConst 1) (PConst sel_5)) let20!p)))
(define-fun let77!p () (Poly Int) (PConst _6))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_6) let17!p) (PMul (PSub (PConst 1) (PConst sel_6)) let20!p)))
(define-fun let39!p () (Poly Int) (PConst _5))
(define-fun let136!p () (Poly Int) (PAdd (PMul (PConst sel_7) let17!p) (PMul (PSub (PConst 1) (PConst sel_7)) let20!p)))
(define-fun let43!p () (Poly Int) (PConst _4))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_8) let17!p) (PMul (PSub (PConst 1) (PConst sel_8)) let20!p)))
(define-fun let131!p () (Poly Int) (PMul let49!p let49!p))
(define-fun let129!p () (Poly Int) (PMul let59!p let59!p))
(define-fun let127!p () (Poly Int) (PMul let65!p let65!p))
(define-fun let125!p () (Poly Int) (PMul let107!p let107!p))
(define-fun let123!p () (Poly Int) (PMul let43!p let43!p))
(define-fun let121!p () (Poly Int) (PMul let39!p let39!p))
(define-fun let119!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let117!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let26!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let50!p () (Poly Int) (PMul let43!p let26!p))
(define-fun let114!p () (Poly Int) (PAdd let107!p let50!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let114!p))
(define-fun let98!p () (Poly Int) (PConst _8))
(define-fun let99!p () (Poly Int) (PMul let98!p let26!p))
(define-fun let101!p () (Poly Int) (PAdd let99!p let17!p))
(define-fun let112!p () (Poly Int) (PMul let101!p let59!p))
(define-fun let29!p () (Poly Int) (PConst _11))
(define-fun let110!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let111!p () (Poly Int) (PAdd (PAdd (PAdd let59!p let99!p) let110!p) let17!p))
(define-fun let108!p () (Poly Int) (PMul let71!p let107!p))
(define-fun let104!p () (Poly Int) (PConst _12))
(define-fun let105!p () (Poly Int) (PMul let104!p let49!p))
(define-fun let35!p () (Poly Int) (PConst _13))
(define-fun let102!p () (Poly Int) (PMul let101!p let49!p))
(define-fun let96!p () (Poly Int) (PConst _14))
(define-fun let97!p () (Poly Int) (PMul let96!p let26!p))
(define-fun let100!p () (Poly Int) (PAdd (PAdd (PAdd let49!p let99!p) let97!p) let17!p))
(define-fun let92!p () (Poly Int) (PConst _15))
(define-fun let94!p () (Poly Int) (PMul let92!p let59!p))
(define-fun let87!p () (Poly Int) (PConst _16))
(define-fun let91!p () (Poly Int) (PMul let87!p let26!p))
(define-fun let93!p () (Poly Int) (PAdd (PAdd let59!p let92!p) let91!p))
(define-fun let89!p () (Poly Int) (PMul let87!p let77!p))
(define-fun let82!p () (Poly Int) (PConst _17))
(define-fun let86!p () (Poly Int) (PMul let82!p let26!p))
(define-fun let88!p () (Poly Int) (PAdd (PAdd let77!p let87!p) let86!p))
(define-fun let84!p () (Poly Int) (PMul let82!p let39!p))
(define-fun let76!p () (Poly Int) (PConst _18))
(define-fun let81!p () (Poly Int) (PMul let76!p let26!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd let39!p let82!p) let81!p))
(define-fun let79!p () (Poly Int) (PMul let76!p let77!p))
(define-fun let70!p () (Poly Int) (PConst _19))
(define-fun let75!p () (Poly Int) (PMul let70!p let26!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd let77!p let76!p) let75!p))
(define-fun let73!p () (Poly Int) (PMul let70!p let71!p))
(define-fun let64!p () (Poly Int) (PConst _20))
(define-fun let69!p () (Poly Int) (PMul let64!p let26!p))
(define-fun let72!p () (Poly Int) (PAdd (PAdd let71!p let70!p) let69!p))
(define-fun let67!p () (Poly Int) (PMul let64!p let65!p))
(define-fun let58!p () (Poly Int) (PConst _21))
(define-fun let63!p () (Poly Int) (PMul let58!p let26!p))
(define-fun let66!p () (Poly Int) (PAdd (PAdd let65!p let64!p) let63!p))
(define-fun let61!p () (Poly Int) (PMul let58!p let59!p))
(define-fun let54!p () (Poly Int) (PConst _22))
(define-fun let57!p () (Poly Int) (PMul let54!p let26!p))
(define-fun let60!p () (Poly Int) (PAdd (PAdd let59!p let58!p) let57!p))
(define-fun let55!p () (Poly Int) (PMul let43!p let54!p))
(define-fun let45!p () (Poly Int) (PConst _26))
(define-fun let51!p () (Poly Int) (PAdd let50!p let17!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let49!p))
(define-fun let44!p () (Poly Int) (PConst _27))
(define-fun let46!p () (Poly Int) (PAdd let45!p let44!p))
(define-fun let47!p () (Poly Int) (PMul let46!p let43!p))
(define-fun let40!p () (Poly Int) (PConst _29))
(define-fun let41!p () (Poly Int) (PMul let40!p let39!p))
(define-fun let34!p () (Poly Int) (PConst _30))
(define-fun let37!p () (Poly Int) (PMul let34!p let35!p))
(define-fun let28!p () (Poly Int) (PConst _31))
(define-fun let33!p () (Poly Int) (PMul let28!p let26!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let35!p let34!p) let33!p))
(define-fun let31!p () (Poly Int) (PMul let28!p let29!p))
(define-fun let24!p () (Poly Int) (PConst _32))
(define-fun let27!p () (Poly Int) (PMul let24!p let26!p))
(define-fun let30!p () (Poly Int) (PAdd (PAdd let29!p let28!p) let27!p))
(define-fun let16!p () (Poly Int) (PConst out))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _32 0)) ; native 2
(assert (< _32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _31 0)) ; native 4
(assert (< _31 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _11 0)) ; native 6
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _30 0)) ; native 8
(assert (< _30 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _13 0)) ; native 10
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _5 0)) ; native 12
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _29 0)) ; native 14
(assert (< _29 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _4 0)) ; native 16
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _27 0)) ; native 18
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _26 0)) ; native 20
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _0 0)) ; native 22
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _22 0)) ; native 24
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _21 0)) ; native 26
(assert (< _21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _1 0)) ; native 28
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _20 0)) ; native 30
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _2 0)) ; native 32
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _19 0)) ; native 34
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _7 0)) ; native 36
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _18 0)) ; native 38
(assert (< _18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _6 0)) ; native 40
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _17 0)) ; native 42
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _16 0)) ; native 44
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _15 0)) ; native 46
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _14 0)) ; native 48
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _8 0)) ; native 50
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _12 0)) ; native 52
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _3 0)) ; native 54
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert let149) ; native 56
(assert let147) ; native 57
(assert let145) ; native 58
(assert let143) ; native 59
(assert let141) ; native 60
(assert let139) ; native 61
(assert let137) ; native 62
(assert let135) ; native 63
(assert let132) ; native 64
(assert let130) ; native 65
(assert let128) ; native 66
(assert let126) ; native 67
(assert let124) ; native 68
(assert let122) ; native 69
(assert let120) ; native 70
(assert let118) ; native 71
(assert let116) ; native 72
(assert let113) ; native 73
(assert let109) ; native 74
(assert let106) ; native 75
(assert let103) ; native 76
(assert let95) ; native 77
(assert let90) ; native 78
(assert let85) ; native 79
(assert let80) ; native 80
(assert let74) ; native 81
(assert let68) ; native 82
(assert let62) ; native 83
(assert let56) ; native 84
(assert let53) ; native 85
(assert let48) ; native 86
(assert let42) ; native 87
(assert let38) ; native 88
(assert let32) ; native 89
(assert let25) ; native 90
(assert (not let23)) ; native 91
; selector definitions
(assert (= sel_1 (ite let0 1 0))) ; def sel_1
(assert (= sel_2 (ite let10 1 0))) ; def sel_2
(assert (= sel_3 (ite let2 1 0))) ; def sel_3
(assert (= sel_4 (ite let6 1 0))) ; def sel_4
(assert (= sel_5 (ite let7 1 0))) ; def sel_5
(assert (= sel_6 (ite let11 1 0))) ; def sel_6
(assert (= sel_7 (ite let9 1 0))) ; def sel_7
(assert (= sel_8 (ite let1 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let59!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let65!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let107!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let49!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let71!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let77!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let39!p let136!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let43!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let131!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let129!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let127!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let125!p let107!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let123!p let43!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let121!p let39!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let119!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let117!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let115!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let112!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let108!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let105!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let102!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let94!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let89!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let84!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let79!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let73!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let67!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let61!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let55!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let52!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let47!p let40!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let41!p let34!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let31!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let24!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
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
