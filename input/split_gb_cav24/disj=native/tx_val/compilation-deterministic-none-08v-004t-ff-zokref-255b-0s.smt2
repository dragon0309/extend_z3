; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-deterministic-none-08v-004t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 44/44/44/44 disj 0/0/0/0 neg 1/1/1/1 other 72/0/72/0; selectors 0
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
(declare-fun out_alt () Int)
(declare-fun _17_alt () Int)
(declare-fun _16_alt () Int)
(declare-fun _13_alt () Int)
(declare-fun _15_alt () Int)
(declare-fun _3_alt () Int)
(declare-fun _6_alt () Int)
(declare-fun _4_alt () Int)
(declare-fun _12_alt () Int)
(declare-fun _0_alt () Int)
(declare-fun _11_alt () Int)
(declare-fun _7_alt () Int)
(declare-fun _10_alt () Int)
(declare-fun _2_alt () Int)
(declare-fun _9_alt () Int)
(declare-fun _5_alt () Int)
(declare-fun _8_alt () Int)
(declare-fun _1_alt () Int)
(declare-fun out () Int)
(declare-fun _17 () Int)
(declare-fun _16 () Int)
(declare-fun _13 () Int)
(declare-fun _15 () Int)
(declare-fun _3 () Int)
(declare-fun _6 () Int)
(declare-fun _4 () Int)
(declare-fun _12 () Int)
(declare-fun _0 () Int)
(declare-fun _11 () Int)
(declare-fun _7 () Int)
(declare-fun _10 () Int)
(declare-fun _2 () Int)
(declare-fun _9 () Int)
(declare-fun _5 () Int)
(declare-fun _8 () Int)
(declare-fun _1 () Int)
(define-fun let0 () Int out_alt)
(define-fun let1 () Int _17_alt)
(define-fun let2 () Bool (= (mod (- let1 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let3 () Int 1)
(define-fun let4 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let5 () Int (* let1 let4))
(define-fun let6 () Int _16_alt)
(define-fun let7 () Int _13_alt)
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (+ let8 let6 let5 let3))
(define-fun let10 () Int (+ let8 let3))
(define-fun let11 () Int (* let6 let10))
(define-fun let12 () Bool (= (mod (- let11 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let13 () Int (* let6 let4))
(define-fun let14 () Int _15_alt)
(define-fun let15 () Int _3_alt)
(define-fun let16 () Int (+ let15 let14 let13))
(define-fun let17 () Int (* let15 let14))
(define-fun let18 () Bool (= (mod (- let17 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let19 () Int (* let14 let4))
(define-fun let20 () Int _6_alt)
(define-fun let21 () Int (* let20 let4))
(define-fun let22 () Int _4_alt)
(define-fun let23 () Int (+ let22 let21 let19 let3))
(define-fun let24 () Int (+ let21 let3))
(define-fun let25 () Int (* let24 let22))
(define-fun let26 () Bool (= (mod (- let25 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let27 () Int _12_alt)
(define-fun let28 () Int _0_alt)
(define-fun let29 () Int (* let28 let4))
(define-fun let30 () Int (+ let29 let27))
(define-fun let31 () Int (* let30 let30))
(define-fun let32 () Bool (= (mod (- let31 let7) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let33 () Int (* let27 let4))
(define-fun let34 () Int _11_alt)
(define-fun let35 () Int _7_alt)
(define-fun let36 () Int (+ let35 let34 let33))
(define-fun let37 () Int (* let34 let35))
(define-fun let38 () Bool (= (mod (- let37 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let39 () Int (* let34 let4))
(define-fun let40 () Int _10_alt)
(define-fun let41 () Int _2_alt)
(define-fun let42 () Int (+ let41 let40 let39))
(define-fun let43 () Int (* let40 let41))
(define-fun let44 () Bool (= (mod (- let43 let42) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let45 () Int (* let40 let4))
(define-fun let46 () Int _9_alt)
(define-fun let47 () Int _5_alt)
(define-fun let48 () Int (+ let47 let46 let45))
(define-fun let49 () Int (* let46 let47))
(define-fun let50 () Bool (= (mod (- let49 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int (* let46 let4))
(define-fun let52 () Int _8_alt)
(define-fun let53 () Int (+ let22 let52 let51))
(define-fun let54 () Int (* let52 let22))
(define-fun let55 () Bool (= (mod (- let54 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int (* let52 let4))
(define-fun let57 () Int _1_alt)
(define-fun let58 () Int (+ let57 let41 let56))
(define-fun let59 () Int (* let41 let57))
(define-fun let60 () Bool (= (mod (- let59 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int (* let35 let35))
(define-fun let62 () Bool (= (mod (- let61 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let63 () Int (* let20 let20))
(define-fun let64 () Bool (= (mod (- let63 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let65 () Int (* let47 let47))
(define-fun let66 () Bool (= (mod (- let65 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let67 () Int (* let22 let22))
(define-fun let68 () Bool (= (mod (- let67 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let69 () Int (* let15 let15))
(define-fun let70 () Bool (= (mod (- let69 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int (* let41 let41))
(define-fun let72 () Bool (= (mod (- let71 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let73 () Int (* let57 let57))
(define-fun let74 () Bool (= (mod (- let73 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let75 () Int (* let28 let28))
(define-fun let76 () Bool (= (mod (- let75 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Bool (and let76 let74 let72 let70 let68 let66 let64 let62 let60 let55 let50 let44 let38 let32 let26 let18 let12 let2))
(define-fun let78 () Int out)
(define-fun let79 () Int _17)
(define-fun let80 () Bool (= (mod (- let79 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Int (* let79 let4))
(define-fun let82 () Int _16)
(define-fun let83 () Int _13)
(define-fun let84 () Int (* let83 let4))
(define-fun let85 () Int (+ let84 let82 let81 let3))
(define-fun let86 () Int (+ let84 let3))
(define-fun let87 () Int (* let82 let86))
(define-fun let88 () Bool (= (mod (- let87 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let89 () Int (* let82 let4))
(define-fun let90 () Int _15)
(define-fun let91 () Int _3)
(define-fun let92 () Int (+ let91 let90 let89))
(define-fun let93 () Int (* let91 let90))
(define-fun let94 () Bool (= (mod (- let93 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let95 () Int (* let90 let4))
(define-fun let96 () Int _6)
(define-fun let97 () Int (* let96 let4))
(define-fun let98 () Int _4)
(define-fun let99 () Int (+ let98 let97 let95 let3))
(define-fun let100 () Int (+ let97 let3))
(define-fun let101 () Int (* let100 let98))
(define-fun let102 () Bool (= (mod (- let101 let99) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let103 () Int _12)
(define-fun let104 () Int _0)
(define-fun let105 () Int (* let104 let4))
(define-fun let106 () Int (+ let105 let103))
(define-fun let107 () Int (* let106 let106))
(define-fun let108 () Bool (= (mod (- let107 let83) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let103 let4))
(define-fun let110 () Int _11)
(define-fun let111 () Int _7)
(define-fun let112 () Int (+ let111 let110 let109))
(define-fun let113 () Int (* let110 let111))
(define-fun let114 () Bool (= (mod (- let113 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (* let110 let4))
(define-fun let116 () Int _10)
(define-fun let117 () Int _2)
(define-fun let118 () Int (+ let117 let116 let115))
(define-fun let119 () Int (* let116 let117))
(define-fun let120 () Bool (= (mod (- let119 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (* let116 let4))
(define-fun let122 () Int _9)
(define-fun let123 () Int _5)
(define-fun let124 () Int (+ let123 let122 let121))
(define-fun let125 () Int (* let122 let123))
(define-fun let126 () Bool (= (mod (- let125 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let122 let4))
(define-fun let128 () Int _8)
(define-fun let129 () Int (+ let98 let128 let127))
(define-fun let130 () Int (* let128 let98))
(define-fun let131 () Bool (= (mod (- let130 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let132 () Int (* let128 let4))
(define-fun let133 () Int _1)
(define-fun let134 () Int (+ let133 let117 let132))
(define-fun let135 () Int (* let117 let133))
(define-fun let136 () Bool (= (mod (- let135 let134) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let111 let111))
(define-fun let138 () Bool (= (mod (- let137 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let96 let96))
(define-fun let140 () Bool (= (mod (- let139 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let123 let123))
(define-fun let142 () Bool (= (mod (- let141 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let98 let98))
(define-fun let144 () Bool (= (mod (- let143 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let91 let91))
(define-fun let146 () Bool (= (mod (- let145 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let117 let117))
(define-fun let148 () Bool (= (mod (- let147 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let133 let133))
(define-fun let150 () Bool (= (mod (- let149 let133) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let104 let104))
(define-fun let152 () Bool (= (mod (- let151 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Bool (and let152 let150 let148 let146 let144 let142 let140 let138 let136 let131 let126 let120 let114 let108 let102 let94 let88 let80))
(define-fun let154 () Bool (= (mod (- let78 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Bool (not let154))
(define-fun let156 () Bool (= (mod (- let117 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Bool (= (mod (- let133 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Bool (= (mod (- let98 let22) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Bool (= (mod (- let96 let20) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Bool (= (mod (- let111 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Bool (= (mod (- let91 let15) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Bool (= (mod (- let104 let28) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Bool (= (mod (- let123 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Bool (and let163 let162 let161 let160 let159 let158 let157 let156))
(define-fun let165 () Bool (and let164 let155 let153 let77))
(define-fun let123!p () (Poly Int) (PConst _5))
(define-fun let47!p () (Poly Int) (PConst _5_alt))
(define-fun let104!p () (Poly Int) (PConst _0))
(define-fun let28!p () (Poly Int) (PConst _0_alt))
(define-fun let91!p () (Poly Int) (PConst _3))
(define-fun let15!p () (Poly Int) (PConst _3_alt))
(define-fun let111!p () (Poly Int) (PConst _7))
(define-fun let35!p () (Poly Int) (PConst _7_alt))
(define-fun let96!p () (Poly Int) (PConst _6))
(define-fun let20!p () (Poly Int) (PConst _6_alt))
(define-fun let98!p () (Poly Int) (PConst _4))
(define-fun let22!p () (Poly Int) (PConst _4_alt))
(define-fun let133!p () (Poly Int) (PConst _1))
(define-fun let57!p () (Poly Int) (PConst _1_alt))
(define-fun let117!p () (Poly Int) (PConst _2))
(define-fun let41!p () (Poly Int) (PConst _2_alt))
(define-fun let78!p () (Poly Int) (PConst out))
(define-fun let0!p () (Poly Int) (PConst out_alt))
(define-fun let151!p () (Poly Int) (PMul let104!p let104!p))
(define-fun let149!p () (Poly Int) (PMul let133!p let133!p))
(define-fun let147!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let145!p () (Poly Int) (PMul let91!p let91!p))
(define-fun let143!p () (Poly Int) (PMul let98!p let98!p))
(define-fun let141!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let139!p () (Poly Int) (PMul let96!p let96!p))
(define-fun let137!p () (Poly Int) (PMul let111!p let111!p))
(define-fun let135!p () (Poly Int) (PMul let117!p let133!p))
(define-fun let128!p () (Poly Int) (PConst _8))
(define-fun let4!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let132!p () (Poly Int) (PMul let128!p let4!p))
(define-fun let134!p () (Poly Int) (PAdd (PAdd let133!p let117!p) let132!p))
(define-fun let130!p () (Poly Int) (PMul let128!p let98!p))
(define-fun let122!p () (Poly Int) (PConst _9))
(define-fun let127!p () (Poly Int) (PMul let122!p let4!p))
(define-fun let129!p () (Poly Int) (PAdd (PAdd let98!p let128!p) let127!p))
(define-fun let125!p () (Poly Int) (PMul let122!p let123!p))
(define-fun let116!p () (Poly Int) (PConst _10))
(define-fun let121!p () (Poly Int) (PMul let116!p let4!p))
(define-fun let124!p () (Poly Int) (PAdd (PAdd let123!p let122!p) let121!p))
(define-fun let119!p () (Poly Int) (PMul let116!p let117!p))
(define-fun let110!p () (Poly Int) (PConst _11))
(define-fun let115!p () (Poly Int) (PMul let110!p let4!p))
(define-fun let118!p () (Poly Int) (PAdd (PAdd let117!p let116!p) let115!p))
(define-fun let113!p () (Poly Int) (PMul let110!p let111!p))
(define-fun let103!p () (Poly Int) (PConst _12))
(define-fun let109!p () (Poly Int) (PMul let103!p let4!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd let111!p let110!p) let109!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let4!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let103!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let83!p () (Poly Int) (PConst _13))
(define-fun let97!p () (Poly Int) (PMul let96!p let4!p))
(define-fun let3!p () (Poly Int) (PConst 1))
(define-fun let100!p () (Poly Int) (PAdd let97!p let3!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let98!p))
(define-fun let90!p () (Poly Int) (PConst _15))
(define-fun let95!p () (Poly Int) (PMul let90!p let4!p))
(define-fun let99!p () (Poly Int) (PAdd (PAdd (PAdd let98!p let97!p) let95!p) let3!p))
(define-fun let93!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let82!p () (Poly Int) (PConst _16))
(define-fun let89!p () (Poly Int) (PMul let82!p let4!p))
(define-fun let92!p () (Poly Int) (PAdd (PAdd let91!p let90!p) let89!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let4!p))
(define-fun let86!p () (Poly Int) (PAdd let84!p let3!p))
(define-fun let87!p () (Poly Int) (PMul let82!p let86!p))
(define-fun let79!p () (Poly Int) (PConst _17))
(define-fun let81!p () (Poly Int) (PMul let79!p let4!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd let84!p let82!p) let81!p) let3!p))
(define-fun let75!p () (Poly Int) (PMul let28!p let28!p))
(define-fun let73!p () (Poly Int) (PMul let57!p let57!p))
(define-fun let71!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let69!p () (Poly Int) (PMul let15!p let15!p))
(define-fun let67!p () (Poly Int) (PMul let22!p let22!p))
(define-fun let65!p () (Poly Int) (PMul let47!p let47!p))
(define-fun let63!p () (Poly Int) (PMul let20!p let20!p))
(define-fun let61!p () (Poly Int) (PMul let35!p let35!p))
(define-fun let59!p () (Poly Int) (PMul let41!p let57!p))
(define-fun let52!p () (Poly Int) (PConst _8_alt))
(define-fun let56!p () (Poly Int) (PMul let52!p let4!p))
(define-fun let58!p () (Poly Int) (PAdd (PAdd let57!p let41!p) let56!p))
(define-fun let54!p () (Poly Int) (PMul let52!p let22!p))
(define-fun let46!p () (Poly Int) (PConst _9_alt))
(define-fun let51!p () (Poly Int) (PMul let46!p let4!p))
(define-fun let53!p () (Poly Int) (PAdd (PAdd let22!p let52!p) let51!p))
(define-fun let49!p () (Poly Int) (PMul let46!p let47!p))
(define-fun let40!p () (Poly Int) (PConst _10_alt))
(define-fun let45!p () (Poly Int) (PMul let40!p let4!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let47!p let46!p) let45!p))
(define-fun let43!p () (Poly Int) (PMul let40!p let41!p))
(define-fun let34!p () (Poly Int) (PConst _11_alt))
(define-fun let39!p () (Poly Int) (PMul let34!p let4!p))
(define-fun let42!p () (Poly Int) (PAdd (PAdd let41!p let40!p) let39!p))
(define-fun let37!p () (Poly Int) (PMul let34!p let35!p))
(define-fun let27!p () (Poly Int) (PConst _12_alt))
(define-fun let33!p () (Poly Int) (PMul let27!p let4!p))
(define-fun let36!p () (Poly Int) (PAdd (PAdd let35!p let34!p) let33!p))
(define-fun let29!p () (Poly Int) (PMul let28!p let4!p))
(define-fun let30!p () (Poly Int) (PAdd let29!p let27!p))
(define-fun let31!p () (Poly Int) (PMul let30!p let30!p))
(define-fun let7!p () (Poly Int) (PConst _13_alt))
(define-fun let21!p () (Poly Int) (PMul let20!p let4!p))
(define-fun let24!p () (Poly Int) (PAdd let21!p let3!p))
(define-fun let25!p () (Poly Int) (PMul let24!p let22!p))
(define-fun let14!p () (Poly Int) (PConst _15_alt))
(define-fun let19!p () (Poly Int) (PMul let14!p let4!p))
(define-fun let23!p () (Poly Int) (PAdd (PAdd (PAdd let22!p let21!p) let19!p) let3!p))
(define-fun let17!p () (Poly Int) (PMul let15!p let14!p))
(define-fun let6!p () (Poly Int) (PConst _16_alt))
(define-fun let13!p () (Poly Int) (PMul let6!p let4!p))
(define-fun let16!p () (Poly Int) (PAdd (PAdd let15!p let14!p) let13!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let10!p () (Poly Int) (PAdd let8!p let3!p))
(define-fun let11!p () (Poly Int) (PMul let6!p let10!p))
(define-fun let1!p () (Poly Int) (PConst _17_alt))
(define-fun let5!p () (Poly Int) (PMul let1!p let4!p))
(define-fun let9!p () (Poly Int) (PAdd (PAdd (PAdd let8!p let6!p) let5!p) let3!p))
; native part
(assert (>= out_alt 0)) ; native 0
(assert (< out_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _17_alt 0)) ; native 2
(assert (< _17_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _16_alt 0)) ; native 4
(assert (< _16_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _13_alt 0)) ; native 6
(assert (< _13_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _15_alt 0)) ; native 8
(assert (< _15_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _3_alt 0)) ; native 10
(assert (< _3_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _6_alt 0)) ; native 12
(assert (< _6_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _4_alt 0)) ; native 14
(assert (< _4_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _12_alt 0)) ; native 16
(assert (< _12_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _0_alt 0)) ; native 18
(assert (< _0_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _11_alt 0)) ; native 20
(assert (< _11_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _7_alt 0)) ; native 22
(assert (< _7_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _10_alt 0)) ; native 24
(assert (< _10_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _2_alt 0)) ; native 26
(assert (< _2_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _9_alt 0)) ; native 28
(assert (< _9_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _5_alt 0)) ; native 30
(assert (< _5_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _8_alt 0)) ; native 32
(assert (< _8_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _1_alt 0)) ; native 34
(assert (< _1_alt 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= out 0)) ; native 36
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _17 0)) ; native 38
(assert (< _17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _16 0)) ; native 40
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _13 0)) ; native 42
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _15 0)) ; native 44
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _3 0)) ; native 46
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _6 0)) ; native 48
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _4 0)) ; native 50
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _12 0)) ; native 52
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _0 0)) ; native 54
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _11 0)) ; native 56
(assert (< _11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _7 0)) ; native 58
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _10 0)) ; native 60
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _2 0)) ; native 62
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= _9 0)) ; native 64
(assert (< _9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= _5 0)) ; native 66
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= _8 0)) ; native 68
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= _1 0)) ; native 70
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert let163) ; native 72
(assert let162) ; native 73
(assert let161) ; native 74
(assert let160) ; native 75
(assert let159) ; native 76
(assert let158) ; native 77
(assert let157) ; native 78
(assert let156) ; native 79
(assert let155) ; native 80
(assert let152) ; native 81
(assert let150) ; native 82
(assert let148) ; native 83
(assert let146) ; native 84
(assert let144) ; native 85
(assert let142) ; native 86
(assert let140) ; native 87
(assert let138) ; native 88
(assert let136) ; native 89
(assert let131) ; native 90
(assert let126) ; native 91
(assert let120) ; native 92
(assert let114) ; native 93
(assert let108) ; native 94
(assert let102) ; native 95
(assert let94) ; native 96
(assert let88) ; native 97
(assert let80) ; native 98
(assert let76) ; native 99
(assert let74) ; native 100
(assert let72) ; native 101
(assert let70) ; native 102
(assert let68) ; native 103
(assert let66) ; native 104
(assert let64) ; native 105
(assert let62) ; native 106
(assert let60) ; native 107
(assert let55) ; native 108
(assert let50) ; native 109
(assert let44) ; native 110
(assert let38) ; native 111
(assert let32) ; native 112
(assert let26) ; native 113
(assert let18) ; native 114
(assert let12) ; native 115
(assert let2) ; native 116
; algebraic part
(assert (eqmodP1 let123!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let104!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let91!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let111!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let96!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let98!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let133!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let117!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (not (eqmodP1 let78!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 80
(assert (eqmodP1 let151!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let149!p let133!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let147!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let145!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let143!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let141!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let139!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let137!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let135!p let134!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let130!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let125!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let119!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let113!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let107!p let83!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let101!p let99!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let93!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let87!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let79!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let75!p let28!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let73!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let71!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let69!p let15!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let67!p let22!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let65!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let63!p let20!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let61!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let59!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let54!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let49!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let43!p let42!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let37!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let31!p let7!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let25!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let17!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let11!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let1!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(check-sat)
(exit)
