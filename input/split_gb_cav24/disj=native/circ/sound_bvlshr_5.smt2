; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_5.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 13/13/13/13 disj 0/0/0/0 neg 1/0/1/0 other 24/0/24/0; selectors 10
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
(declare-fun fresh_pf0_shift_bit0 () Int)
(declare-fun b () (_ BitVec 5))
(declare-fun a () (_ BitVec 5))
(declare-fun fresh_pf1_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit4 () Int)
(declare-fun fresh_pf11_shift_bit11 () Int)
(declare-fun fresh_pf10_shift_bit10 () Int)
(declare-fun fresh_pf9_shift_bit9 () Int)
(declare-fun fresh_pf8_shift_bit8 () Int)
(declare-fun fresh_pf7_shift_bit7 () Int)
(declare-fun fresh_pf6_shift_bit6 () Int)
(declare-fun fresh_pf5_shift_bit5 () Int)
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
(define-fun let0 () Int fresh_pf0_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 5) b)
(define-fun let5 () (_ BitVec 5) a)
(define-fun let6 () (_ BitVec 5) (bvlshr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf1_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf2_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf3_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf4_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Bool (and let30 let25 let20 let15 let10))
(define-fun let32 () Int 16)
(define-fun let33 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let34 () Bool (= let33 let3))
(define-fun let35 () Int (ite let34 let2 let1))
(define-fun let36 () Int (* let35 let32))
(define-fun let37 () Int 8)
(define-fun let38 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let39 () Bool (= let38 let3))
(define-fun let40 () Int (ite let39 let2 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int 4)
(define-fun let43 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let44 () Bool (= let43 let3))
(define-fun let45 () Int (ite let44 let2 let1))
(define-fun let46 () Int (* let45 let42))
(define-fun let47 () Int 2)
(define-fun let48 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let2 let1))
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Int (+ let54 let51 let46 let41 let36))
(define-fun let56 () Int (- let55))
(define-fun let57 () Int (* let55 let47))
(define-fun let58 () Int (+ let57 let56))
(define-fun let59 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let60 () Bool (= let59 let3))
(define-fun let61 () Int (ite let60 let2 let1))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int (+ let62 let55))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (* let63 let42))
(define-fun let66 () Int (+ let65 let64))
(define-fun let67 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Int (* let69 let66))
(define-fun let71 () Int (+ let70 let63))
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (* let71 let32))
(define-fun let74 () Int (+ let73 let72))
(define-fun let75 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let2 let1))
(define-fun let78 () Int (* let77 let74))
(define-fun let79 () Int (+ let78 let71))
(define-fun let80 () Int (- let79))
(define-fun let81 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let2 let1))
(define-fun let84 () Int (- let83))
(define-fun let85 () Int (+ let84 let2))
(define-fun let86 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let2 let1))
(define-fun let89 () Int (- let88))
(define-fun let90 () Int (+ let89 let2))
(define-fun let91 () Int (* let90 let85))
(define-fun let92 () Int (- let91))
(define-fun let93 () Int (+ let92 let2))
(define-fun let94 () Int (* let93 let80))
(define-fun let95 () Int (+ let94 let79))
(define-fun let96 () Int 2048)
(define-fun let97 () Int fresh_pf11_shift_bit11)
(define-fun let98 () Int (* let97 let96))
(define-fun let99 () Int 1024)
(define-fun let100 () Int fresh_pf10_shift_bit10)
(define-fun let101 () Int (* let100 let99))
(define-fun let102 () Int 512)
(define-fun let103 () Int fresh_pf9_shift_bit9)
(define-fun let104 () Int (* let103 let102))
(define-fun let105 () Int 256)
(define-fun let106 () Int fresh_pf8_shift_bit8)
(define-fun let107 () Int (* let106 let105))
(define-fun let108 () Int 128)
(define-fun let109 () Int fresh_pf7_shift_bit7)
(define-fun let110 () Int (* let109 let108))
(define-fun let111 () Int 64)
(define-fun let112 () Int fresh_pf6_shift_bit6)
(define-fun let113 () Int (* let112 let111))
(define-fun let114 () Int 32)
(define-fun let115 () Int fresh_pf5_shift_bit5)
(define-fun let116 () Int (* let115 let114))
(define-fun let117 () Int (* let26 let32))
(define-fun let118 () Int (* let21 let37))
(define-fun let119 () Int (* let16 let42))
(define-fun let120 () Int (* let11 let47))
(define-fun let121 () Int (+ let0 let120 let119 let118 let117 let116 let113 let110 let107 let104 let101 let98))
(define-fun let122 () Bool (= (mod (- let121 let95) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let97 let97))
(define-fun let124 () Bool (= (mod (- let123 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (* let100 let100))
(define-fun let126 () Bool (= (mod (- let125 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (* let103 let103))
(define-fun let128 () Bool (= (mod (- let127 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (* let106 let106))
(define-fun let130 () Bool (= (mod (- let129 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Int (* let109 let109))
(define-fun let132 () Bool (= (mod (- let131 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let112 let112))
(define-fun let134 () Bool (= (mod (- let133 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let135 () Int (* let115 let115))
(define-fun let136 () Bool (= (mod (- let135 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let137 () Int (* let26 let26))
(define-fun let138 () Bool (= (mod (- let137 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let21 let21))
(define-fun let140 () Bool (= (mod (- let139 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let16 let16))
(define-fun let142 () Bool (= (mod (- let141 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let11 let11))
(define-fun let144 () Bool (= (mod (- let143 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let0 let0))
(define-fun let146 () Bool (= (mod (- let145 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Bool (and let146 let144 let142 let140 let138 let136 let134 let132 let130 let128 let126 let124 let122))
(define-fun let148 () Bool (=> let147 let31))
(define-fun let149 () Bool (not let148))
(define-fun let0!p () (Poly Int) (PConst fresh_pf0_shift_bit0))
(define-fun let145!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf1_shift_bit1))
(define-fun let143!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf2_shift_bit2))
(define-fun let141!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf3_shift_bit3))
(define-fun let139!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf4_shift_bit4))
(define-fun let137!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf5_shift_bit5))
(define-fun let135!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf6_shift_bit6))
(define-fun let133!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf7_shift_bit7))
(define-fun let131!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf8_shift_bit8))
(define-fun let129!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let103!p () (Poly Int) (PConst fresh_pf9_shift_bit9))
(define-fun let127!p () (Poly Int) (PMul let103!p let103!p))
(define-fun let100!p () (Poly Int) (PConst fresh_pf10_shift_bit10))
(define-fun let125!p () (Poly Int) (PMul let100!p let100!p))
(define-fun let97!p () (Poly Int) (PConst fresh_pf11_shift_bit11))
(define-fun let123!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let47!p () (Poly Int) (PConst 2))
(define-fun let120!p () (Poly Int) (PMul let11!p let47!p))
(define-fun let42!p () (Poly Int) (PConst 4))
(define-fun let119!p () (Poly Int) (PMul let16!p let42!p))
(define-fun let37!p () (Poly Int) (PConst 8))
(define-fun let118!p () (Poly Int) (PMul let21!p let37!p))
(define-fun let32!p () (Poly Int) (PConst 16))
(define-fun let117!p () (Poly Int) (PMul let26!p let32!p))
(define-fun let114!p () (Poly Int) (PConst 32))
(define-fun let116!p () (Poly Int) (PMul let115!p let114!p))
(define-fun let111!p () (Poly Int) (PConst 64))
(define-fun let113!p () (Poly Int) (PMul let112!p let111!p))
(define-fun let108!p () (Poly Int) (PConst 128))
(define-fun let110!p () (Poly Int) (PMul let109!p let108!p))
(define-fun let105!p () (Poly Int) (PConst 256))
(define-fun let107!p () (Poly Int) (PMul let106!p let105!p))
(define-fun let102!p () (Poly Int) (PConst 512))
(define-fun let104!p () (Poly Int) (PMul let103!p let102!p))
(define-fun let99!p () (Poly Int) (PConst 1024))
(define-fun let101!p () (Poly Int) (PMul let100!p let99!p))
(define-fun let96!p () (Poly Int) (PConst 2048))
(define-fun let98!p () (Poly Int) (PMul let97!p let96!p))
(define-fun let121!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let120!p) let119!p) let118!p) let117!p) let116!p) let113!p) let110!p) let107!p) let104!p) let101!p) let98!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let89!p () (Poly Int) (PNeg let88!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let2!p))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let84!p () (Poly Int) (PNeg let83!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let2!p))
(define-fun let91!p () (Poly Int) (PMul let90!p let85!p))
(define-fun let92!p () (Poly Int) (PNeg let91!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let2!p))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let69!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let46!p () (Poly Int) (PMul let45!p let42!p))
(define-fun let40!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let36!p () (Poly Int) (PMul let35!p let32!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let54!p let51!p) let46!p) let41!p) let36!p))
(define-fun let57!p () (Poly Int) (PMul let55!p let47!p))
(define-fun let56!p () (Poly Int) (PNeg let55!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let56!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let55!p))
(define-fun let65!p () (Poly Int) (PMul let63!p let42!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let66!p () (Poly Int) (PAdd let65!p let64!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let66!p))
(define-fun let71!p () (Poly Int) (PAdd let70!p let63!p))
(define-fun let73!p () (Poly Int) (PMul let71!p let32!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let74!p () (Poly Int) (PAdd let73!p let72!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let74!p))
(define-fun let79!p () (Poly Int) (PAdd let78!p let71!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let80!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let79!p))
; native part
(assert (>= fresh_pf0_shift_bit0 0)) ; native 0
(assert (< fresh_pf0_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf1_shift_bit1 0)) ; native 2
(assert (< fresh_pf1_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf2_shift_bit2 0)) ; native 4
(assert (< fresh_pf2_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf3_shift_bit3 0)) ; native 6
(assert (< fresh_pf3_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf4_shift_bit4 0)) ; native 8
(assert (< fresh_pf4_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf11_shift_bit11 0)) ; native 10
(assert (< fresh_pf11_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf10_shift_bit10 0)) ; native 12
(assert (< fresh_pf10_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_shift_bit9 0)) ; native 14
(assert (< fresh_pf9_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf8_shift_bit8 0)) ; native 16
(assert (< fresh_pf8_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf7_shift_bit7 0)) ; native 18
(assert (< fresh_pf7_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf6_shift_bit6 0)) ; native 20
(assert (< fresh_pf6_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf5_shift_bit5 0)) ; native 22
(assert (< fresh_pf5_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let146) ; native 24
(assert let144) ; native 25
(assert let142) ; native 26
(assert let140) ; native 27
(assert let138) ; native 28
(assert let136) ; native 29
(assert let134) ; native 30
(assert let132) ; native 31
(assert let130) ; native 32
(assert let128) ; native 33
(assert let126) ; native 34
(assert let124) ; native 35
(assert let122) ; native 36
(assert (not let31)) ; native 37
; selector definitions
(assert (= sel_1 (ite let87 1 0))) ; def sel_1
(assert (= sel_2 (ite let82 1 0))) ; def sel_2
(assert (= sel_3 (ite let76 1 0))) ; def sel_3
(assert (= sel_4 (ite let68 1 0))) ; def sel_4
(assert (= sel_5 (ite let60 1 0))) ; def sel_5
(assert (= sel_6 (ite let53 1 0))) ; def sel_6
(assert (= sel_7 (ite let49 1 0))) ; def sel_7
(assert (= sel_8 (ite let44 1 0))) ; def sel_8
(assert (= sel_9 (ite let39 1 0))) ; def sel_9
(assert (= sel_10 (ite let34 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let145!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let143!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let141!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let139!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let137!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let135!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let133!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let131!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let129!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let127!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let125!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let123!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let121!p let95!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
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
(check-sat)
(exit)
