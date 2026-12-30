; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvadd_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 12/12/12/12 disj 0/0/0/0 neg 1/0/1/0 other 22/0/22/0; selectors 20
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
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun b () (_ BitVec 10))
(declare-fun a () (_ BitVec 10))
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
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
(define-fun let0 () Int fresh_pf9_sum_bit9)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 10) b)
(define-fun let5 () (_ BitVec 10) a)
(define-fun let6 () (_ BitVec 10) (bvadd let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf8_sum_bit8)
(define-fun let12 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf7_sum_bit7)
(define-fun let17 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf6_sum_bit6)
(define-fun let22 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf5_sum_bit5)
(define-fun let27 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf4_sum_bit4)
(define-fun let32 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf3_sum_bit3)
(define-fun let37 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf2_sum_bit2)
(define-fun let42 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf1_sum_bit1)
(define-fun let47 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf0_sum_bit0)
(define-fun let52 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Bool (and let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let57 () Int 512)
(define-fun let58 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let57 let1))
(define-fun let61 () Int 256)
(define-fun let62 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let61 let1))
(define-fun let65 () Int 128)
(define-fun let66 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let67 () Bool (= let66 let3))
(define-fun let68 () Int (ite let67 let65 let1))
(define-fun let69 () Int 64)
(define-fun let70 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let71 () Bool (= let70 let3))
(define-fun let72 () Int (ite let71 let69 let1))
(define-fun let73 () Int 32)
(define-fun let74 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let75 () Bool (= let74 let3))
(define-fun let76 () Int (ite let75 let73 let1))
(define-fun let77 () Int 16)
(define-fun let78 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let77 let1))
(define-fun let81 () Int 8)
(define-fun let82 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let81 let1))
(define-fun let85 () Int 4)
(define-fun let86 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let85 let1))
(define-fun let89 () Int 2)
(define-fun let90 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let89 let1))
(define-fun let93 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let2 let1))
(define-fun let96 () Int (+ let95 let92 let88 let84 let80 let76 let72 let68 let64 let60))
(define-fun let97 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let57 let1))
(define-fun let100 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let61 let1))
(define-fun let103 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let65 let1))
(define-fun let106 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let107 () Bool (= let106 let3))
(define-fun let108 () Int (ite let107 let69 let1))
(define-fun let109 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let73 let1))
(define-fun let112 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let77 let1))
(define-fun let115 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let116 () Bool (= let115 let3))
(define-fun let117 () Int (ite let116 let81 let1))
(define-fun let118 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let85 let1))
(define-fun let121 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let122 () Bool (= let121 let3))
(define-fun let123 () Int (ite let122 let89 let1))
(define-fun let124 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let2 let1))
(define-fun let127 () Int (+ let126 let123 let120 let117 let114 let111 let108 let105 let102 let99))
(define-fun let128 () Int (+ let127 let96))
(define-fun let129 () Int 1024)
(define-fun let130 () Int fresh_pf10_sum_bit10)
(define-fun let131 () Int (* let130 let129))
(define-fun let132 () Int (* let0 let57))
(define-fun let133 () Int (* let11 let61))
(define-fun let134 () Int (* let16 let65))
(define-fun let135 () Int (* let21 let69))
(define-fun let136 () Int (* let26 let73))
(define-fun let137 () Int (* let31 let77))
(define-fun let138 () Int (* let36 let81))
(define-fun let139 () Int (* let41 let85))
(define-fun let140 () Int (* let46 let89))
(define-fun let141 () Int (+ let51 let140 let139 let138 let137 let136 let135 let134 let133 let132 let131))
(define-fun let142 () Bool (= (mod (- let141 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let130 let130))
(define-fun let144 () Bool (= (mod (- let143 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let0 let0))
(define-fun let146 () Bool (= (mod (- let145 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let11 let11))
(define-fun let148 () Bool (= (mod (- let147 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let16 let16))
(define-fun let150 () Bool (= (mod (- let149 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let21 let21))
(define-fun let152 () Bool (= (mod (- let151 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let26 let26))
(define-fun let154 () Bool (= (mod (- let153 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let31 let31))
(define-fun let156 () Bool (= (mod (- let155 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let36 let36))
(define-fun let158 () Bool (= (mod (- let157 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let41 let41))
(define-fun let160 () Bool (= (mod (- let159 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let46 let46))
(define-fun let162 () Bool (= (mod (- let161 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let51 let51))
(define-fun let164 () Bool (= (mod (- let163 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Bool (and let164 let162 let160 let158 let156 let154 let152 let150 let148 let146 let144 let142))
(define-fun let166 () Bool (=> let165 let56))
(define-fun let167 () Bool (not let166))
(define-fun let51!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let163!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let161!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let159!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let157!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let155!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let153!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let151!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let149!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let147!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let145!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let130!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let143!p () (Poly Int) (PMul let130!p let130!p))
(define-fun let89!p () (Poly Int) (PConst 2))
(define-fun let140!p () (Poly Int) (PMul let46!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 4))
(define-fun let139!p () (Poly Int) (PMul let41!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 8))
(define-fun let138!p () (Poly Int) (PMul let36!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 16))
(define-fun let137!p () (Poly Int) (PMul let31!p let77!p))
(define-fun let73!p () (Poly Int) (PConst 32))
(define-fun let136!p () (Poly Int) (PMul let26!p let73!p))
(define-fun let69!p () (Poly Int) (PConst 64))
(define-fun let135!p () (Poly Int) (PMul let21!p let69!p))
(define-fun let65!p () (Poly Int) (PConst 128))
(define-fun let134!p () (Poly Int) (PMul let16!p let65!p))
(define-fun let61!p () (Poly Int) (PConst 256))
(define-fun let133!p () (Poly Int) (PMul let11!p let61!p))
(define-fun let57!p () (Poly Int) (PConst 512))
(define-fun let132!p () (Poly Int) (PMul let0!p let57!p))
(define-fun let129!p () (Poly Int) (PConst 1024))
(define-fun let131!p () (Poly Int) (PMul let130!p let129!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let51!p let140!p) let139!p) let138!p) let137!p) let136!p) let135!p) let134!p) let133!p) let132!p) let131!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_2) let89!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_3) let85!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_4) let81!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_5) let77!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_6) let73!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_7) let69!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_8) let65!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_9) let61!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_10) let57!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let127!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let126!p let123!p) let120!p) let117!p) let114!p) let111!p) let108!p) let105!p) let102!p) let99!p))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_12) let89!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_13) let85!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_14) let81!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_15) let77!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let76!p () (Poly Int) (PAdd (PMul (PConst sel_16) let73!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let72!p () (Poly Int) (PAdd (PMul (PConst sel_17) let69!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let68!p () (Poly Int) (PAdd (PMul (PConst sel_18) let65!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let64!p () (Poly Int) (PAdd (PMul (PConst sel_19) let61!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_20) let57!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let95!p let92!p) let88!p) let84!p) let80!p) let76!p) let72!p) let68!p) let64!p) let60!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let96!p))
; native part
(assert (>= fresh_pf9_sum_bit9 0)) ; native 0
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_sum_bit8 0)) ; native 2
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf7_sum_bit7 0)) ; native 4
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf6_sum_bit6 0)) ; native 6
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf5_sum_bit5 0)) ; native 8
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_sum_bit4 0)) ; native 10
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_sum_bit3 0)) ; native 12
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_sum_bit2 0)) ; native 14
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_sum_bit1 0)) ; native 16
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf0_sum_bit0 0)) ; native 18
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf10_sum_bit10 0)) ; native 20
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert let164) ; native 22
(assert let162) ; native 23
(assert let160) ; native 24
(assert let158) ; native 25
(assert let156) ; native 26
(assert let154) ; native 27
(assert let152) ; native 28
(assert let150) ; native 29
(assert let148) ; native 30
(assert let146) ; native 31
(assert let144) ; native 32
(assert let142) ; native 33
(assert (not let56)) ; native 34
; selector definitions
(assert (= sel_1 (ite let125 1 0))) ; def sel_1
(assert (= sel_2 (ite let122 1 0))) ; def sel_2
(assert (= sel_3 (ite let119 1 0))) ; def sel_3
(assert (= sel_4 (ite let116 1 0))) ; def sel_4
(assert (= sel_5 (ite let113 1 0))) ; def sel_5
(assert (= sel_6 (ite let110 1 0))) ; def sel_6
(assert (= sel_7 (ite let107 1 0))) ; def sel_7
(assert (= sel_8 (ite let104 1 0))) ; def sel_8
(assert (= sel_9 (ite let101 1 0))) ; def sel_9
(assert (= sel_10 (ite let98 1 0))) ; def sel_10
(assert (= sel_11 (ite let94 1 0))) ; def sel_11
(assert (= sel_12 (ite let91 1 0))) ; def sel_12
(assert (= sel_13 (ite let87 1 0))) ; def sel_13
(assert (= sel_14 (ite let83 1 0))) ; def sel_14
(assert (= sel_15 (ite let79 1 0))) ; def sel_15
(assert (= sel_16 (ite let75 1 0))) ; def sel_16
(assert (= sel_17 (ite let71 1 0))) ; def sel_17
(assert (= sel_18 (ite let67 1 0))) ; def sel_18
(assert (= sel_19 (ite let63 1 0))) ; def sel_19
(assert (= sel_20 (ite let59 1 0))) ; def sel_20
; algebraic part
(assert (eqmodP1 let163!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 22
(assert (eqmodP1 let161!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 23
(assert (eqmodP1 let159!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let157!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let155!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let153!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let151!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let149!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let147!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let145!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let143!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let141!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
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
(check-sat)
(exit)
