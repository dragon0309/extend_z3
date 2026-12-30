; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvshl_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/0/1/0 other 34/0/34/0; selectors 16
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
(declare-fun fresh_pf9_shift_bit7 () Int)
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf16_shift_bit14 () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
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
(define-fun let0 () Int fresh_pf9_shift_bit7)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 8) b)
(define-fun let5 () (_ BitVec 8) a)
(define-fun let6 () (_ BitVec 8) (bvshl let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf8_shift_bit6)
(define-fun let12 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf7_shift_bit5)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf6_shift_bit4)
(define-fun let22 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf5_shift_bit3)
(define-fun let27 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf4_shift_bit2)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf3_shift_bit1)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf2_shift_bit0)
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let47 () Int 128)
(define-fun let48 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let47 let1))
(define-fun let51 () Int 64)
(define-fun let52 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let51 let1))
(define-fun let55 () Int 32)
(define-fun let56 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let57 () Bool (= let56 let3))
(define-fun let58 () Int (ite let57 let55 let1))
(define-fun let59 () Int 16)
(define-fun let60 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let59 let1))
(define-fun let63 () Int 8)
(define-fun let64 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let63 let1))
(define-fun let67 () Int 4)
(define-fun let68 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let67 let1))
(define-fun let71 () Int 2)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let71 let1))
(define-fun let75 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let2 let1))
(define-fun let78 () Int (+ let77 let74 let70 let66 let62 let58 let54 let50))
(define-fun let79 () Int (- let78))
(define-fun let80 () Int (* let78 let71))
(define-fun let81 () Int (+ let80 let79))
(define-fun let82 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (+ let85 let78))
(define-fun let87 () Int (- let86))
(define-fun let88 () Int (* let86 let67))
(define-fun let89 () Int (+ let88 let87))
(define-fun let90 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let2 let1))
(define-fun let93 () Int (* let92 let89))
(define-fun let94 () Int (+ let93 let86))
(define-fun let95 () Int (- let94))
(define-fun let96 () Int (* let94 let59))
(define-fun let97 () Int (+ let96 let95))
(define-fun let98 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let2 let1))
(define-fun let101 () Int (* let100 let97))
(define-fun let102 () Int (+ let101 let94))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int fresh_pf1_is_zero)
(define-fun let105 () Int (- let104))
(define-fun let106 () Int (+ let105 let2))
(define-fun let107 () Int (* let106 let103))
(define-fun let108 () Int (+ let107 let102))
(define-fun let109 () Int 16384)
(define-fun let110 () Int fresh_pf16_shift_bit14)
(define-fun let111 () Int (* let110 let109))
(define-fun let112 () Int 8192)
(define-fun let113 () Int fresh_pf15_shift_bit13)
(define-fun let114 () Int (* let113 let112))
(define-fun let115 () Int 4096)
(define-fun let116 () Int fresh_pf14_shift_bit12)
(define-fun let117 () Int (* let116 let115))
(define-fun let118 () Int 2048)
(define-fun let119 () Int fresh_pf13_shift_bit11)
(define-fun let120 () Int (* let119 let118))
(define-fun let121 () Int 1024)
(define-fun let122 () Int fresh_pf12_shift_bit10)
(define-fun let123 () Int (* let122 let121))
(define-fun let124 () Int 512)
(define-fun let125 () Int fresh_pf11_shift_bit9)
(define-fun let126 () Int (* let125 let124))
(define-fun let127 () Int 256)
(define-fun let128 () Int fresh_pf10_shift_bit8)
(define-fun let129 () Int (* let128 let127))
(define-fun let130 () Int (* let0 let47))
(define-fun let131 () Int (* let11 let51))
(define-fun let132 () Int (* let16 let55))
(define-fun let133 () Int (* let21 let59))
(define-fun let134 () Int (* let26 let63))
(define-fun let135 () Int (* let31 let67))
(define-fun let136 () Int (* let36 let71))
(define-fun let137 () Int (+ let41 let136 let135 let134 let133 let132 let131 let130 let129 let126 let123 let120 let117 let114 let111))
(define-fun let138 () Bool (= (mod (- let137 let108) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let139 () Int (* let110 let110))
(define-fun let140 () Bool (= (mod (- let139 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let141 () Int (* let113 let113))
(define-fun let142 () Bool (= (mod (- let141 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let143 () Int (* let116 let116))
(define-fun let144 () Bool (= (mod (- let143 let116) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let145 () Int (* let119 let119))
(define-fun let146 () Bool (= (mod (- let145 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let147 () Int (* let122 let122))
(define-fun let148 () Bool (= (mod (- let147 let122) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let125 let125))
(define-fun let150 () Bool (= (mod (- let149 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let151 () Int (* let128 let128))
(define-fun let152 () Bool (= (mod (- let151 let128) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let0 let0))
(define-fun let154 () Bool (= (mod (- let153 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let11 let11))
(define-fun let156 () Bool (= (mod (- let155 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let16 let16))
(define-fun let158 () Bool (= (mod (- let157 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let21 let21))
(define-fun let160 () Bool (= (mod (- let159 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let26 let26))
(define-fun let162 () Bool (= (mod (- let161 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let31 let31))
(define-fun let164 () Bool (= (mod (- let163 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let36 let36))
(define-fun let166 () Bool (= (mod (- let165 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let41 let41))
(define-fun let168 () Bool (= (mod (- let167 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let2 let1))
(define-fun let172 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let2 let1))
(define-fun let175 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let176 () Bool (= let175 let3))
(define-fun let177 () Int (ite let176 let2 let1))
(define-fun let178 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let179 () Bool (= let178 let3))
(define-fun let180 () Int (ite let179 let2 let1))
(define-fun let181 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let182 () Bool (= let181 let3))
(define-fun let183 () Int (ite let182 let2 let1))
(define-fun let184 () Int (+ let183 let180 let177 let174 let171))
(define-fun let185 () Int (* let104 let184))
(define-fun let186 () Bool (= (mod (- let185 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Int fresh_pf0_is_zero_inv)
(define-fun let188 () Int (* let187 let184))
(define-fun let189 () Bool (= (mod (- let188 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Bool (and let189 let186 let168 let166 let164 let162 let160 let158 let156 let154 let152 let150 let148 let146 let144 let142 let140 let138))
(define-fun let191 () Bool (=> let190 let46))
(define-fun let192 () Bool (not let191))
(define-fun let187!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let183!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let180!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let184!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let183!p let180!p) let177!p) let174!p) let171!p))
(define-fun let188!p () (Poly Int) (PMul let187!p let184!p))
(define-fun let104!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let105!p () (Poly Int) (PNeg let104!p))
(define-fun let106!p () (Poly Int) (PAdd let105!p let2!p))
(define-fun let185!p () (Poly Int) (PMul let104!p let184!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let167!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let165!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let163!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let161!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let159!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let157!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let155!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let153!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let128!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let151!p () (Poly Int) (PMul let128!p let128!p))
(define-fun let125!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let149!p () (Poly Int) (PMul let125!p let125!p))
(define-fun let122!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let147!p () (Poly Int) (PMul let122!p let122!p))
(define-fun let119!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let145!p () (Poly Int) (PMul let119!p let119!p))
(define-fun let116!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let143!p () (Poly Int) (PMul let116!p let116!p))
(define-fun let113!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let141!p () (Poly Int) (PMul let113!p let113!p))
(define-fun let110!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let139!p () (Poly Int) (PMul let110!p let110!p))
(define-fun let71!p () (Poly Int) (PConst 2))
(define-fun let136!p () (Poly Int) (PMul let36!p let71!p))
(define-fun let67!p () (Poly Int) (PConst 4))
(define-fun let135!p () (Poly Int) (PMul let31!p let67!p))
(define-fun let63!p () (Poly Int) (PConst 8))
(define-fun let134!p () (Poly Int) (PMul let26!p let63!p))
(define-fun let59!p () (Poly Int) (PConst 16))
(define-fun let133!p () (Poly Int) (PMul let21!p let59!p))
(define-fun let55!p () (Poly Int) (PConst 32))
(define-fun let132!p () (Poly Int) (PMul let16!p let55!p))
(define-fun let51!p () (Poly Int) (PConst 64))
(define-fun let131!p () (Poly Int) (PMul let11!p let51!p))
(define-fun let47!p () (Poly Int) (PConst 128))
(define-fun let130!p () (Poly Int) (PMul let0!p let47!p))
(define-fun let127!p () (Poly Int) (PConst 256))
(define-fun let129!p () (Poly Int) (PMul let128!p let127!p))
(define-fun let124!p () (Poly Int) (PConst 512))
(define-fun let126!p () (Poly Int) (PMul let125!p let124!p))
(define-fun let121!p () (Poly Int) (PConst 1024))
(define-fun let123!p () (Poly Int) (PMul let122!p let121!p))
(define-fun let118!p () (Poly Int) (PConst 2048))
(define-fun let120!p () (Poly Int) (PMul let119!p let118!p))
(define-fun let115!p () (Poly Int) (PConst 4096))
(define-fun let117!p () (Poly Int) (PMul let116!p let115!p))
(define-fun let112!p () (Poly Int) (PConst 8192))
(define-fun let114!p () (Poly Int) (PMul let113!p let112!p))
(define-fun let109!p () (Poly Int) (PConst 16384))
(define-fun let111!p () (Poly Int) (PMul let110!p let109!p))
(define-fun let137!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let41!p let136!p) let135!p) let134!p) let133!p) let132!p) let131!p) let130!p) let129!p) let126!p) let123!p) let120!p) let117!p) let114!p) let111!p))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_10) let71!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_11) let67!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_12) let63!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_13) let59!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_14) let55!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_15) let51!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_16) let47!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let77!p let74!p) let70!p) let66!p) let62!p) let58!p) let54!p) let50!p))
(define-fun let80!p () (Poly Int) (PMul let78!p let71!p))
(define-fun let79!p () (Poly Int) (PNeg let78!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let79!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let81!p))
(define-fun let86!p () (Poly Int) (PAdd let85!p let78!p))
(define-fun let88!p () (Poly Int) (PMul let86!p let67!p))
(define-fun let87!p () (Poly Int) (PNeg let86!p))
(define-fun let89!p () (Poly Int) (PAdd let88!p let87!p))
(define-fun let93!p () (Poly Int) (PMul let92!p let89!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let86!p))
(define-fun let96!p () (Poly Int) (PMul let94!p let59!p))
(define-fun let95!p () (Poly Int) (PNeg let94!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let95!p))
(define-fun let101!p () (Poly Int) (PMul let100!p let97!p))
(define-fun let102!p () (Poly Int) (PAdd let101!p let94!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let107!p () (Poly Int) (PMul let106!p let103!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let102!p))
; native part
(assert (>= fresh_pf9_shift_bit7 0)) ; native 0
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf8_shift_bit6 0)) ; native 2
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf7_shift_bit5 0)) ; native 4
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf6_shift_bit4 0)) ; native 6
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf5_shift_bit3 0)) ; native 8
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf4_shift_bit2 0)) ; native 10
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf3_shift_bit1 0)) ; native 12
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf2_shift_bit0 0)) ; native 14
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf1_is_zero 0)) ; native 16
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf16_shift_bit14 0)) ; native 18
(assert (< fresh_pf16_shift_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf15_shift_bit13 0)) ; native 20
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf14_shift_bit12 0)) ; native 22
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf13_shift_bit11 0)) ; native 24
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf12_shift_bit10 0)) ; native 26
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf11_shift_bit9 0)) ; native 28
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf10_shift_bit8 0)) ; native 30
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 32
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert let189) ; native 34
(assert let186) ; native 35
(assert let168) ; native 36
(assert let166) ; native 37
(assert let164) ; native 38
(assert let162) ; native 39
(assert let160) ; native 40
(assert let158) ; native 41
(assert let156) ; native 42
(assert let154) ; native 43
(assert let152) ; native 44
(assert let150) ; native 45
(assert let148) ; native 46
(assert let146) ; native 47
(assert let144) ; native 48
(assert let142) ; native 49
(assert let140) ; native 50
(assert let138) ; native 51
(assert (not let46)) ; native 52
; selector definitions
(assert (= sel_1 (ite let182 1 0))) ; def sel_1
(assert (= sel_2 (ite let179 1 0))) ; def sel_2
(assert (= sel_3 (ite let176 1 0))) ; def sel_3
(assert (= sel_4 (ite let173 1 0))) ; def sel_4
(assert (= sel_5 (ite let170 1 0))) ; def sel_5
(assert (= sel_6 (ite let99 1 0))) ; def sel_6
(assert (= sel_7 (ite let91 1 0))) ; def sel_7
(assert (= sel_8 (ite let83 1 0))) ; def sel_8
(assert (= sel_9 (ite let76 1 0))) ; def sel_9
(assert (= sel_10 (ite let73 1 0))) ; def sel_10
(assert (= sel_11 (ite let69 1 0))) ; def sel_11
(assert (= sel_12 (ite let65 1 0))) ; def sel_12
(assert (= sel_13 (ite let61 1 0))) ; def sel_13
(assert (= sel_14 (ite let57 1 0))) ; def sel_14
(assert (= sel_15 (ite let53 1 0))) ; def sel_15
(assert (= sel_16 (ite let49 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let188!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let185!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let167!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let165!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let163!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let161!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let159!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let157!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let155!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let153!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let151!p let128!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let149!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let147!p let122!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let145!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let143!p let116!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let141!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let139!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let137!p let108!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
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
