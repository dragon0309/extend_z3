; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvadd_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 16/16/16/16 disj 0/0/0/0 neg 1/0/1/0 other 30/0/30/0; selectors 28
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
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun b () (_ BitVec 14))
(declare-fun a () (_ BitVec 14))
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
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
(define-fun let0 () Int fresh_pf13_sum_bit13)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 14) b)
(define-fun let5 () (_ BitVec 14) a)
(define-fun let6 () (_ BitVec 14) (bvadd let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf12_sum_bit12)
(define-fun let12 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf11_sum_bit11)
(define-fun let17 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf10_sum_bit10)
(define-fun let22 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf9_sum_bit9)
(define-fun let27 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf8_sum_bit8)
(define-fun let32 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf7_sum_bit7)
(define-fun let37 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf6_sum_bit6)
(define-fun let42 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf5_sum_bit5)
(define-fun let47 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf4_sum_bit4)
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf3_sum_bit3)
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf2_sum_bit2)
(define-fun let62 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf1_sum_bit1)
(define-fun let67 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf0_sum_bit0)
(define-fun let72 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let77 () Int 8192)
(define-fun let78 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let77 let1))
(define-fun let81 () Int 4096)
(define-fun let82 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let81 let1))
(define-fun let85 () Int 2048)
(define-fun let86 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let85 let1))
(define-fun let89 () Int 1024)
(define-fun let90 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let89 let1))
(define-fun let93 () Int 512)
(define-fun let94 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let93 let1))
(define-fun let97 () Int 256)
(define-fun let98 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let97 let1))
(define-fun let101 () Int 128)
(define-fun let102 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let103 () Bool (= let102 let3))
(define-fun let104 () Int (ite let103 let101 let1))
(define-fun let105 () Int 64)
(define-fun let106 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let107 () Bool (= let106 let3))
(define-fun let108 () Int (ite let107 let105 let1))
(define-fun let109 () Int 32)
(define-fun let110 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let111 () Bool (= let110 let3))
(define-fun let112 () Int (ite let111 let109 let1))
(define-fun let113 () Int 16)
(define-fun let114 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let113 let1))
(define-fun let117 () Int 8)
(define-fun let118 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let119 () Bool (= let118 let3))
(define-fun let120 () Int (ite let119 let117 let1))
(define-fun let121 () Int 4)
(define-fun let122 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let123 () Bool (= let122 let3))
(define-fun let124 () Int (ite let123 let121 let1))
(define-fun let125 () Int 2)
(define-fun let126 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let125 let1))
(define-fun let129 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let2 let1))
(define-fun let132 () Int (+ let131 let128 let124 let120 let116 let112 let108 let104 let100 let96 let92 let88 let84 let80))
(define-fun let133 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let77 let1))
(define-fun let136 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let81 let1))
(define-fun let139 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let85 let1))
(define-fun let142 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let89 let1))
(define-fun let145 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let93 let1))
(define-fun let148 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let149 () Bool (= let148 let3))
(define-fun let150 () Int (ite let149 let97 let1))
(define-fun let151 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let152 () Bool (= let151 let3))
(define-fun let153 () Int (ite let152 let101 let1))
(define-fun let154 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let105 let1))
(define-fun let157 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let158 () Bool (= let157 let3))
(define-fun let159 () Int (ite let158 let109 let1))
(define-fun let160 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let161 () Bool (= let160 let3))
(define-fun let162 () Int (ite let161 let113 let1))
(define-fun let163 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let164 () Bool (= let163 let3))
(define-fun let165 () Int (ite let164 let117 let1))
(define-fun let166 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let167 () Bool (= let166 let3))
(define-fun let168 () Int (ite let167 let121 let1))
(define-fun let169 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let170 () Bool (= let169 let3))
(define-fun let171 () Int (ite let170 let125 let1))
(define-fun let172 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let173 () Bool (= let172 let3))
(define-fun let174 () Int (ite let173 let2 let1))
(define-fun let175 () Int (+ let174 let171 let168 let165 let162 let159 let156 let153 let150 let147 let144 let141 let138 let135))
(define-fun let176 () Int (+ let175 let132))
(define-fun let177 () Int 16384)
(define-fun let178 () Int fresh_pf14_sum_bit14)
(define-fun let179 () Int (* let178 let177))
(define-fun let180 () Int (* let0 let77))
(define-fun let181 () Int (* let11 let81))
(define-fun let182 () Int (* let16 let85))
(define-fun let183 () Int (* let21 let89))
(define-fun let184 () Int (* let26 let93))
(define-fun let185 () Int (* let31 let97))
(define-fun let186 () Int (* let36 let101))
(define-fun let187 () Int (* let41 let105))
(define-fun let188 () Int (* let46 let109))
(define-fun let189 () Int (* let51 let113))
(define-fun let190 () Int (* let56 let117))
(define-fun let191 () Int (* let61 let121))
(define-fun let192 () Int (* let66 let125))
(define-fun let193 () Int (+ let71 let192 let191 let190 let189 let188 let187 let186 let185 let184 let183 let182 let181 let180 let179))
(define-fun let194 () Bool (= (mod (- let193 let176) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Int (* let178 let178))
(define-fun let196 () Bool (= (mod (- let195 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Int (* let0 let0))
(define-fun let198 () Bool (= (mod (- let197 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Int (* let11 let11))
(define-fun let200 () Bool (= (mod (- let199 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Int (* let16 let16))
(define-fun let202 () Bool (= (mod (- let201 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Int (* let21 let21))
(define-fun let204 () Bool (= (mod (- let203 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Int (* let26 let26))
(define-fun let206 () Bool (= (mod (- let205 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Int (* let31 let31))
(define-fun let208 () Bool (= (mod (- let207 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let36 let36))
(define-fun let210 () Bool (= (mod (- let209 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let41 let41))
(define-fun let212 () Bool (= (mod (- let211 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let46 let46))
(define-fun let214 () Bool (= (mod (- let213 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let51 let51))
(define-fun let216 () Bool (= (mod (- let215 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let56 let56))
(define-fun let218 () Bool (= (mod (- let217 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let61 let61))
(define-fun let220 () Bool (= (mod (- let219 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let66 let66))
(define-fun let222 () Bool (= (mod (- let221 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let71 let71))
(define-fun let224 () Bool (= (mod (- let223 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Bool (and let224 let222 let220 let218 let216 let214 let212 let210 let208 let206 let204 let202 let200 let198 let196 let194))
(define-fun let226 () Bool (=> let225 let76))
(define-fun let227 () Bool (not let226))
(define-fun let71!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let223!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let221!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let219!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let217!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let215!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let213!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let211!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let209!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let207!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let205!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let203!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let201!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let199!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let197!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let178!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let195!p () (Poly Int) (PMul let178!p let178!p))
(define-fun let125!p () (Poly Int) (PConst 2))
(define-fun let192!p () (Poly Int) (PMul let66!p let125!p))
(define-fun let121!p () (Poly Int) (PConst 4))
(define-fun let191!p () (Poly Int) (PMul let61!p let121!p))
(define-fun let117!p () (Poly Int) (PConst 8))
(define-fun let190!p () (Poly Int) (PMul let56!p let117!p))
(define-fun let113!p () (Poly Int) (PConst 16))
(define-fun let189!p () (Poly Int) (PMul let51!p let113!p))
(define-fun let109!p () (Poly Int) (PConst 32))
(define-fun let188!p () (Poly Int) (PMul let46!p let109!p))
(define-fun let105!p () (Poly Int) (PConst 64))
(define-fun let187!p () (Poly Int) (PMul let41!p let105!p))
(define-fun let101!p () (Poly Int) (PConst 128))
(define-fun let186!p () (Poly Int) (PMul let36!p let101!p))
(define-fun let97!p () (Poly Int) (PConst 256))
(define-fun let185!p () (Poly Int) (PMul let31!p let97!p))
(define-fun let93!p () (Poly Int) (PConst 512))
(define-fun let184!p () (Poly Int) (PMul let26!p let93!p))
(define-fun let89!p () (Poly Int) (PConst 1024))
(define-fun let183!p () (Poly Int) (PMul let21!p let89!p))
(define-fun let85!p () (Poly Int) (PConst 2048))
(define-fun let182!p () (Poly Int) (PMul let16!p let85!p))
(define-fun let81!p () (Poly Int) (PConst 4096))
(define-fun let181!p () (Poly Int) (PMul let11!p let81!p))
(define-fun let77!p () (Poly Int) (PConst 8192))
(define-fun let180!p () (Poly Int) (PMul let0!p let77!p))
(define-fun let177!p () (Poly Int) (PConst 16384))
(define-fun let179!p () (Poly Int) (PMul let178!p let177!p))
(define-fun let193!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let71!p let192!p) let191!p) let190!p) let189!p) let188!p) let187!p) let186!p) let185!p) let184!p) let183!p) let182!p) let181!p) let180!p) let179!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let174!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let171!p () (Poly Int) (PAdd (PMul (PConst sel_2) let125!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let168!p () (Poly Int) (PAdd (PMul (PConst sel_3) let121!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let165!p () (Poly Int) (PAdd (PMul (PConst sel_4) let117!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_5) let113!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let159!p () (Poly Int) (PAdd (PMul (PConst sel_6) let109!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_7) let105!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let153!p () (Poly Int) (PAdd (PMul (PConst sel_8) let101!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_9) let97!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_10) let93!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_11) let89!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_12) let85!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_13) let81!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_14) let77!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let175!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let174!p let171!p) let168!p) let165!p) let162!p) let159!p) let156!p) let153!p) let150!p) let147!p) let144!p) let141!p) let138!p) let135!p))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_16) let125!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let124!p () (Poly Int) (PAdd (PMul (PConst sel_17) let121!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let120!p () (Poly Int) (PAdd (PMul (PConst sel_18) let117!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_19) let113!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let112!p () (Poly Int) (PAdd (PMul (PConst sel_20) let109!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let108!p () (Poly Int) (PAdd (PMul (PConst sel_21) let105!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let104!p () (Poly Int) (PAdd (PMul (PConst sel_22) let101!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_23) let97!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_24) let93!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_25) let89!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_26) let85!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_27) let81!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_28) let77!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let131!p let128!p) let124!p) let120!p) let116!p) let112!p) let108!p) let104!p) let100!p) let96!p) let92!p) let88!p) let84!p) let80!p))
(define-fun let176!p () (Poly Int) (PAdd let175!p let132!p))
; native part
(assert (>= fresh_pf13_sum_bit13 0)) ; native 0
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf12_sum_bit12 0)) ; native 2
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf11_sum_bit11 0)) ; native 4
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf10_sum_bit10 0)) ; native 6
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf9_sum_bit9 0)) ; native 8
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf8_sum_bit8 0)) ; native 10
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf7_sum_bit7 0)) ; native 12
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf6_sum_bit6 0)) ; native 14
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_sum_bit5 0)) ; native 16
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_sum_bit4 0)) ; native 18
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf3_sum_bit3 0)) ; native 20
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_sum_bit2 0)) ; native 22
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf1_sum_bit1 0)) ; native 24
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf0_sum_bit0 0)) ; native 26
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf14_sum_bit14 0)) ; native 28
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert let224) ; native 30
(assert let222) ; native 31
(assert let220) ; native 32
(assert let218) ; native 33
(assert let216) ; native 34
(assert let214) ; native 35
(assert let212) ; native 36
(assert let210) ; native 37
(assert let208) ; native 38
(assert let206) ; native 39
(assert let204) ; native 40
(assert let202) ; native 41
(assert let200) ; native 42
(assert let198) ; native 43
(assert let196) ; native 44
(assert let194) ; native 45
(assert (not let76)) ; native 46
; selector definitions
(assert (= sel_1 (ite let173 1 0))) ; def sel_1
(assert (= sel_2 (ite let170 1 0))) ; def sel_2
(assert (= sel_3 (ite let167 1 0))) ; def sel_3
(assert (= sel_4 (ite let164 1 0))) ; def sel_4
(assert (= sel_5 (ite let161 1 0))) ; def sel_5
(assert (= sel_6 (ite let158 1 0))) ; def sel_6
(assert (= sel_7 (ite let155 1 0))) ; def sel_7
(assert (= sel_8 (ite let152 1 0))) ; def sel_8
(assert (= sel_9 (ite let149 1 0))) ; def sel_9
(assert (= sel_10 (ite let146 1 0))) ; def sel_10
(assert (= sel_11 (ite let143 1 0))) ; def sel_11
(assert (= sel_12 (ite let140 1 0))) ; def sel_12
(assert (= sel_13 (ite let137 1 0))) ; def sel_13
(assert (= sel_14 (ite let134 1 0))) ; def sel_14
(assert (= sel_15 (ite let130 1 0))) ; def sel_15
(assert (= sel_16 (ite let127 1 0))) ; def sel_16
(assert (= sel_17 (ite let123 1 0))) ; def sel_17
(assert (= sel_18 (ite let119 1 0))) ; def sel_18
(assert (= sel_19 (ite let115 1 0))) ; def sel_19
(assert (= sel_20 (ite let111 1 0))) ; def sel_20
(assert (= sel_21 (ite let107 1 0))) ; def sel_21
(assert (= sel_22 (ite let103 1 0))) ; def sel_22
(assert (= sel_23 (ite let99 1 0))) ; def sel_23
(assert (= sel_24 (ite let95 1 0))) ; def sel_24
(assert (= sel_25 (ite let91 1 0))) ; def sel_25
(assert (= sel_26 (ite let87 1 0))) ; def sel_26
(assert (= sel_27 (ite let83 1 0))) ; def sel_27
(assert (= sel_28 (ite let79 1 0))) ; def sel_28
; algebraic part
(assert (eqmodP1 let223!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let221!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let219!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let217!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let215!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let213!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let211!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let209!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let207!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let205!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let203!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let201!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let199!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let197!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let195!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let193!p let176!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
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
(check-sat)
(exit)
