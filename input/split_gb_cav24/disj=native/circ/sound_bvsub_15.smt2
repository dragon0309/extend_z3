; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_15.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 30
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
(declare-fun fresh_pf14_sub_bit14 () Int)
(declare-fun b () (_ BitVec 15))
(declare-fun a () (_ BitVec 15))
(declare-fun fresh_pf13_sub_bit13 () Int)
(declare-fun fresh_pf12_sub_bit12 () Int)
(declare-fun fresh_pf11_sub_bit11 () Int)
(declare-fun fresh_pf10_sub_bit10 () Int)
(declare-fun fresh_pf9_sub_bit9 () Int)
(declare-fun fresh_pf8_sub_bit8 () Int)
(declare-fun fresh_pf7_sub_bit7 () Int)
(declare-fun fresh_pf6_sub_bit6 () Int)
(declare-fun fresh_pf5_sub_bit5 () Int)
(declare-fun fresh_pf4_sub_bit4 () Int)
(declare-fun fresh_pf3_sub_bit3 () Int)
(declare-fun fresh_pf2_sub_bit2 () Int)
(declare-fun fresh_pf1_sub_bit1 () Int)
(declare-fun fresh_pf0_sub_bit0 () Int)
(declare-fun fresh_pf15_sub_bit15 () Int)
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
(declare-fun sel_29 () Int)
(declare-fun sel_30 () Int)
(define-fun let0 () Int fresh_pf14_sub_bit14)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 15) b)
(define-fun let5 () (_ BitVec 15) a)
(define-fun let6 () (_ BitVec 15) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 14 14) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf13_sub_bit13)
(define-fun let12 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf12_sub_bit12)
(define-fun let17 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf11_sub_bit11)
(define-fun let22 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf10_sub_bit10)
(define-fun let27 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf9_sub_bit9)
(define-fun let32 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_sub_bit8)
(define-fun let37 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf7_sub_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf6_sub_bit6)
(define-fun let47 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf5_sub_bit5)
(define-fun let52 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf4_sub_bit4)
(define-fun let57 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf3_sub_bit3)
(define-fun let62 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf2_sub_bit2)
(define-fun let67 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf1_sub_bit1)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Int fresh_pf0_sub_bit0)
(define-fun let77 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let2 let1))
(define-fun let80 () Bool (= (mod (- let79 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let81 () Bool (and let80 let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let82 () Int 32768)
(define-fun let83 () Int 16384)
(define-fun let84 () (_ BitVec 1) ((_ extract 14 14) let4))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let83 let1))
(define-fun let87 () Int 8192)
(define-fun let88 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let87 let1))
(define-fun let91 () Int 4096)
(define-fun let92 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let91 let1))
(define-fun let95 () Int 2048)
(define-fun let96 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let97 () Bool (= let96 let3))
(define-fun let98 () Int (ite let97 let95 let1))
(define-fun let99 () Int 1024)
(define-fun let100 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let99 let1))
(define-fun let103 () Int 512)
(define-fun let104 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let103 let1))
(define-fun let107 () Int 256)
(define-fun let108 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let107 let1))
(define-fun let111 () Int 128)
(define-fun let112 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let111 let1))
(define-fun let115 () Int 64)
(define-fun let116 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let117 () Bool (= let116 let3))
(define-fun let118 () Int (ite let117 let115 let1))
(define-fun let119 () Int 32)
(define-fun let120 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let119 let1))
(define-fun let123 () Int 16)
(define-fun let124 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let123 let1))
(define-fun let127 () Int 8)
(define-fun let128 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let129 () Bool (= let128 let3))
(define-fun let130 () Int (ite let129 let127 let1))
(define-fun let131 () Int 4)
(define-fun let132 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let131 let1))
(define-fun let135 () Int 2)
(define-fun let136 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let135 let1))
(define-fun let139 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let2 let1))
(define-fun let142 () Int (+ let141 let138 let134 let130 let126 let122 let118 let114 let110 let106 let102 let98 let94 let90 let86))
(define-fun let143 () Int (- let142))
(define-fun let144 () (_ BitVec 1) ((_ extract 14 14) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let83 let1))
(define-fun let147 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let87 let1))
(define-fun let150 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let91 let1))
(define-fun let153 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let95 let1))
(define-fun let156 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let157 () Bool (= let156 let3))
(define-fun let158 () Int (ite let157 let99 let1))
(define-fun let159 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let103 let1))
(define-fun let162 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let107 let1))
(define-fun let165 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let166 () Bool (= let165 let3))
(define-fun let167 () Int (ite let166 let111 let1))
(define-fun let168 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let115 let1))
(define-fun let171 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let172 () Bool (= let171 let3))
(define-fun let173 () Int (ite let172 let119 let1))
(define-fun let174 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let175 () Bool (= let174 let3))
(define-fun let176 () Int (ite let175 let123 let1))
(define-fun let177 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let178 () Bool (= let177 let3))
(define-fun let179 () Int (ite let178 let127 let1))
(define-fun let180 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let181 () Bool (= let180 let3))
(define-fun let182 () Int (ite let181 let131 let1))
(define-fun let183 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let184 () Bool (= let183 let3))
(define-fun let185 () Int (ite let184 let135 let1))
(define-fun let186 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let187 () Bool (= let186 let3))
(define-fun let188 () Int (ite let187 let2 let1))
(define-fun let189 () Int (+ let188 let185 let182 let179 let176 let173 let170 let167 let164 let161 let158 let155 let152 let149 let146))
(define-fun let190 () Int (+ let189 let143 let82))
(define-fun let191 () Int fresh_pf15_sub_bit15)
(define-fun let192 () Int (* let191 let82))
(define-fun let193 () Int (* let0 let83))
(define-fun let194 () Int (* let11 let87))
(define-fun let195 () Int (* let16 let91))
(define-fun let196 () Int (* let21 let95))
(define-fun let197 () Int (* let26 let99))
(define-fun let198 () Int (* let31 let103))
(define-fun let199 () Int (* let36 let107))
(define-fun let200 () Int (* let41 let111))
(define-fun let201 () Int (* let46 let115))
(define-fun let202 () Int (* let51 let119))
(define-fun let203 () Int (* let56 let123))
(define-fun let204 () Int (* let61 let127))
(define-fun let205 () Int (* let66 let131))
(define-fun let206 () Int (* let71 let135))
(define-fun let207 () Int (+ let76 let206 let205 let204 let203 let202 let201 let200 let199 let198 let197 let196 let195 let194 let193 let192))
(define-fun let208 () Bool (= (mod (- let207 let190) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Int (* let191 let191))
(define-fun let210 () Bool (= (mod (- let209 let191) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (* let0 let0))
(define-fun let212 () Bool (= (mod (- let211 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (* let11 let11))
(define-fun let214 () Bool (= (mod (- let213 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (* let16 let16))
(define-fun let216 () Bool (= (mod (- let215 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (* let21 let21))
(define-fun let218 () Bool (= (mod (- let217 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (* let26 let26))
(define-fun let220 () Bool (= (mod (- let219 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (* let31 let31))
(define-fun let222 () Bool (= (mod (- let221 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (* let36 let36))
(define-fun let224 () Bool (= (mod (- let223 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Int (* let41 let41))
(define-fun let226 () Bool (= (mod (- let225 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Int (* let46 let46))
(define-fun let228 () Bool (= (mod (- let227 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Int (* let51 let51))
(define-fun let230 () Bool (= (mod (- let229 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Int (* let56 let56))
(define-fun let232 () Bool (= (mod (- let231 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let233 () Int (* let61 let61))
(define-fun let234 () Bool (= (mod (- let233 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let235 () Int (* let66 let66))
(define-fun let236 () Bool (= (mod (- let235 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let237 () Int (* let71 let71))
(define-fun let238 () Bool (= (mod (- let237 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let239 () Int (* let76 let76))
(define-fun let240 () Bool (= (mod (- let239 let76) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let241 () Bool (and let240 let238 let236 let234 let232 let230 let228 let226 let224 let222 let220 let218 let216 let214 let212 let210 let208))
(define-fun let242 () Bool (=> let241 let81))
(define-fun let243 () Bool (not let242))
(define-fun let76!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let239!p () (Poly Int) (PMul let76!p let76!p))
(define-fun let71!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let237!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let235!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let233!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let231!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let229!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let227!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let225!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let223!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let221!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let219!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let217!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let215!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let213!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let211!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let191!p () (Poly Int) (PConst fresh_pf15_sub_bit15))
(define-fun let209!p () (Poly Int) (PMul let191!p let191!p))
(define-fun let135!p () (Poly Int) (PConst 2))
(define-fun let206!p () (Poly Int) (PMul let71!p let135!p))
(define-fun let131!p () (Poly Int) (PConst 4))
(define-fun let205!p () (Poly Int) (PMul let66!p let131!p))
(define-fun let127!p () (Poly Int) (PConst 8))
(define-fun let204!p () (Poly Int) (PMul let61!p let127!p))
(define-fun let123!p () (Poly Int) (PConst 16))
(define-fun let203!p () (Poly Int) (PMul let56!p let123!p))
(define-fun let119!p () (Poly Int) (PConst 32))
(define-fun let202!p () (Poly Int) (PMul let51!p let119!p))
(define-fun let115!p () (Poly Int) (PConst 64))
(define-fun let201!p () (Poly Int) (PMul let46!p let115!p))
(define-fun let111!p () (Poly Int) (PConst 128))
(define-fun let200!p () (Poly Int) (PMul let41!p let111!p))
(define-fun let107!p () (Poly Int) (PConst 256))
(define-fun let199!p () (Poly Int) (PMul let36!p let107!p))
(define-fun let103!p () (Poly Int) (PConst 512))
(define-fun let198!p () (Poly Int) (PMul let31!p let103!p))
(define-fun let99!p () (Poly Int) (PConst 1024))
(define-fun let197!p () (Poly Int) (PMul let26!p let99!p))
(define-fun let95!p () (Poly Int) (PConst 2048))
(define-fun let196!p () (Poly Int) (PMul let21!p let95!p))
(define-fun let91!p () (Poly Int) (PConst 4096))
(define-fun let195!p () (Poly Int) (PMul let16!p let91!p))
(define-fun let87!p () (Poly Int) (PConst 8192))
(define-fun let194!p () (Poly Int) (PMul let11!p let87!p))
(define-fun let83!p () (Poly Int) (PConst 16384))
(define-fun let193!p () (Poly Int) (PMul let0!p let83!p))
(define-fun let82!p () (Poly Int) (PConst 32768))
(define-fun let192!p () (Poly Int) (PMul let191!p let82!p))
(define-fun let207!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let76!p let206!p) let205!p) let204!p) let203!p) let202!p) let201!p) let200!p) let199!p) let198!p) let197!p) let196!p) let195!p) let194!p) let193!p) let192!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let188!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let185!p () (Poly Int) (PAdd (PMul (PConst sel_2) let135!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let182!p () (Poly Int) (PAdd (PMul (PConst sel_3) let131!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let179!p () (Poly Int) (PAdd (PMul (PConst sel_4) let127!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_5) let123!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_6) let119!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_7) let115!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_8) let111!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_9) let107!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_10) let103!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_11) let99!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_12) let95!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_13) let91!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_14) let87!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_15) let83!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let189!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let188!p let185!p) let182!p) let179!p) let176!p) let173!p) let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_17) let135!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_18) let131!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let130!p () (Poly Int) (PAdd (PMul (PConst sel_19) let127!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_20) let123!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_21) let119!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let118!p () (Poly Int) (PAdd (PMul (PConst sel_22) let115!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_23) let111!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_24) let107!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_25) let103!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_26) let99!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_27) let95!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_28) let91!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_29) let87!p) (PMul (PSub (PConst 1) (PConst sel_29)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_30) let83!p) (PMul (PSub (PConst 1) (PConst sel_30)) let1!p)))
(define-fun let142!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let141!p let138!p) let134!p) let130!p) let126!p) let122!p) let118!p) let114!p) let110!p) let106!p) let102!p) let98!p) let94!p) let90!p) let86!p))
(define-fun let143!p () (Poly Int) (PNeg let142!p))
(define-fun let190!p () (Poly Int) (PAdd (PAdd let189!p let143!p) let82!p))
; native part
(assert (>= fresh_pf14_sub_bit14 0)) ; native 0
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf13_sub_bit13 0)) ; native 2
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf12_sub_bit12 0)) ; native 4
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf11_sub_bit11 0)) ; native 6
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf10_sub_bit10 0)) ; native 8
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf9_sub_bit9 0)) ; native 10
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_sub_bit8 0)) ; native 12
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf7_sub_bit7 0)) ; native 14
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf6_sub_bit6 0)) ; native 16
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf5_sub_bit5 0)) ; native 18
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf4_sub_bit4 0)) ; native 20
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf3_sub_bit3 0)) ; native 22
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf2_sub_bit2 0)) ; native 24
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf1_sub_bit1 0)) ; native 26
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf0_sub_bit0 0)) ; native 28
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf15_sub_bit15 0)) ; native 30
(assert (< fresh_pf15_sub_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let240) ; native 32
(assert let238) ; native 33
(assert let236) ; native 34
(assert let234) ; native 35
(assert let232) ; native 36
(assert let230) ; native 37
(assert let228) ; native 38
(assert let226) ; native 39
(assert let224) ; native 40
(assert let222) ; native 41
(assert let220) ; native 42
(assert let218) ; native 43
(assert let216) ; native 44
(assert let214) ; native 45
(assert let212) ; native 46
(assert let210) ; native 47
(assert let208) ; native 48
(assert (not let81)) ; native 49
; selector definitions
(assert (= sel_1 (ite let187 1 0))) ; def sel_1
(assert (= sel_2 (ite let184 1 0))) ; def sel_2
(assert (= sel_3 (ite let181 1 0))) ; def sel_3
(assert (= sel_4 (ite let178 1 0))) ; def sel_4
(assert (= sel_5 (ite let175 1 0))) ; def sel_5
(assert (= sel_6 (ite let172 1 0))) ; def sel_6
(assert (= sel_7 (ite let169 1 0))) ; def sel_7
(assert (= sel_8 (ite let166 1 0))) ; def sel_8
(assert (= sel_9 (ite let163 1 0))) ; def sel_9
(assert (= sel_10 (ite let160 1 0))) ; def sel_10
(assert (= sel_11 (ite let157 1 0))) ; def sel_11
(assert (= sel_12 (ite let154 1 0))) ; def sel_12
(assert (= sel_13 (ite let151 1 0))) ; def sel_13
(assert (= sel_14 (ite let148 1 0))) ; def sel_14
(assert (= sel_15 (ite let145 1 0))) ; def sel_15
(assert (= sel_16 (ite let140 1 0))) ; def sel_16
(assert (= sel_17 (ite let137 1 0))) ; def sel_17
(assert (= sel_18 (ite let133 1 0))) ; def sel_18
(assert (= sel_19 (ite let129 1 0))) ; def sel_19
(assert (= sel_20 (ite let125 1 0))) ; def sel_20
(assert (= sel_21 (ite let121 1 0))) ; def sel_21
(assert (= sel_22 (ite let117 1 0))) ; def sel_22
(assert (= sel_23 (ite let113 1 0))) ; def sel_23
(assert (= sel_24 (ite let109 1 0))) ; def sel_24
(assert (= sel_25 (ite let105 1 0))) ; def sel_25
(assert (= sel_26 (ite let101 1 0))) ; def sel_26
(assert (= sel_27 (ite let97 1 0))) ; def sel_27
(assert (= sel_28 (ite let93 1 0))) ; def sel_28
(assert (= sel_29 (ite let89 1 0))) ; def sel_29
(assert (= sel_30 (ite let85 1 0))) ; def sel_30
; algebraic part
(assert (eqmodP1 let239!p let76!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let237!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let235!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let233!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let231!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let229!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let227!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let225!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let223!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let221!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let219!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let217!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let215!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let213!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let211!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let209!p let191!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let207!p let190!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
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
(assert (eqP (PMul (PConst sel_29) (PSub (PConst sel_29) (PConst 1))) (PConst 0))) ; selfact sel_29
(assert (eqP (PMul (PConst sel_30) (PSub (PConst sel_30) (PConst 1))) (PConst 0))) ; selfact sel_30
(check-sat)
(exit)
