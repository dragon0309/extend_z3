; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_14.smt2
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
(declare-fun fresh_pf13_sub_bit13 () Int)
(declare-fun b () (_ BitVec 14))
(declare-fun a () (_ BitVec 14))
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
(declare-fun fresh_pf14_sub_bit14 () Int)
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
(define-fun let0 () Int fresh_pf13_sub_bit13)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 14) b)
(define-fun let5 () (_ BitVec 14) a)
(define-fun let6 () (_ BitVec 14) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 13 13) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf12_sub_bit12)
(define-fun let12 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf11_sub_bit11)
(define-fun let17 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf10_sub_bit10)
(define-fun let22 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf9_sub_bit9)
(define-fun let27 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf8_sub_bit8)
(define-fun let32 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf7_sub_bit7)
(define-fun let37 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf6_sub_bit6)
(define-fun let42 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf5_sub_bit5)
(define-fun let47 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf4_sub_bit4)
(define-fun let52 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf3_sub_bit3)
(define-fun let57 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf2_sub_bit2)
(define-fun let62 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf1_sub_bit1)
(define-fun let67 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int fresh_pf0_sub_bit0)
(define-fun let72 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let2 let1))
(define-fun let75 () Bool (= (mod (- let74 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let76 () Bool (and let75 let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let77 () Int 16384)
(define-fun let78 () Int 8192)
(define-fun let79 () (_ BitVec 1) ((_ extract 13 13) let4))
(define-fun let80 () Bool (= let79 let3))
(define-fun let81 () Int (ite let80 let78 let1))
(define-fun let82 () Int 4096)
(define-fun let83 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let84 () Bool (= let83 let3))
(define-fun let85 () Int (ite let84 let82 let1))
(define-fun let86 () Int 2048)
(define-fun let87 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let88 () Bool (= let87 let3))
(define-fun let89 () Int (ite let88 let86 let1))
(define-fun let90 () Int 1024)
(define-fun let91 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let90 let1))
(define-fun let94 () Int 512)
(define-fun let95 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let94 let1))
(define-fun let98 () Int 256)
(define-fun let99 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let100 () Bool (= let99 let3))
(define-fun let101 () Int (ite let100 let98 let1))
(define-fun let102 () Int 128)
(define-fun let103 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let102 let1))
(define-fun let106 () Int 64)
(define-fun let107 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let108 () Bool (= let107 let3))
(define-fun let109 () Int (ite let108 let106 let1))
(define-fun let110 () Int 32)
(define-fun let111 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let112 () Bool (= let111 let3))
(define-fun let113 () Int (ite let112 let110 let1))
(define-fun let114 () Int 16)
(define-fun let115 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let116 () Bool (= let115 let3))
(define-fun let117 () Int (ite let116 let114 let1))
(define-fun let118 () Int 8)
(define-fun let119 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let120 () Bool (= let119 let3))
(define-fun let121 () Int (ite let120 let118 let1))
(define-fun let122 () Int 4)
(define-fun let123 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let122 let1))
(define-fun let126 () Int 2)
(define-fun let127 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let126 let1))
(define-fun let130 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let2 let1))
(define-fun let133 () Int (+ let132 let129 let125 let121 let117 let113 let109 let105 let101 let97 let93 let89 let85 let81))
(define-fun let134 () Int (- let133))
(define-fun let135 () (_ BitVec 1) ((_ extract 13 13) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let78 let1))
(define-fun let138 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let82 let1))
(define-fun let141 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let142 () Bool (= let141 let3))
(define-fun let143 () Int (ite let142 let86 let1))
(define-fun let144 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let90 let1))
(define-fun let147 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let94 let1))
(define-fun let150 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let98 let1))
(define-fun let153 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let154 () Bool (= let153 let3))
(define-fun let155 () Int (ite let154 let102 let1))
(define-fun let156 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let157 () Bool (= let156 let3))
(define-fun let158 () Int (ite let157 let106 let1))
(define-fun let159 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let160 () Bool (= let159 let3))
(define-fun let161 () Int (ite let160 let110 let1))
(define-fun let162 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let163 () Bool (= let162 let3))
(define-fun let164 () Int (ite let163 let114 let1))
(define-fun let165 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let166 () Bool (= let165 let3))
(define-fun let167 () Int (ite let166 let118 let1))
(define-fun let168 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let169 () Bool (= let168 let3))
(define-fun let170 () Int (ite let169 let122 let1))
(define-fun let171 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let172 () Bool (= let171 let3))
(define-fun let173 () Int (ite let172 let126 let1))
(define-fun let174 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let175 () Bool (= let174 let3))
(define-fun let176 () Int (ite let175 let2 let1))
(define-fun let177 () Int (+ let176 let173 let170 let167 let164 let161 let158 let155 let152 let149 let146 let143 let140 let137))
(define-fun let178 () Int (+ let177 let134 let77))
(define-fun let179 () Int fresh_pf14_sub_bit14)
(define-fun let180 () Int (* let179 let77))
(define-fun let181 () Int (* let0 let78))
(define-fun let182 () Int (* let11 let82))
(define-fun let183 () Int (* let16 let86))
(define-fun let184 () Int (* let21 let90))
(define-fun let185 () Int (* let26 let94))
(define-fun let186 () Int (* let31 let98))
(define-fun let187 () Int (* let36 let102))
(define-fun let188 () Int (* let41 let106))
(define-fun let189 () Int (* let46 let110))
(define-fun let190 () Int (* let51 let114))
(define-fun let191 () Int (* let56 let118))
(define-fun let192 () Int (* let61 let122))
(define-fun let193 () Int (* let66 let126))
(define-fun let194 () Int (+ let71 let193 let192 let191 let190 let189 let188 let187 let186 let185 let184 let183 let182 let181 let180))
(define-fun let195 () Bool (= (mod (- let194 let178) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let179 let179))
(define-fun let197 () Bool (= (mod (- let196 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let0 let0))
(define-fun let199 () Bool (= (mod (- let198 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let11 let11))
(define-fun let201 () Bool (= (mod (- let200 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let16 let16))
(define-fun let203 () Bool (= (mod (- let202 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let21 let21))
(define-fun let205 () Bool (= (mod (- let204 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let26 let26))
(define-fun let207 () Bool (= (mod (- let206 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let31 let31))
(define-fun let209 () Bool (= (mod (- let208 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Int (* let36 let36))
(define-fun let211 () Bool (= (mod (- let210 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Int (* let41 let41))
(define-fun let213 () Bool (= (mod (- let212 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Int (* let46 let46))
(define-fun let215 () Bool (= (mod (- let214 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int (* let51 let51))
(define-fun let217 () Bool (= (mod (- let216 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Int (* let56 let56))
(define-fun let219 () Bool (= (mod (- let218 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Int (* let61 let61))
(define-fun let221 () Bool (= (mod (- let220 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let222 () Int (* let66 let66))
(define-fun let223 () Bool (= (mod (- let222 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Int (* let71 let71))
(define-fun let225 () Bool (= (mod (- let224 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Bool (and let225 let223 let221 let219 let217 let215 let213 let211 let209 let207 let205 let203 let201 let199 let197 let195))
(define-fun let227 () Bool (=> let226 let76))
(define-fun let228 () Bool (not let227))
(define-fun let71!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let224!p () (Poly Int) (PMul let71!p let71!p))
(define-fun let66!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let222!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let220!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let218!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let216!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let214!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let212!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let210!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let208!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let206!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let204!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let202!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let200!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf13_sub_bit13))
(define-fun let198!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let179!p () (Poly Int) (PConst fresh_pf14_sub_bit14))
(define-fun let196!p () (Poly Int) (PMul let179!p let179!p))
(define-fun let126!p () (Poly Int) (PConst 2))
(define-fun let193!p () (Poly Int) (PMul let66!p let126!p))
(define-fun let122!p () (Poly Int) (PConst 4))
(define-fun let192!p () (Poly Int) (PMul let61!p let122!p))
(define-fun let118!p () (Poly Int) (PConst 8))
(define-fun let191!p () (Poly Int) (PMul let56!p let118!p))
(define-fun let114!p () (Poly Int) (PConst 16))
(define-fun let190!p () (Poly Int) (PMul let51!p let114!p))
(define-fun let110!p () (Poly Int) (PConst 32))
(define-fun let189!p () (Poly Int) (PMul let46!p let110!p))
(define-fun let106!p () (Poly Int) (PConst 64))
(define-fun let188!p () (Poly Int) (PMul let41!p let106!p))
(define-fun let102!p () (Poly Int) (PConst 128))
(define-fun let187!p () (Poly Int) (PMul let36!p let102!p))
(define-fun let98!p () (Poly Int) (PConst 256))
(define-fun let186!p () (Poly Int) (PMul let31!p let98!p))
(define-fun let94!p () (Poly Int) (PConst 512))
(define-fun let185!p () (Poly Int) (PMul let26!p let94!p))
(define-fun let90!p () (Poly Int) (PConst 1024))
(define-fun let184!p () (Poly Int) (PMul let21!p let90!p))
(define-fun let86!p () (Poly Int) (PConst 2048))
(define-fun let183!p () (Poly Int) (PMul let16!p let86!p))
(define-fun let82!p () (Poly Int) (PConst 4096))
(define-fun let182!p () (Poly Int) (PMul let11!p let82!p))
(define-fun let78!p () (Poly Int) (PConst 8192))
(define-fun let181!p () (Poly Int) (PMul let0!p let78!p))
(define-fun let77!p () (Poly Int) (PConst 16384))
(define-fun let180!p () (Poly Int) (PMul let179!p let77!p))
(define-fun let194!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let71!p let193!p) let192!p) let191!p) let190!p) let189!p) let188!p) let187!p) let186!p) let185!p) let184!p) let183!p) let182!p) let181!p) let180!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let176!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_2) let126!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_3) let122!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_4) let118!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_5) let114!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_6) let110!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_7) let106!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_8) let102!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_9) let98!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_10) let94!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_11) let90!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_12) let86!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_13) let82!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_14) let78!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let177!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let176!p let173!p) let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p) let137!p))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_16) let126!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_17) let122!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_18) let118!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_19) let114!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_20) let110!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let109!p () (Poly Int) (PAdd (PMul (PConst sel_21) let106!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_22) let102!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let101!p () (Poly Int) (PAdd (PMul (PConst sel_23) let98!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_24) let94!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_25) let90!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let89!p () (Poly Int) (PAdd (PMul (PConst sel_26) let86!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let85!p () (Poly Int) (PAdd (PMul (PConst sel_27) let82!p) (PMul (PSub (PConst 1) (PConst sel_27)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_28) let78!p) (PMul (PSub (PConst 1) (PConst sel_28)) let1!p)))
(define-fun let133!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let132!p let129!p) let125!p) let121!p) let117!p) let113!p) let109!p) let105!p) let101!p) let97!p) let93!p) let89!p) let85!p) let81!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let178!p () (Poly Int) (PAdd (PAdd let177!p let134!p) let77!p))
; native part
(assert (>= fresh_pf13_sub_bit13 0)) ; native 0
(assert (< fresh_pf13_sub_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf12_sub_bit12 0)) ; native 2
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf11_sub_bit11 0)) ; native 4
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf10_sub_bit10 0)) ; native 6
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf9_sub_bit9 0)) ; native 8
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf8_sub_bit8 0)) ; native 10
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf7_sub_bit7 0)) ; native 12
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf6_sub_bit6 0)) ; native 14
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf5_sub_bit5 0)) ; native 16
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf4_sub_bit4 0)) ; native 18
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf3_sub_bit3 0)) ; native 20
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf2_sub_bit2 0)) ; native 22
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf1_sub_bit1 0)) ; native 24
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf0_sub_bit0 0)) ; native 26
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf14_sub_bit14 0)) ; native 28
(assert (< fresh_pf14_sub_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert let225) ; native 30
(assert let223) ; native 31
(assert let221) ; native 32
(assert let219) ; native 33
(assert let217) ; native 34
(assert let215) ; native 35
(assert let213) ; native 36
(assert let211) ; native 37
(assert let209) ; native 38
(assert let207) ; native 39
(assert let205) ; native 40
(assert let203) ; native 41
(assert let201) ; native 42
(assert let199) ; native 43
(assert let197) ; native 44
(assert let195) ; native 45
(assert (not let76)) ; native 46
; selector definitions
(assert (= sel_1 (ite let175 1 0))) ; def sel_1
(assert (= sel_2 (ite let172 1 0))) ; def sel_2
(assert (= sel_3 (ite let169 1 0))) ; def sel_3
(assert (= sel_4 (ite let166 1 0))) ; def sel_4
(assert (= sel_5 (ite let163 1 0))) ; def sel_5
(assert (= sel_6 (ite let160 1 0))) ; def sel_6
(assert (= sel_7 (ite let157 1 0))) ; def sel_7
(assert (= sel_8 (ite let154 1 0))) ; def sel_8
(assert (= sel_9 (ite let151 1 0))) ; def sel_9
(assert (= sel_10 (ite let148 1 0))) ; def sel_10
(assert (= sel_11 (ite let145 1 0))) ; def sel_11
(assert (= sel_12 (ite let142 1 0))) ; def sel_12
(assert (= sel_13 (ite let139 1 0))) ; def sel_13
(assert (= sel_14 (ite let136 1 0))) ; def sel_14
(assert (= sel_15 (ite let131 1 0))) ; def sel_15
(assert (= sel_16 (ite let128 1 0))) ; def sel_16
(assert (= sel_17 (ite let124 1 0))) ; def sel_17
(assert (= sel_18 (ite let120 1 0))) ; def sel_18
(assert (= sel_19 (ite let116 1 0))) ; def sel_19
(assert (= sel_20 (ite let112 1 0))) ; def sel_20
(assert (= sel_21 (ite let108 1 0))) ; def sel_21
(assert (= sel_22 (ite let104 1 0))) ; def sel_22
(assert (= sel_23 (ite let100 1 0))) ; def sel_23
(assert (= sel_24 (ite let96 1 0))) ; def sel_24
(assert (= sel_25 (ite let92 1 0))) ; def sel_25
(assert (= sel_26 (ite let88 1 0))) ; def sel_26
(assert (= sel_27 (ite let84 1 0))) ; def sel_27
(assert (= sel_28 (ite let80 1 0))) ; def sel_28
; algebraic part
(assert (eqmodP1 let224!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let222!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let220!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let218!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let216!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let214!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let212!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let210!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let208!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let206!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let204!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let202!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let200!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let198!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let196!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let194!p let178!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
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
