; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvadd_13.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 15/15/15/15 disj 0/0/0/0 neg 1/0/1/0 other 28/0/28/0; selectors 26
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
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun b () (_ BitVec 13))
(declare-fun a () (_ BitVec 13))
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
(declare-fun fresh_pf13_sum_bit13 () Int)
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
(define-fun let0 () Int fresh_pf12_sum_bit12)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 13) b)
(define-fun let5 () (_ BitVec 13) a)
(define-fun let6 () (_ BitVec 13) (bvadd let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 12 12) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf11_sum_bit11)
(define-fun let12 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf10_sum_bit10)
(define-fun let17 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf9_sum_bit9)
(define-fun let22 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf8_sum_bit8)
(define-fun let27 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_sum_bit7)
(define-fun let32 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf6_sum_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf5_sum_bit5)
(define-fun let42 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf4_sum_bit4)
(define-fun let47 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf3_sum_bit3)
(define-fun let52 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf2_sum_bit2)
(define-fun let57 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf1_sum_bit1)
(define-fun let62 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int fresh_pf0_sum_bit0)
(define-fun let67 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let68 () Bool (= let67 let3))
(define-fun let69 () Int (ite let68 let2 let1))
(define-fun let70 () Bool (= (mod (- let69 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Bool (and let70 let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let72 () Int 4096)
(define-fun let73 () (_ BitVec 1) ((_ extract 12 12) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let72 let1))
(define-fun let76 () Int 2048)
(define-fun let77 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let76 let1))
(define-fun let80 () Int 1024)
(define-fun let81 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let80 let1))
(define-fun let84 () Int 512)
(define-fun let85 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let84 let1))
(define-fun let88 () Int 256)
(define-fun let89 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let88 let1))
(define-fun let92 () Int 128)
(define-fun let93 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let92 let1))
(define-fun let96 () Int 64)
(define-fun let97 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let96 let1))
(define-fun let100 () Int 32)
(define-fun let101 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let102 () Bool (= let101 let3))
(define-fun let103 () Int (ite let102 let100 let1))
(define-fun let104 () Int 16)
(define-fun let105 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let106 () Bool (= let105 let3))
(define-fun let107 () Int (ite let106 let104 let1))
(define-fun let108 () Int 8)
(define-fun let109 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let108 let1))
(define-fun let112 () Int 4)
(define-fun let113 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let114 () Bool (= let113 let3))
(define-fun let115 () Int (ite let114 let112 let1))
(define-fun let116 () Int 2)
(define-fun let117 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let116 let1))
(define-fun let120 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let2 let1))
(define-fun let123 () Int (+ let122 let119 let115 let111 let107 let103 let99 let95 let91 let87 let83 let79 let75))
(define-fun let124 () (_ BitVec 1) ((_ extract 12 12) let5))
(define-fun let125 () Bool (= let124 let3))
(define-fun let126 () Int (ite let125 let72 let1))
(define-fun let127 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let128 () Bool (= let127 let3))
(define-fun let129 () Int (ite let128 let76 let1))
(define-fun let130 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let131 () Bool (= let130 let3))
(define-fun let132 () Int (ite let131 let80 let1))
(define-fun let133 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let134 () Bool (= let133 let3))
(define-fun let135 () Int (ite let134 let84 let1))
(define-fun let136 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let137 () Bool (= let136 let3))
(define-fun let138 () Int (ite let137 let88 let1))
(define-fun let139 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let140 () Bool (= let139 let3))
(define-fun let141 () Int (ite let140 let92 let1))
(define-fun let142 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let143 () Bool (= let142 let3))
(define-fun let144 () Int (ite let143 let96 let1))
(define-fun let145 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let146 () Bool (= let145 let3))
(define-fun let147 () Int (ite let146 let100 let1))
(define-fun let148 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let149 () Bool (= let148 let3))
(define-fun let150 () Int (ite let149 let104 let1))
(define-fun let151 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let152 () Bool (= let151 let3))
(define-fun let153 () Int (ite let152 let108 let1))
(define-fun let154 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let155 () Bool (= let154 let3))
(define-fun let156 () Int (ite let155 let112 let1))
(define-fun let157 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let158 () Bool (= let157 let3))
(define-fun let159 () Int (ite let158 let116 let1))
(define-fun let160 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let161 () Bool (= let160 let3))
(define-fun let162 () Int (ite let161 let2 let1))
(define-fun let163 () Int (+ let162 let159 let156 let153 let150 let147 let144 let141 let138 let135 let132 let129 let126))
(define-fun let164 () Int (+ let163 let123))
(define-fun let165 () Int 8192)
(define-fun let166 () Int fresh_pf13_sum_bit13)
(define-fun let167 () Int (* let166 let165))
(define-fun let168 () Int (* let0 let72))
(define-fun let169 () Int (* let11 let76))
(define-fun let170 () Int (* let16 let80))
(define-fun let171 () Int (* let21 let84))
(define-fun let172 () Int (* let26 let88))
(define-fun let173 () Int (* let31 let92))
(define-fun let174 () Int (* let36 let96))
(define-fun let175 () Int (* let41 let100))
(define-fun let176 () Int (* let46 let104))
(define-fun let177 () Int (* let51 let108))
(define-fun let178 () Int (* let56 let112))
(define-fun let179 () Int (* let61 let116))
(define-fun let180 () Int (+ let66 let179 let178 let177 let176 let175 let174 let173 let172 let171 let170 let169 let168 let167))
(define-fun let181 () Bool (= (mod (- let180 let164) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let166 let166))
(define-fun let183 () Bool (= (mod (- let182 let166) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let0 let0))
(define-fun let185 () Bool (= (mod (- let184 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let11 let11))
(define-fun let187 () Bool (= (mod (- let186 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let16 let16))
(define-fun let189 () Bool (= (mod (- let188 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let21 let21))
(define-fun let191 () Bool (= (mod (- let190 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let26 let26))
(define-fun let193 () Bool (= (mod (- let192 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let31 let31))
(define-fun let195 () Bool (= (mod (- let194 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let36 let36))
(define-fun let197 () Bool (= (mod (- let196 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let41 let41))
(define-fun let199 () Bool (= (mod (- let198 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let46 let46))
(define-fun let201 () Bool (= (mod (- let200 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let51 let51))
(define-fun let203 () Bool (= (mod (- let202 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let56 let56))
(define-fun let205 () Bool (= (mod (- let204 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let61 let61))
(define-fun let207 () Bool (= (mod (- let206 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Int (* let66 let66))
(define-fun let209 () Bool (= (mod (- let208 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Bool (and let209 let207 let205 let203 let201 let199 let197 let195 let193 let191 let189 let187 let185 let183 let181))
(define-fun let211 () Bool (=> let210 let71))
(define-fun let212 () Bool (not let211))
(define-fun let66!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let208!p () (Poly Int) (PMul let66!p let66!p))
(define-fun let61!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let206!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let204!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let202!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let200!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let198!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let196!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let194!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let192!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let190!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let188!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let186!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let184!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let166!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let182!p () (Poly Int) (PMul let166!p let166!p))
(define-fun let116!p () (Poly Int) (PConst 2))
(define-fun let179!p () (Poly Int) (PMul let61!p let116!p))
(define-fun let112!p () (Poly Int) (PConst 4))
(define-fun let178!p () (Poly Int) (PMul let56!p let112!p))
(define-fun let108!p () (Poly Int) (PConst 8))
(define-fun let177!p () (Poly Int) (PMul let51!p let108!p))
(define-fun let104!p () (Poly Int) (PConst 16))
(define-fun let176!p () (Poly Int) (PMul let46!p let104!p))
(define-fun let100!p () (Poly Int) (PConst 32))
(define-fun let175!p () (Poly Int) (PMul let41!p let100!p))
(define-fun let96!p () (Poly Int) (PConst 64))
(define-fun let174!p () (Poly Int) (PMul let36!p let96!p))
(define-fun let92!p () (Poly Int) (PConst 128))
(define-fun let173!p () (Poly Int) (PMul let31!p let92!p))
(define-fun let88!p () (Poly Int) (PConst 256))
(define-fun let172!p () (Poly Int) (PMul let26!p let88!p))
(define-fun let84!p () (Poly Int) (PConst 512))
(define-fun let171!p () (Poly Int) (PMul let21!p let84!p))
(define-fun let80!p () (Poly Int) (PConst 1024))
(define-fun let170!p () (Poly Int) (PMul let16!p let80!p))
(define-fun let76!p () (Poly Int) (PConst 2048))
(define-fun let169!p () (Poly Int) (PMul let11!p let76!p))
(define-fun let72!p () (Poly Int) (PConst 4096))
(define-fun let168!p () (Poly Int) (PMul let0!p let72!p))
(define-fun let165!p () (Poly Int) (PConst 8192))
(define-fun let167!p () (Poly Int) (PMul let166!p let165!p))
(define-fun let180!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let66!p let179!p) let178!p) let177!p) let176!p) let175!p) let174!p) let173!p) let172!p) let171!p) let170!p) let169!p) let168!p) let167!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let162!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let159!p () (Poly Int) (PAdd (PMul (PConst sel_2) let116!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let156!p () (Poly Int) (PAdd (PMul (PConst sel_3) let112!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let153!p () (Poly Int) (PAdd (PMul (PConst sel_4) let108!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let150!p () (Poly Int) (PAdd (PMul (PConst sel_5) let104!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let147!p () (Poly Int) (PAdd (PMul (PConst sel_6) let100!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let144!p () (Poly Int) (PAdd (PMul (PConst sel_7) let96!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let141!p () (Poly Int) (PAdd (PMul (PConst sel_8) let92!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let138!p () (Poly Int) (PAdd (PMul (PConst sel_9) let88!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let135!p () (Poly Int) (PAdd (PMul (PConst sel_10) let84!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let132!p () (Poly Int) (PAdd (PMul (PConst sel_11) let80!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_12) let76!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let126!p () (Poly Int) (PAdd (PMul (PConst sel_13) let72!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let163!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let162!p let159!p) let156!p) let153!p) let150!p) let147!p) let144!p) let141!p) let138!p) let135!p) let132!p) let129!p) let126!p))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_15) let116!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_16) let112!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_17) let108!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_18) let104!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_19) let100!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_20) let96!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_21) let92!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_22) let88!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_23) let84!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_24) let80!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_25) let76!p) (PMul (PSub (PConst 1) (PConst sel_25)) let1!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_26) let72!p) (PMul (PSub (PConst 1) (PConst sel_26)) let1!p)))
(define-fun let123!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let122!p let119!p) let115!p) let111!p) let107!p) let103!p) let99!p) let95!p) let91!p) let87!p) let83!p) let79!p) let75!p))
(define-fun let164!p () (Poly Int) (PAdd let163!p let123!p))
; native part
(assert (>= fresh_pf12_sum_bit12 0)) ; native 0
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf11_sum_bit11 0)) ; native 2
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf10_sum_bit10 0)) ; native 4
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf9_sum_bit9 0)) ; native 6
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf8_sum_bit8 0)) ; native 8
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf7_sum_bit7 0)) ; native 10
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf6_sum_bit6 0)) ; native 12
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf5_sum_bit5 0)) ; native 14
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf4_sum_bit4 0)) ; native 16
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf3_sum_bit3 0)) ; native 18
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf2_sum_bit2 0)) ; native 20
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf1_sum_bit1 0)) ; native 22
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf0_sum_bit0 0)) ; native 24
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf13_sum_bit13 0)) ; native 26
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert let209) ; native 28
(assert let207) ; native 29
(assert let205) ; native 30
(assert let203) ; native 31
(assert let201) ; native 32
(assert let199) ; native 33
(assert let197) ; native 34
(assert let195) ; native 35
(assert let193) ; native 36
(assert let191) ; native 37
(assert let189) ; native 38
(assert let187) ; native 39
(assert let185) ; native 40
(assert let183) ; native 41
(assert let181) ; native 42
(assert (not let71)) ; native 43
; selector definitions
(assert (= sel_1 (ite let161 1 0))) ; def sel_1
(assert (= sel_2 (ite let158 1 0))) ; def sel_2
(assert (= sel_3 (ite let155 1 0))) ; def sel_3
(assert (= sel_4 (ite let152 1 0))) ; def sel_4
(assert (= sel_5 (ite let149 1 0))) ; def sel_5
(assert (= sel_6 (ite let146 1 0))) ; def sel_6
(assert (= sel_7 (ite let143 1 0))) ; def sel_7
(assert (= sel_8 (ite let140 1 0))) ; def sel_8
(assert (= sel_9 (ite let137 1 0))) ; def sel_9
(assert (= sel_10 (ite let134 1 0))) ; def sel_10
(assert (= sel_11 (ite let131 1 0))) ; def sel_11
(assert (= sel_12 (ite let128 1 0))) ; def sel_12
(assert (= sel_13 (ite let125 1 0))) ; def sel_13
(assert (= sel_14 (ite let121 1 0))) ; def sel_14
(assert (= sel_15 (ite let118 1 0))) ; def sel_15
(assert (= sel_16 (ite let114 1 0))) ; def sel_16
(assert (= sel_17 (ite let110 1 0))) ; def sel_17
(assert (= sel_18 (ite let106 1 0))) ; def sel_18
(assert (= sel_19 (ite let102 1 0))) ; def sel_19
(assert (= sel_20 (ite let98 1 0))) ; def sel_20
(assert (= sel_21 (ite let94 1 0))) ; def sel_21
(assert (= sel_22 (ite let90 1 0))) ; def sel_22
(assert (= sel_23 (ite let86 1 0))) ; def sel_23
(assert (= sel_24 (ite let82 1 0))) ; def sel_24
(assert (= sel_25 (ite let78 1 0))) ; def sel_25
(assert (= sel_26 (ite let74 1 0))) ; def sel_26
; algebraic part
(assert (eqmodP1 let208!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let206!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let204!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let202!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let200!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let198!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let196!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let194!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let192!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let190!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let188!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let186!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let184!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let182!p let166!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let180!p let164!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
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
(check-sat)
(exit)
