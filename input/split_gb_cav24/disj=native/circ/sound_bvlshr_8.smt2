; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvlshr_8.smt2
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
(declare-fun fresh_pf2_shift_bit0 () Int)
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 8) b)
(define-fun let5 () (_ BitVec 8) a)
(define-fun let6 () (_ BitVec 8) (bvlshr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf9_shift_bit7)
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let47 () Int 128)
(define-fun let48 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let2 let1))
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () Int 64)
(define-fun let53 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let54 () Bool (= let53 let3))
(define-fun let55 () Int (ite let54 let2 let1))
(define-fun let56 () Int (* let55 let52))
(define-fun let57 () Int 32)
(define-fun let58 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let59 () Bool (= let58 let3))
(define-fun let60 () Int (ite let59 let2 let1))
(define-fun let61 () Int (* let60 let57))
(define-fun let62 () Int 16)
(define-fun let63 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let64 () Bool (= let63 let3))
(define-fun let65 () Int (ite let64 let2 let1))
(define-fun let66 () Int (* let65 let62))
(define-fun let67 () Int 8)
(define-fun let68 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let2 let1))
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Int 4)
(define-fun let73 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let2 let1))
(define-fun let76 () Int (* let75 let72))
(define-fun let77 () Int 2)
(define-fun let78 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let79 () Bool (= let78 let3))
(define-fun let80 () Int (ite let79 let2 let1))
(define-fun let81 () Int (* let80 let77))
(define-fun let82 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let2 let1))
(define-fun let85 () Int (+ let84 let81 let76 let71 let66 let61 let56 let51))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (* let85 let77))
(define-fun let88 () Int (+ let87 let86))
(define-fun let89 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let2 let1))
(define-fun let92 () Int (* let91 let88))
(define-fun let93 () Int (+ let92 let85))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (* let93 let72))
(define-fun let96 () Int (+ let95 let94))
(define-fun let97 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let2 let1))
(define-fun let100 () Int (* let99 let96))
(define-fun let101 () Int (+ let100 let93))
(define-fun let102 () Int (- let101))
(define-fun let103 () Int (* let101 let62))
(define-fun let104 () Int (+ let103 let102))
(define-fun let105 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let106 () Bool (= let105 let3))
(define-fun let107 () Int (ite let106 let2 let1))
(define-fun let108 () Int (* let107 let104))
(define-fun let109 () Int (+ let108 let101))
(define-fun let110 () Int (- let109))
(define-fun let111 () Int fresh_pf1_is_zero)
(define-fun let112 () Int (- let111))
(define-fun let113 () Int (+ let112 let2))
(define-fun let114 () Int (* let113 let110))
(define-fun let115 () Int (+ let114 let109))
(define-fun let116 () Int 16384)
(define-fun let117 () Int fresh_pf16_shift_bit14)
(define-fun let118 () Int (* let117 let116))
(define-fun let119 () Int 8192)
(define-fun let120 () Int fresh_pf15_shift_bit13)
(define-fun let121 () Int (* let120 let119))
(define-fun let122 () Int 4096)
(define-fun let123 () Int fresh_pf14_shift_bit12)
(define-fun let124 () Int (* let123 let122))
(define-fun let125 () Int 2048)
(define-fun let126 () Int fresh_pf13_shift_bit11)
(define-fun let127 () Int (* let126 let125))
(define-fun let128 () Int 1024)
(define-fun let129 () Int fresh_pf12_shift_bit10)
(define-fun let130 () Int (* let129 let128))
(define-fun let131 () Int 512)
(define-fun let132 () Int fresh_pf11_shift_bit9)
(define-fun let133 () Int (* let132 let131))
(define-fun let134 () Int 256)
(define-fun let135 () Int fresh_pf10_shift_bit8)
(define-fun let136 () Int (* let135 let134))
(define-fun let137 () Int (* let41 let47))
(define-fun let138 () Int (* let36 let52))
(define-fun let139 () Int (* let31 let57))
(define-fun let140 () Int (* let26 let62))
(define-fun let141 () Int (* let21 let67))
(define-fun let142 () Int (* let16 let72))
(define-fun let143 () Int (* let11 let77))
(define-fun let144 () Int (+ let0 let143 let142 let141 let140 let139 let138 let137 let136 let133 let130 let127 let124 let121 let118))
(define-fun let145 () Bool (= (mod (- let144 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let117 let117))
(define-fun let147 () Bool (= (mod (- let146 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let120 let120))
(define-fun let149 () Bool (= (mod (- let148 let120) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let123 let123))
(define-fun let151 () Bool (= (mod (- let150 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let126 let126))
(define-fun let153 () Bool (= (mod (- let152 let126) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let129 let129))
(define-fun let155 () Bool (= (mod (- let154 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let132 let132))
(define-fun let157 () Bool (= (mod (- let156 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let135 let135))
(define-fun let159 () Bool (= (mod (- let158 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let41 let41))
(define-fun let161 () Bool (= (mod (- let160 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let36 let36))
(define-fun let163 () Bool (= (mod (- let162 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let31 let31))
(define-fun let165 () Bool (= (mod (- let164 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let26 let26))
(define-fun let167 () Bool (= (mod (- let166 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let21 let21))
(define-fun let169 () Bool (= (mod (- let168 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let16 let16))
(define-fun let171 () Bool (= (mod (- let170 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let11 let11))
(define-fun let173 () Bool (= (mod (- let172 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let0 let0))
(define-fun let175 () Bool (= (mod (- let174 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let177 () Bool (= let176 let3))
(define-fun let178 () Int (ite let177 let2 let1))
(define-fun let179 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let180 () Bool (= let179 let3))
(define-fun let181 () Int (ite let180 let2 let1))
(define-fun let182 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let183 () Bool (= let182 let3))
(define-fun let184 () Int (ite let183 let2 let1))
(define-fun let185 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let186 () Bool (= let185 let3))
(define-fun let187 () Int (ite let186 let2 let1))
(define-fun let188 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let2 let1))
(define-fun let191 () Int (+ let190 let187 let184 let181 let178))
(define-fun let192 () Int (* let111 let191))
(define-fun let193 () Bool (= (mod (- let192 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int fresh_pf0_is_zero_inv)
(define-fun let195 () Int (* let194 let191))
(define-fun let196 () Bool (= (mod (- let195 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Bool (and let196 let193 let175 let173 let171 let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145))
(define-fun let198 () Bool (=> let197 let46))
(define-fun let199 () Bool (not let198))
(define-fun let194!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let187!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let184!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let181!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let178!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let191!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let190!p let187!p) let184!p) let181!p) let178!p))
(define-fun let195!p () (Poly Int) (PMul let194!p let191!p))
(define-fun let111!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let112!p () (Poly Int) (PNeg let111!p))
(define-fun let113!p () (Poly Int) (PAdd let112!p let2!p))
(define-fun let192!p () (Poly Int) (PMul let111!p let191!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let174!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let172!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let170!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let168!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let166!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let164!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let162!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let160!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let158!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let156!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let154!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let126!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let152!p () (Poly Int) (PMul let126!p let126!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let150!p () (Poly Int) (PMul let123!p let123!p))
(define-fun let120!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let148!p () (Poly Int) (PMul let120!p let120!p))
(define-fun let117!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let146!p () (Poly Int) (PMul let117!p let117!p))
(define-fun let77!p () (Poly Int) (PConst 2))
(define-fun let143!p () (Poly Int) (PMul let11!p let77!p))
(define-fun let72!p () (Poly Int) (PConst 4))
(define-fun let142!p () (Poly Int) (PMul let16!p let72!p))
(define-fun let67!p () (Poly Int) (PConst 8))
(define-fun let141!p () (Poly Int) (PMul let21!p let67!p))
(define-fun let62!p () (Poly Int) (PConst 16))
(define-fun let140!p () (Poly Int) (PMul let26!p let62!p))
(define-fun let57!p () (Poly Int) (PConst 32))
(define-fun let139!p () (Poly Int) (PMul let31!p let57!p))
(define-fun let52!p () (Poly Int) (PConst 64))
(define-fun let138!p () (Poly Int) (PMul let36!p let52!p))
(define-fun let47!p () (Poly Int) (PConst 128))
(define-fun let137!p () (Poly Int) (PMul let41!p let47!p))
(define-fun let134!p () (Poly Int) (PConst 256))
(define-fun let136!p () (Poly Int) (PMul let135!p let134!p))
(define-fun let131!p () (Poly Int) (PConst 512))
(define-fun let133!p () (Poly Int) (PMul let132!p let131!p))
(define-fun let128!p () (Poly Int) (PConst 1024))
(define-fun let130!p () (Poly Int) (PMul let129!p let128!p))
(define-fun let125!p () (Poly Int) (PConst 2048))
(define-fun let127!p () (Poly Int) (PMul let126!p let125!p))
(define-fun let122!p () (Poly Int) (PConst 4096))
(define-fun let124!p () (Poly Int) (PMul let123!p let122!p))
(define-fun let119!p () (Poly Int) (PConst 8192))
(define-fun let121!p () (Poly Int) (PMul let120!p let119!p))
(define-fun let116!p () (Poly Int) (PConst 16384))
(define-fun let118!p () (Poly Int) (PMul let117!p let116!p))
(define-fun let144!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let143!p) let142!p) let141!p) let140!p) let139!p) let138!p) let137!p) let136!p) let133!p) let130!p) let127!p) let124!p) let121!p) let118!p))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let80!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let81!p () (Poly Int) (PMul let80!p let77!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let76!p () (Poly Int) (PMul let75!p let72!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
(define-fun let65!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let66!p () (Poly Int) (PMul let65!p let62!p))
(define-fun let60!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let61!p () (Poly Int) (PMul let60!p let57!p))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let56!p () (Poly Int) (PMul let55!p let52!p))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
(define-fun let85!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let84!p let81!p) let76!p) let71!p) let66!p) let61!p) let56!p) let51!p))
(define-fun let87!p () (Poly Int) (PMul let85!p let77!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let88!p () (Poly Int) (PAdd let87!p let86!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let88!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let85!p))
(define-fun let95!p () (Poly Int) (PMul let93!p let72!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let96!p () (Poly Int) (PAdd let95!p let94!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let96!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let93!p))
(define-fun let103!p () (Poly Int) (PMul let101!p let62!p))
(define-fun let102!p () (Poly Int) (PNeg let101!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let102!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let104!p))
(define-fun let109!p () (Poly Int) (PAdd let108!p let101!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let114!p () (Poly Int) (PMul let113!p let110!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let109!p))
; native part
(assert (>= fresh_pf2_shift_bit0 0)) ; native 0
(assert (< fresh_pf2_shift_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf3_shift_bit1 0)) ; native 2
(assert (< fresh_pf3_shift_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf4_shift_bit2 0)) ; native 4
(assert (< fresh_pf4_shift_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf5_shift_bit3 0)) ; native 6
(assert (< fresh_pf5_shift_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_shift_bit4 0)) ; native 8
(assert (< fresh_pf6_shift_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf7_shift_bit5 0)) ; native 10
(assert (< fresh_pf7_shift_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf8_shift_bit6 0)) ; native 12
(assert (< fresh_pf8_shift_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf9_shift_bit7 0)) ; native 14
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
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
(assert let196) ; native 34
(assert let193) ; native 35
(assert let175) ; native 36
(assert let173) ; native 37
(assert let171) ; native 38
(assert let169) ; native 39
(assert let167) ; native 40
(assert let165) ; native 41
(assert let163) ; native 42
(assert let161) ; native 43
(assert let159) ; native 44
(assert let157) ; native 45
(assert let155) ; native 46
(assert let153) ; native 47
(assert let151) ; native 48
(assert let149) ; native 49
(assert let147) ; native 50
(assert let145) ; native 51
(assert (not let46)) ; native 52
; selector definitions
(assert (= sel_1 (ite let189 1 0))) ; def sel_1
(assert (= sel_2 (ite let186 1 0))) ; def sel_2
(assert (= sel_3 (ite let183 1 0))) ; def sel_3
(assert (= sel_4 (ite let180 1 0))) ; def sel_4
(assert (= sel_5 (ite let177 1 0))) ; def sel_5
(assert (= sel_6 (ite let106 1 0))) ; def sel_6
(assert (= sel_7 (ite let98 1 0))) ; def sel_7
(assert (= sel_8 (ite let90 1 0))) ; def sel_8
(assert (= sel_9 (ite let83 1 0))) ; def sel_9
(assert (= sel_10 (ite let79 1 0))) ; def sel_10
(assert (= sel_11 (ite let74 1 0))) ; def sel_11
(assert (= sel_12 (ite let69 1 0))) ; def sel_12
(assert (= sel_13 (ite let64 1 0))) ; def sel_13
(assert (= sel_14 (ite let59 1 0))) ; def sel_14
(assert (= sel_15 (ite let54 1 0))) ; def sel_15
(assert (= sel_16 (ite let49 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let195!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let192!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let174!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let172!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let170!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let168!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let166!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let164!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let162!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let160!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let158!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let156!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let154!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let152!p let126!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let150!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let148!p let120!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let146!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let144!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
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
