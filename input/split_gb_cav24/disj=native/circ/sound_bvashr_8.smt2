; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_8.smt2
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
(define-fun let6 () (_ BitVec 8) (bvashr let5 let4))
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
(define-fun let47 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let48 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let2 let1))
(define-fun let51 () Int (- let50))
(define-fun let52 () Int 2)
(define-fun let53 () Int (* let50 let52))
(define-fun let54 () Int (+ let53 let51))
(define-fun let55 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let56 () Bool (= let55 let3))
(define-fun let57 () Int (ite let56 let2 let1))
(define-fun let58 () Int (* let57 let54))
(define-fun let59 () Int (+ let58 let50))
(define-fun let60 () Int (- let59))
(define-fun let61 () Int 4)
(define-fun let62 () Int (* let59 let61))
(define-fun let63 () Int (+ let62 let60))
(define-fun let64 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let2 let1))
(define-fun let67 () Int (* let66 let63))
(define-fun let68 () Int (+ let67 let59))
(define-fun let69 () Int (- let68))
(define-fun let70 () Int 16)
(define-fun let71 () Int (* let68 let70))
(define-fun let72 () Int (+ let71 let69))
(define-fun let73 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let2 let1))
(define-fun let76 () Int (* let75 let72))
(define-fun let77 () Int (+ let76 let68))
(define-fun let78 () Int (+ let77 let47))
(define-fun let79 () Int (* let50 let78))
(define-fun let80 () Int 128)
(define-fun let81 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let2 let1))
(define-fun let84 () Int (* let83 let80))
(define-fun let85 () Int 64)
(define-fun let86 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let87 () Bool (= let86 let3))
(define-fun let88 () Int (ite let87 let2 let1))
(define-fun let89 () Int (* let88 let85))
(define-fun let90 () Int 32)
(define-fun let91 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let2 let1))
(define-fun let94 () Int (* let93 let90))
(define-fun let95 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let96 () Bool (= let95 let3))
(define-fun let97 () Int (ite let96 let2 let1))
(define-fun let98 () Int (* let97 let70))
(define-fun let99 () Int 8)
(define-fun let100 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let2 let1))
(define-fun let103 () Int (* let102 let99))
(define-fun let104 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let105 () Bool (= let104 let3))
(define-fun let106 () Int (ite let105 let2 let1))
(define-fun let107 () Int (* let106 let61))
(define-fun let108 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let2 let1))
(define-fun let111 () Int (* let110 let52))
(define-fun let112 () Int (+ let50 let111 let107 let103 let98 let94 let89 let84))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (* let112 let52))
(define-fun let115 () Int (+ let114 let113))
(define-fun let116 () Int (* let57 let115))
(define-fun let117 () Int (+ let116 let112))
(define-fun let118 () Int (- let117))
(define-fun let119 () Int (* let117 let61))
(define-fun let120 () Int (+ let119 let118))
(define-fun let121 () Int (* let66 let120))
(define-fun let122 () Int (+ let121 let117))
(define-fun let123 () Int (- let122))
(define-fun let124 () Int (* let122 let70))
(define-fun let125 () Int (+ let124 let123))
(define-fun let126 () Int (* let75 let125))
(define-fun let127 () Int (+ let126 let122))
(define-fun let128 () Int (+ let127 let79))
(define-fun let129 () Int (- let128))
(define-fun let130 () Int 255)
(define-fun let131 () Int (* let50 let130))
(define-fun let132 () Int (+ let131 let129))
(define-fun let133 () Int fresh_pf1_is_zero)
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (+ let134 let2))
(define-fun let136 () Int (* let135 let132))
(define-fun let137 () Int (+ let136 let128))
(define-fun let138 () Int 16384)
(define-fun let139 () Int fresh_pf16_shift_bit14)
(define-fun let140 () Int (* let139 let138))
(define-fun let141 () Int 8192)
(define-fun let142 () Int fresh_pf15_shift_bit13)
(define-fun let143 () Int (* let142 let141))
(define-fun let144 () Int 4096)
(define-fun let145 () Int fresh_pf14_shift_bit12)
(define-fun let146 () Int (* let145 let144))
(define-fun let147 () Int 2048)
(define-fun let148 () Int fresh_pf13_shift_bit11)
(define-fun let149 () Int (* let148 let147))
(define-fun let150 () Int 1024)
(define-fun let151 () Int fresh_pf12_shift_bit10)
(define-fun let152 () Int (* let151 let150))
(define-fun let153 () Int 512)
(define-fun let154 () Int fresh_pf11_shift_bit9)
(define-fun let155 () Int (* let154 let153))
(define-fun let156 () Int 256)
(define-fun let157 () Int fresh_pf10_shift_bit8)
(define-fun let158 () Int (* let157 let156))
(define-fun let159 () Int (* let41 let80))
(define-fun let160 () Int (* let36 let85))
(define-fun let161 () Int (* let31 let90))
(define-fun let162 () Int (* let26 let70))
(define-fun let163 () Int (* let21 let99))
(define-fun let164 () Int (* let16 let61))
(define-fun let165 () Int (* let11 let52))
(define-fun let166 () Int (+ let0 let165 let164 let163 let162 let161 let160 let159 let158 let155 let152 let149 let146 let143 let140))
(define-fun let167 () Bool (= (mod (- let166 let137) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let139 let139))
(define-fun let169 () Bool (= (mod (- let168 let139) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let142 let142))
(define-fun let171 () Bool (= (mod (- let170 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let145 let145))
(define-fun let173 () Bool (= (mod (- let172 let145) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let148 let148))
(define-fun let175 () Bool (= (mod (- let174 let148) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let151 let151))
(define-fun let177 () Bool (= (mod (- let176 let151) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let154 let154))
(define-fun let179 () Bool (= (mod (- let178 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let157 let157))
(define-fun let181 () Bool (= (mod (- let180 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let41 let41))
(define-fun let183 () Bool (= (mod (- let182 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let36 let36))
(define-fun let185 () Bool (= (mod (- let184 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let31 let31))
(define-fun let187 () Bool (= (mod (- let186 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let26 let26))
(define-fun let189 () Bool (= (mod (- let188 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let21 let21))
(define-fun let191 () Bool (= (mod (- let190 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let16 let16))
(define-fun let193 () Bool (= (mod (- let192 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let11 let11))
(define-fun let195 () Bool (= (mod (- let194 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let0 let0))
(define-fun let197 () Bool (= (mod (- let196 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let199 () Bool (= let198 let3))
(define-fun let200 () Int (ite let199 let2 let1))
(define-fun let201 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let202 () Bool (= let201 let3))
(define-fun let203 () Int (ite let202 let2 let1))
(define-fun let204 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let205 () Bool (= let204 let3))
(define-fun let206 () Int (ite let205 let2 let1))
(define-fun let207 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let208 () Bool (= let207 let3))
(define-fun let209 () Int (ite let208 let2 let1))
(define-fun let210 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let211 () Bool (= let210 let3))
(define-fun let212 () Int (ite let211 let2 let1))
(define-fun let213 () Int (+ let212 let209 let206 let203 let200))
(define-fun let214 () Int (* let133 let213))
(define-fun let215 () Bool (= (mod (- let214 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Int fresh_pf0_is_zero_inv)
(define-fun let217 () Int (* let216 let213))
(define-fun let218 () Bool (= (mod (- let217 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Bool (and let218 let215 let197 let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169 let167))
(define-fun let220 () Bool (=> let219 let46))
(define-fun let221 () Bool (not let220))
(define-fun let216!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let212!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let206!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let203!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let200!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let213!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd let212!p let209!p) let206!p) let203!p) let200!p))
(define-fun let217!p () (Poly Int) (PMul let216!p let213!p))
(define-fun let133!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let135!p () (Poly Int) (PAdd let134!p let2!p))
(define-fun let214!p () (Poly Int) (PMul let133!p let213!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let196!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let194!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let192!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let190!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let188!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let186!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let184!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let182!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let157!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let180!p () (Poly Int) (PMul let157!p let157!p))
(define-fun let154!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let178!p () (Poly Int) (PMul let154!p let154!p))
(define-fun let151!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let176!p () (Poly Int) (PMul let151!p let151!p))
(define-fun let148!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let174!p () (Poly Int) (PMul let148!p let148!p))
(define-fun let145!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let172!p () (Poly Int) (PMul let145!p let145!p))
(define-fun let142!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let170!p () (Poly Int) (PMul let142!p let142!p))
(define-fun let139!p () (Poly Int) (PConst fresh_pf16_shift_bit14))
(define-fun let168!p () (Poly Int) (PMul let139!p let139!p))
(define-fun let52!p () (Poly Int) (PConst 2))
(define-fun let165!p () (Poly Int) (PMul let11!p let52!p))
(define-fun let61!p () (Poly Int) (PConst 4))
(define-fun let164!p () (Poly Int) (PMul let16!p let61!p))
(define-fun let99!p () (Poly Int) (PConst 8))
(define-fun let163!p () (Poly Int) (PMul let21!p let99!p))
(define-fun let70!p () (Poly Int) (PConst 16))
(define-fun let162!p () (Poly Int) (PMul let26!p let70!p))
(define-fun let90!p () (Poly Int) (PConst 32))
(define-fun let161!p () (Poly Int) (PMul let31!p let90!p))
(define-fun let85!p () (Poly Int) (PConst 64))
(define-fun let160!p () (Poly Int) (PMul let36!p let85!p))
(define-fun let80!p () (Poly Int) (PConst 128))
(define-fun let159!p () (Poly Int) (PMul let41!p let80!p))
(define-fun let156!p () (Poly Int) (PConst 256))
(define-fun let158!p () (Poly Int) (PMul let157!p let156!p))
(define-fun let153!p () (Poly Int) (PConst 512))
(define-fun let155!p () (Poly Int) (PMul let154!p let153!p))
(define-fun let150!p () (Poly Int) (PConst 1024))
(define-fun let152!p () (Poly Int) (PMul let151!p let150!p))
(define-fun let147!p () (Poly Int) (PConst 2048))
(define-fun let149!p () (Poly Int) (PMul let148!p let147!p))
(define-fun let144!p () (Poly Int) (PConst 4096))
(define-fun let146!p () (Poly Int) (PMul let145!p let144!p))
(define-fun let141!p () (Poly Int) (PConst 8192))
(define-fun let143!p () (Poly Int) (PMul let142!p let141!p))
(define-fun let138!p () (Poly Int) (PConst 16384))
(define-fun let140!p () (Poly Int) (PMul let139!p let138!p))
(define-fun let166!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let165!p) let164!p) let163!p) let162!p) let161!p) let160!p) let159!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let130!p () (Poly Int) (PConst 255))
(define-fun let131!p () (Poly Int) (PMul let50!p let130!p))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let57!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let111!p () (Poly Int) (PMul let110!p let52!p))
(define-fun let106!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let107!p () (Poly Int) (PMul let106!p let61!p))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let103!p () (Poly Int) (PMul let102!p let99!p))
(define-fun let97!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let98!p () (Poly Int) (PMul let97!p let70!p))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let94!p () (Poly Int) (PMul let93!p let90!p))
(define-fun let88!p () (Poly Int) (PAdd (PMul (PConst sel_15) let2!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let89!p () (Poly Int) (PMul let88!p let85!p))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_16) let2!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let84!p () (Poly Int) (PMul let83!p let80!p))
(define-fun let112!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let50!p let111!p) let107!p) let103!p) let98!p) let94!p) let89!p) let84!p))
(define-fun let114!p () (Poly Int) (PMul let112!p let52!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let113!p))
(define-fun let116!p () (Poly Int) (PMul let57!p let115!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let112!p))
(define-fun let119!p () (Poly Int) (PMul let117!p let61!p))
(define-fun let118!p () (Poly Int) (PNeg let117!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let118!p))
(define-fun let121!p () (Poly Int) (PMul let66!p let120!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let117!p))
(define-fun let124!p () (Poly Int) (PMul let122!p let70!p))
(define-fun let123!p () (Poly Int) (PNeg let122!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let123!p))
(define-fun let126!p () (Poly Int) (PMul let75!p let125!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let122!p))
(define-fun let53!p () (Poly Int) (PMul let50!p let52!p))
(define-fun let51!p () (Poly Int) (PNeg let50!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let51!p))
(define-fun let58!p () (Poly Int) (PMul let57!p let54!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let50!p))
(define-fun let62!p () (Poly Int) (PMul let59!p let61!p))
(define-fun let60!p () (Poly Int) (PNeg let59!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let60!p))
(define-fun let67!p () (Poly Int) (PMul let66!p let63!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let59!p))
(define-fun let71!p () (Poly Int) (PMul let68!p let70!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let69!p))
(define-fun let76!p () (Poly Int) (PMul let75!p let72!p))
(define-fun let77!p () (Poly Int) (PAdd let76!p let68!p))
(define-fun let47!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let78!p () (Poly Int) (PAdd let77!p let47!p))
(define-fun let79!p () (Poly Int) (PMul let50!p let78!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let79!p))
(define-fun let129!p () (Poly Int) (PNeg let128!p))
(define-fun let132!p () (Poly Int) (PAdd let131!p let129!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let132!p))
(define-fun let137!p () (Poly Int) (PAdd let136!p let128!p))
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
(assert let218) ; native 34
(assert let215) ; native 35
(assert let197) ; native 36
(assert let195) ; native 37
(assert let193) ; native 38
(assert let191) ; native 39
(assert let189) ; native 40
(assert let187) ; native 41
(assert let185) ; native 42
(assert let183) ; native 43
(assert let181) ; native 44
(assert let179) ; native 45
(assert let177) ; native 46
(assert let175) ; native 47
(assert let173) ; native 48
(assert let171) ; native 49
(assert let169) ; native 50
(assert let167) ; native 51
(assert (not let46)) ; native 52
; selector definitions
(assert (= sel_1 (ite let211 1 0))) ; def sel_1
(assert (= sel_2 (ite let208 1 0))) ; def sel_2
(assert (= sel_3 (ite let205 1 0))) ; def sel_3
(assert (= sel_4 (ite let202 1 0))) ; def sel_4
(assert (= sel_5 (ite let199 1 0))) ; def sel_5
(assert (= sel_6 (ite let49 1 0))) ; def sel_6
(assert (= sel_7 (ite let74 1 0))) ; def sel_7
(assert (= sel_8 (ite let65 1 0))) ; def sel_8
(assert (= sel_9 (ite let56 1 0))) ; def sel_9
(assert (= sel_10 (ite let109 1 0))) ; def sel_10
(assert (= sel_11 (ite let105 1 0))) ; def sel_11
(assert (= sel_12 (ite let101 1 0))) ; def sel_12
(assert (= sel_13 (ite let96 1 0))) ; def sel_13
(assert (= sel_14 (ite let92 1 0))) ; def sel_14
(assert (= sel_15 (ite let87 1 0))) ; def sel_15
(assert (= sel_16 (ite let82 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let217!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let214!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let196!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let194!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let192!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let190!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let188!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let186!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let184!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let182!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let180!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let178!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let176!p let151!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let174!p let148!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let172!p let145!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
(assert (eqmodP1 let170!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 49
(assert (eqmodP1 let168!p let139!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let166!p let137!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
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
