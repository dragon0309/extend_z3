; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvashr_7.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 14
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
(declare-fun b () (_ BitVec 7))
(declare-fun a () (_ BitVec 7))
(declare-fun fresh_pf3_shift_bit1 () Int)
(declare-fun fresh_pf4_shift_bit2 () Int)
(declare-fun fresh_pf5_shift_bit3 () Int)
(declare-fun fresh_pf6_shift_bit4 () Int)
(declare-fun fresh_pf7_shift_bit5 () Int)
(declare-fun fresh_pf8_shift_bit6 () Int)
(declare-fun fresh_pf1_is_zero () Int)
(declare-fun fresh_pf15_shift_bit13 () Int)
(declare-fun fresh_pf14_shift_bit12 () Int)
(declare-fun fresh_pf13_shift_bit11 () Int)
(declare-fun fresh_pf12_shift_bit10 () Int)
(declare-fun fresh_pf11_shift_bit9 () Int)
(declare-fun fresh_pf10_shift_bit8 () Int)
(declare-fun fresh_pf9_shift_bit7 () Int)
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
(define-fun let0 () Int fresh_pf2_shift_bit0)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 7) b)
(define-fun let5 () (_ BitVec 7) a)
(define-fun let6 () (_ BitVec 7) (bvashr let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf3_shift_bit1)
(define-fun let12 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf4_shift_bit2)
(define-fun let17 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf5_shift_bit3)
(define-fun let22 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_shift_bit4)
(define-fun let27 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf7_shift_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf8_shift_bit6)
(define-fun let37 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Bool (and let40 let35 let30 let25 let20 let15 let10))
(define-fun let42 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let43 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let44 () Bool (= let43 let3))
(define-fun let45 () Int (ite let44 let2 let1))
(define-fun let46 () Int (- let45))
(define-fun let47 () Int 2)
(define-fun let48 () Int (* let45 let47))
(define-fun let49 () Int (+ let48 let46))
(define-fun let50 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let51 () Bool (= let50 let3))
(define-fun let52 () Int (ite let51 let2 let1))
(define-fun let53 () Int (* let52 let49))
(define-fun let54 () Int (+ let53 let45))
(define-fun let55 () Int (- let54))
(define-fun let56 () Int 4)
(define-fun let57 () Int (* let54 let56))
(define-fun let58 () Int (+ let57 let55))
(define-fun let59 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let60 () Bool (= let59 let3))
(define-fun let61 () Int (ite let60 let2 let1))
(define-fun let62 () Int (* let61 let58))
(define-fun let63 () Int (+ let62 let54))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int 16)
(define-fun let66 () Int (* let63 let65))
(define-fun let67 () Int (+ let66 let64))
(define-fun let68 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let2 let1))
(define-fun let71 () Int (* let70 let67))
(define-fun let72 () Int (+ let71 let63))
(define-fun let73 () Int (+ let72 let42))
(define-fun let74 () Int (* let45 let73))
(define-fun let75 () Int 64)
(define-fun let76 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let77 () Bool (= let76 let3))
(define-fun let78 () Int (ite let77 let2 let1))
(define-fun let79 () Int (* let78 let75))
(define-fun let80 () Int 32)
(define-fun let81 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let2 let1))
(define-fun let84 () Int (* let83 let80))
(define-fun let85 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let2 let1))
(define-fun let88 () Int (* let87 let65))
(define-fun let89 () Int 8)
(define-fun let90 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let91 () Bool (= let90 let3))
(define-fun let92 () Int (ite let91 let2 let1))
(define-fun let93 () Int (* let92 let89))
(define-fun let94 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let2 let1))
(define-fun let97 () Int (* let96 let56))
(define-fun let98 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let99 () Bool (= let98 let3))
(define-fun let100 () Int (ite let99 let2 let1))
(define-fun let101 () Int (* let100 let47))
(define-fun let102 () Int (+ let45 let101 let97 let93 let88 let84 let79))
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (* let102 let47))
(define-fun let105 () Int (+ let104 let103))
(define-fun let106 () Int (* let52 let105))
(define-fun let107 () Int (+ let106 let102))
(define-fun let108 () Int (- let107))
(define-fun let109 () Int (* let107 let56))
(define-fun let110 () Int (+ let109 let108))
(define-fun let111 () Int (* let61 let110))
(define-fun let112 () Int (+ let111 let107))
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (* let112 let65))
(define-fun let115 () Int (+ let114 let113))
(define-fun let116 () Int (* let70 let115))
(define-fun let117 () Int (+ let116 let112))
(define-fun let118 () Int (+ let117 let74))
(define-fun let119 () Int (- let118))
(define-fun let120 () Int 127)
(define-fun let121 () Int (* let45 let120))
(define-fun let122 () Int (+ let121 let119))
(define-fun let123 () Int fresh_pf1_is_zero)
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let124 let2))
(define-fun let126 () Int (* let125 let122))
(define-fun let127 () Int (+ let126 let118))
(define-fun let128 () Int 8192)
(define-fun let129 () Int fresh_pf15_shift_bit13)
(define-fun let130 () Int (* let129 let128))
(define-fun let131 () Int 4096)
(define-fun let132 () Int fresh_pf14_shift_bit12)
(define-fun let133 () Int (* let132 let131))
(define-fun let134 () Int 2048)
(define-fun let135 () Int fresh_pf13_shift_bit11)
(define-fun let136 () Int (* let135 let134))
(define-fun let137 () Int 1024)
(define-fun let138 () Int fresh_pf12_shift_bit10)
(define-fun let139 () Int (* let138 let137))
(define-fun let140 () Int 512)
(define-fun let141 () Int fresh_pf11_shift_bit9)
(define-fun let142 () Int (* let141 let140))
(define-fun let143 () Int 256)
(define-fun let144 () Int fresh_pf10_shift_bit8)
(define-fun let145 () Int (* let144 let143))
(define-fun let146 () Int 128)
(define-fun let147 () Int fresh_pf9_shift_bit7)
(define-fun let148 () Int (* let147 let146))
(define-fun let149 () Int (* let36 let75))
(define-fun let150 () Int (* let31 let80))
(define-fun let151 () Int (* let26 let65))
(define-fun let152 () Int (* let21 let89))
(define-fun let153 () Int (* let16 let56))
(define-fun let154 () Int (* let11 let47))
(define-fun let155 () Int (+ let0 let154 let153 let152 let151 let150 let149 let148 let145 let142 let139 let136 let133 let130))
(define-fun let156 () Bool (= (mod (- let155 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let129 let129))
(define-fun let158 () Bool (= (mod (- let157 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let132 let132))
(define-fun let160 () Bool (= (mod (- let159 let132) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let135 let135))
(define-fun let162 () Bool (= (mod (- let161 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let138 let138))
(define-fun let164 () Bool (= (mod (- let163 let138) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let141 let141))
(define-fun let166 () Bool (= (mod (- let165 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let144 let144))
(define-fun let168 () Bool (= (mod (- let167 let144) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let147 let147))
(define-fun let170 () Bool (= (mod (- let169 let147) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let36 let36))
(define-fun let172 () Bool (= (mod (- let171 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let31 let31))
(define-fun let174 () Bool (= (mod (- let173 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let26 let26))
(define-fun let176 () Bool (= (mod (- let175 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let21 let21))
(define-fun let178 () Bool (= (mod (- let177 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let16 let16))
(define-fun let180 () Bool (= (mod (- let179 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Int (* let11 let11))
(define-fun let182 () Bool (= (mod (- let181 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int (* let0 let0))
(define-fun let184 () Bool (= (mod (- let183 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let186 () Bool (= let185 let3))
(define-fun let187 () Int (ite let186 let2 let1))
(define-fun let188 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let189 () Bool (= let188 let3))
(define-fun let190 () Int (ite let189 let2 let1))
(define-fun let191 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let192 () Bool (= let191 let3))
(define-fun let193 () Int (ite let192 let2 let1))
(define-fun let194 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let195 () Bool (= let194 let3))
(define-fun let196 () Int (ite let195 let2 let1))
(define-fun let197 () Int (+ let196 let193 let190 let187))
(define-fun let198 () Int (* let123 let197))
(define-fun let199 () Bool (= (mod (- let198 let1) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int fresh_pf0_is_zero_inv)
(define-fun let201 () Int (* let200 let197))
(define-fun let202 () Bool (= (mod (- let201 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Bool (and let202 let199 let184 let182 let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156))
(define-fun let204 () Bool (=> let203 let41))
(define-fun let205 () Bool (not let204))
(define-fun let200!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let196!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let193!p () (Poly Int) (PAdd (PMul (PConst sel_2) let2!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let190!p () (Poly Int) (PAdd (PMul (PConst sel_3) let2!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let187!p () (Poly Int) (PAdd (PMul (PConst sel_4) let2!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let197!p () (Poly Int) (PAdd (PAdd (PAdd let196!p let193!p) let190!p) let187!p))
(define-fun let201!p () (Poly Int) (PMul let200!p let197!p))
(define-fun let123!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let2!p))
(define-fun let198!p () (Poly Int) (PMul let123!p let197!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf2_shift_bit0))
(define-fun let183!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf3_shift_bit1))
(define-fun let181!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf4_shift_bit2))
(define-fun let179!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf5_shift_bit3))
(define-fun let177!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_shift_bit4))
(define-fun let175!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf7_shift_bit5))
(define-fun let173!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf8_shift_bit6))
(define-fun let171!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let147!p () (Poly Int) (PConst fresh_pf9_shift_bit7))
(define-fun let169!p () (Poly Int) (PMul let147!p let147!p))
(define-fun let144!p () (Poly Int) (PConst fresh_pf10_shift_bit8))
(define-fun let167!p () (Poly Int) (PMul let144!p let144!p))
(define-fun let141!p () (Poly Int) (PConst fresh_pf11_shift_bit9))
(define-fun let165!p () (Poly Int) (PMul let141!p let141!p))
(define-fun let138!p () (Poly Int) (PConst fresh_pf12_shift_bit10))
(define-fun let163!p () (Poly Int) (PMul let138!p let138!p))
(define-fun let135!p () (Poly Int) (PConst fresh_pf13_shift_bit11))
(define-fun let161!p () (Poly Int) (PMul let135!p let135!p))
(define-fun let132!p () (Poly Int) (PConst fresh_pf14_shift_bit12))
(define-fun let159!p () (Poly Int) (PMul let132!p let132!p))
(define-fun let129!p () (Poly Int) (PConst fresh_pf15_shift_bit13))
(define-fun let157!p () (Poly Int) (PMul let129!p let129!p))
(define-fun let47!p () (Poly Int) (PConst 2))
(define-fun let154!p () (Poly Int) (PMul let11!p let47!p))
(define-fun let56!p () (Poly Int) (PConst 4))
(define-fun let153!p () (Poly Int) (PMul let16!p let56!p))
(define-fun let89!p () (Poly Int) (PConst 8))
(define-fun let152!p () (Poly Int) (PMul let21!p let89!p))
(define-fun let65!p () (Poly Int) (PConst 16))
(define-fun let151!p () (Poly Int) (PMul let26!p let65!p))
(define-fun let80!p () (Poly Int) (PConst 32))
(define-fun let150!p () (Poly Int) (PMul let31!p let80!p))
(define-fun let75!p () (Poly Int) (PConst 64))
(define-fun let149!p () (Poly Int) (PMul let36!p let75!p))
(define-fun let146!p () (Poly Int) (PConst 128))
(define-fun let148!p () (Poly Int) (PMul let147!p let146!p))
(define-fun let143!p () (Poly Int) (PConst 256))
(define-fun let145!p () (Poly Int) (PMul let144!p let143!p))
(define-fun let140!p () (Poly Int) (PConst 512))
(define-fun let142!p () (Poly Int) (PMul let141!p let140!p))
(define-fun let137!p () (Poly Int) (PConst 1024))
(define-fun let139!p () (Poly Int) (PMul let138!p let137!p))
(define-fun let134!p () (Poly Int) (PConst 2048))
(define-fun let136!p () (Poly Int) (PMul let135!p let134!p))
(define-fun let131!p () (Poly Int) (PConst 4096))
(define-fun let133!p () (Poly Int) (PMul let132!p let131!p))
(define-fun let128!p () (Poly Int) (PConst 8192))
(define-fun let130!p () (Poly Int) (PMul let129!p let128!p))
(define-fun let155!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let0!p let154!p) let153!p) let152!p) let151!p) let150!p) let149!p) let148!p) let145!p) let142!p) let139!p) let136!p) let133!p) let130!p))
(define-fun let45!p () (Poly Int) (PAdd (PMul (PConst sel_5) let2!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let120!p () (Poly Int) (PConst 127))
(define-fun let121!p () (Poly Int) (PMul let45!p let120!p))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_6) let2!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let61!p () (Poly Int) (PAdd (PMul (PConst sel_7) let2!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let52!p () (Poly Int) (PAdd (PMul (PConst sel_8) let2!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let100!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let101!p () (Poly Int) (PMul let100!p let47!p))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_10) let2!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let97!p () (Poly Int) (PMul let96!p let56!p))
(define-fun let92!p () (Poly Int) (PAdd (PMul (PConst sel_11) let2!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let93!p () (Poly Int) (PMul let92!p let89!p))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let88!p () (Poly Int) (PMul let87!p let65!p))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let84!p () (Poly Int) (PMul let83!p let80!p))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_14) let2!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let79!p () (Poly Int) (PMul let78!p let75!p))
(define-fun let102!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let45!p let101!p) let97!p) let93!p) let88!p) let84!p) let79!p))
(define-fun let104!p () (Poly Int) (PMul let102!p let47!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let103!p))
(define-fun let106!p () (Poly Int) (PMul let52!p let105!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let102!p))
(define-fun let109!p () (Poly Int) (PMul let107!p let56!p))
(define-fun let108!p () (Poly Int) (PNeg let107!p))
(define-fun let110!p () (Poly Int) (PAdd let109!p let108!p))
(define-fun let111!p () (Poly Int) (PMul let61!p let110!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let107!p))
(define-fun let114!p () (Poly Int) (PMul let112!p let65!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let113!p))
(define-fun let116!p () (Poly Int) (PMul let70!p let115!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let112!p))
(define-fun let48!p () (Poly Int) (PMul let45!p let47!p))
(define-fun let46!p () (Poly Int) (PNeg let45!p))
(define-fun let49!p () (Poly Int) (PAdd let48!p let46!p))
(define-fun let53!p () (Poly Int) (PMul let52!p let49!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let45!p))
(define-fun let57!p () (Poly Int) (PMul let54!p let56!p))
(define-fun let55!p () (Poly Int) (PNeg let54!p))
(define-fun let58!p () (Poly Int) (PAdd let57!p let55!p))
(define-fun let62!p () (Poly Int) (PMul let61!p let58!p))
(define-fun let63!p () (Poly Int) (PAdd let62!p let54!p))
(define-fun let66!p () (Poly Int) (PMul let63!p let65!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let67!p () (Poly Int) (PAdd let66!p let64!p))
(define-fun let71!p () (Poly Int) (PMul let70!p let67!p))
(define-fun let72!p () (Poly Int) (PAdd let71!p let63!p))
(define-fun let42!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let73!p () (Poly Int) (PAdd let72!p let42!p))
(define-fun let74!p () (Poly Int) (PMul let45!p let73!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let74!p))
(define-fun let119!p () (Poly Int) (PNeg let118!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let119!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let122!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let118!p))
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
(assert (>= fresh_pf1_is_zero 0)) ; native 14
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf15_shift_bit13 0)) ; native 16
(assert (< fresh_pf15_shift_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf14_shift_bit12 0)) ; native 18
(assert (< fresh_pf14_shift_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf13_shift_bit11 0)) ; native 20
(assert (< fresh_pf13_shift_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf12_shift_bit10 0)) ; native 22
(assert (< fresh_pf12_shift_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf11_shift_bit9 0)) ; native 24
(assert (< fresh_pf11_shift_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf10_shift_bit8 0)) ; native 26
(assert (< fresh_pf10_shift_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf9_shift_bit7 0)) ; native 28
(assert (< fresh_pf9_shift_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 30
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let202) ; native 32
(assert let199) ; native 33
(assert let184) ; native 34
(assert let182) ; native 35
(assert let180) ; native 36
(assert let178) ; native 37
(assert let176) ; native 38
(assert let174) ; native 39
(assert let172) ; native 40
(assert let170) ; native 41
(assert let168) ; native 42
(assert let166) ; native 43
(assert let164) ; native 44
(assert let162) ; native 45
(assert let160) ; native 46
(assert let158) ; native 47
(assert let156) ; native 48
(assert (not let41)) ; native 49
; selector definitions
(assert (= sel_1 (ite let195 1 0))) ; def sel_1
(assert (= sel_2 (ite let192 1 0))) ; def sel_2
(assert (= sel_3 (ite let189 1 0))) ; def sel_3
(assert (= sel_4 (ite let186 1 0))) ; def sel_4
(assert (= sel_5 (ite let44 1 0))) ; def sel_5
(assert (= sel_6 (ite let69 1 0))) ; def sel_6
(assert (= sel_7 (ite let60 1 0))) ; def sel_7
(assert (= sel_8 (ite let51 1 0))) ; def sel_8
(assert (= sel_9 (ite let99 1 0))) ; def sel_9
(assert (= sel_10 (ite let95 1 0))) ; def sel_10
(assert (= sel_11 (ite let91 1 0))) ; def sel_11
(assert (= sel_12 (ite let86 1 0))) ; def sel_12
(assert (= sel_13 (ite let82 1 0))) ; def sel_13
(assert (= sel_14 (ite let77 1 0))) ; def sel_14
; algebraic part
(assert (eqmodP1 let201!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let198!p let1!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let183!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let181!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let179!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let177!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let175!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let173!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let171!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let169!p let147!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let167!p let144!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let165!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let163!p let138!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let161!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let159!p let132!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let157!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let155!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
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
(check-sat)
(exit)
