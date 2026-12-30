; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 14/14/14/14 disj 0/0/0/0 neg 1/0/1/0 other 26/0/26/0; selectors 24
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
(declare-fun fresh_pf11_sub_bit11 () Int)
(declare-fun b () (_ BitVec 12))
(declare-fun a () (_ BitVec 12))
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
(declare-fun fresh_pf12_sub_bit12 () Int)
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
(define-fun let0 () Int fresh_pf11_sub_bit11)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 12) b)
(define-fun let5 () (_ BitVec 12) a)
(define-fun let6 () (_ BitVec 12) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 11 11) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf10_sub_bit10)
(define-fun let12 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf9_sub_bit9)
(define-fun let17 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf8_sub_bit8)
(define-fun let22 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf7_sub_bit7)
(define-fun let27 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf6_sub_bit6)
(define-fun let32 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf5_sub_bit5)
(define-fun let37 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf4_sub_bit4)
(define-fun let42 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf3_sub_bit3)
(define-fun let47 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf2_sub_bit2)
(define-fun let52 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf1_sub_bit1)
(define-fun let57 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int fresh_pf0_sub_bit0)
(define-fun let62 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let63 () Bool (= let62 let3))
(define-fun let64 () Int (ite let63 let2 let1))
(define-fun let65 () Bool (= (mod (- let64 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Bool (and let65 let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let67 () Int 4096)
(define-fun let68 () Int 2048)
(define-fun let69 () (_ BitVec 1) ((_ extract 11 11) let4))
(define-fun let70 () Bool (= let69 let3))
(define-fun let71 () Int (ite let70 let68 let1))
(define-fun let72 () Int 1024)
(define-fun let73 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let74 () Bool (= let73 let3))
(define-fun let75 () Int (ite let74 let72 let1))
(define-fun let76 () Int 512)
(define-fun let77 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let78 () Bool (= let77 let3))
(define-fun let79 () Int (ite let78 let76 let1))
(define-fun let80 () Int 256)
(define-fun let81 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let82 () Bool (= let81 let3))
(define-fun let83 () Int (ite let82 let80 let1))
(define-fun let84 () Int 128)
(define-fun let85 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let84 let1))
(define-fun let88 () Int 64)
(define-fun let89 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let90 () Bool (= let89 let3))
(define-fun let91 () Int (ite let90 let88 let1))
(define-fun let92 () Int 32)
(define-fun let93 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let94 () Bool (= let93 let3))
(define-fun let95 () Int (ite let94 let92 let1))
(define-fun let96 () Int 16)
(define-fun let97 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let96 let1))
(define-fun let100 () Int 8)
(define-fun let101 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let102 () Bool (= let101 let3))
(define-fun let103 () Int (ite let102 let100 let1))
(define-fun let104 () Int 4)
(define-fun let105 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let106 () Bool (= let105 let3))
(define-fun let107 () Int (ite let106 let104 let1))
(define-fun let108 () Int 2)
(define-fun let109 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let110 () Bool (= let109 let3))
(define-fun let111 () Int (ite let110 let108 let1))
(define-fun let112 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let113 () Bool (= let112 let3))
(define-fun let114 () Int (ite let113 let2 let1))
(define-fun let115 () Int (+ let114 let111 let107 let103 let99 let95 let91 let87 let83 let79 let75 let71))
(define-fun let116 () Int (- let115))
(define-fun let117 () (_ BitVec 1) ((_ extract 11 11) let5))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let68 let1))
(define-fun let120 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let72 let1))
(define-fun let123 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let76 let1))
(define-fun let126 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let80 let1))
(define-fun let129 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let84 let1))
(define-fun let132 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let88 let1))
(define-fun let135 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let92 let1))
(define-fun let138 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let96 let1))
(define-fun let141 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let142 () Bool (= let141 let3))
(define-fun let143 () Int (ite let142 let100 let1))
(define-fun let144 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let145 () Bool (= let144 let3))
(define-fun let146 () Int (ite let145 let104 let1))
(define-fun let147 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let148 () Bool (= let147 let3))
(define-fun let149 () Int (ite let148 let108 let1))
(define-fun let150 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let151 () Bool (= let150 let3))
(define-fun let152 () Int (ite let151 let2 let1))
(define-fun let153 () Int (+ let152 let149 let146 let143 let140 let137 let134 let131 let128 let125 let122 let119))
(define-fun let154 () Int (+ let153 let116 let67))
(define-fun let155 () Int fresh_pf12_sub_bit12)
(define-fun let156 () Int (* let155 let67))
(define-fun let157 () Int (* let0 let68))
(define-fun let158 () Int (* let11 let72))
(define-fun let159 () Int (* let16 let76))
(define-fun let160 () Int (* let21 let80))
(define-fun let161 () Int (* let26 let84))
(define-fun let162 () Int (* let31 let88))
(define-fun let163 () Int (* let36 let92))
(define-fun let164 () Int (* let41 let96))
(define-fun let165 () Int (* let46 let100))
(define-fun let166 () Int (* let51 let104))
(define-fun let167 () Int (* let56 let108))
(define-fun let168 () Int (+ let61 let167 let166 let165 let164 let163 let162 let161 let160 let159 let158 let157 let156))
(define-fun let169 () Bool (= (mod (- let168 let154) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let155 let155))
(define-fun let171 () Bool (= (mod (- let170 let155) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let172 () Int (* let0 let0))
(define-fun let173 () Bool (= (mod (- let172 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int (* let11 let11))
(define-fun let175 () Bool (= (mod (- let174 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let176 () Int (* let16 let16))
(define-fun let177 () Bool (= (mod (- let176 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (* let21 let21))
(define-fun let179 () Bool (= (mod (- let178 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int (* let26 let26))
(define-fun let181 () Bool (= (mod (- let180 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Int (* let31 let31))
(define-fun let183 () Bool (= (mod (- let182 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Int (* let36 let36))
(define-fun let185 () Bool (= (mod (- let184 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (* let41 let41))
(define-fun let187 () Bool (= (mod (- let186 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Int (* let46 let46))
(define-fun let189 () Bool (= (mod (- let188 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Int (* let51 let51))
(define-fun let191 () Bool (= (mod (- let190 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let56 let56))
(define-fun let193 () Bool (= (mod (- let192 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let61 let61))
(define-fun let195 () Bool (= (mod (- let194 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Bool (and let195 let193 let191 let189 let187 let185 let183 let181 let179 let177 let175 let173 let171 let169))
(define-fun let197 () Bool (=> let196 let66))
(define-fun let198 () Bool (not let197))
(define-fun let61!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let194!p () (Poly Int) (PMul let61!p let61!p))
(define-fun let56!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let192!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let190!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let188!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let186!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let184!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let182!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let180!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let178!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let176!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let174!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let172!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let155!p () (Poly Int) (PConst fresh_pf12_sub_bit12))
(define-fun let170!p () (Poly Int) (PMul let155!p let155!p))
(define-fun let108!p () (Poly Int) (PConst 2))
(define-fun let167!p () (Poly Int) (PMul let56!p let108!p))
(define-fun let104!p () (Poly Int) (PConst 4))
(define-fun let166!p () (Poly Int) (PMul let51!p let104!p))
(define-fun let100!p () (Poly Int) (PConst 8))
(define-fun let165!p () (Poly Int) (PMul let46!p let100!p))
(define-fun let96!p () (Poly Int) (PConst 16))
(define-fun let164!p () (Poly Int) (PMul let41!p let96!p))
(define-fun let92!p () (Poly Int) (PConst 32))
(define-fun let163!p () (Poly Int) (PMul let36!p let92!p))
(define-fun let88!p () (Poly Int) (PConst 64))
(define-fun let162!p () (Poly Int) (PMul let31!p let88!p))
(define-fun let84!p () (Poly Int) (PConst 128))
(define-fun let161!p () (Poly Int) (PMul let26!p let84!p))
(define-fun let80!p () (Poly Int) (PConst 256))
(define-fun let160!p () (Poly Int) (PMul let21!p let80!p))
(define-fun let76!p () (Poly Int) (PConst 512))
(define-fun let159!p () (Poly Int) (PMul let16!p let76!p))
(define-fun let72!p () (Poly Int) (PConst 1024))
(define-fun let158!p () (Poly Int) (PMul let11!p let72!p))
(define-fun let68!p () (Poly Int) (PConst 2048))
(define-fun let157!p () (Poly Int) (PMul let0!p let68!p))
(define-fun let67!p () (Poly Int) (PConst 4096))
(define-fun let156!p () (Poly Int) (PMul let155!p let67!p))
(define-fun let168!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let61!p let167!p) let166!p) let165!p) let164!p) let163!p) let162!p) let161!p) let160!p) let159!p) let158!p) let157!p) let156!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_2) let108!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_3) let104!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_4) let100!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_5) let96!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_6) let92!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_7) let88!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_8) let84!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_9) let80!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_10) let76!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_11) let72!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_12) let68!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let153!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let152!p let149!p) let146!p) let143!p) let140!p) let137!p) let134!p) let131!p) let128!p) let125!p) let122!p) let119!p))
(define-fun let114!p () (Poly Int) (PAdd (PMul (PConst sel_13) let2!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_14) let108!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_15) let104!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PMul (PConst sel_16) let100!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_17) let96!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_18) let92!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_19) let88!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_20) let84!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_21) let80!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_22) let76!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_23) let72!p) (PMul (PSub (PConst 1) (PConst sel_23)) let1!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_24) let68!p) (PMul (PSub (PConst 1) (PConst sel_24)) let1!p)))
(define-fun let115!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let114!p let111!p) let107!p) let103!p) let99!p) let95!p) let91!p) let87!p) let83!p) let79!p) let75!p) let71!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let154!p () (Poly Int) (PAdd (PAdd let153!p let116!p) let67!p))
; native part
(assert (>= fresh_pf11_sub_bit11 0)) ; native 0
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf10_sub_bit10 0)) ; native 2
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf9_sub_bit9 0)) ; native 4
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf8_sub_bit8 0)) ; native 6
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf7_sub_bit7 0)) ; native 8
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf6_sub_bit6 0)) ; native 10
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf5_sub_bit5 0)) ; native 12
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf4_sub_bit4 0)) ; native 14
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf3_sub_bit3 0)) ; native 16
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf2_sub_bit2 0)) ; native 18
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf1_sub_bit1 0)) ; native 20
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf0_sub_bit0 0)) ; native 22
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf12_sub_bit12 0)) ; native 24
(assert (< fresh_pf12_sub_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert let195) ; native 26
(assert let193) ; native 27
(assert let191) ; native 28
(assert let189) ; native 29
(assert let187) ; native 30
(assert let185) ; native 31
(assert let183) ; native 32
(assert let181) ; native 33
(assert let179) ; native 34
(assert let177) ; native 35
(assert let175) ; native 36
(assert let173) ; native 37
(assert let171) ; native 38
(assert let169) ; native 39
(assert (not let66)) ; native 40
; selector definitions
(assert (= sel_1 (ite let151 1 0))) ; def sel_1
(assert (= sel_2 (ite let148 1 0))) ; def sel_2
(assert (= sel_3 (ite let145 1 0))) ; def sel_3
(assert (= sel_4 (ite let142 1 0))) ; def sel_4
(assert (= sel_5 (ite let139 1 0))) ; def sel_5
(assert (= sel_6 (ite let136 1 0))) ; def sel_6
(assert (= sel_7 (ite let133 1 0))) ; def sel_7
(assert (= sel_8 (ite let130 1 0))) ; def sel_8
(assert (= sel_9 (ite let127 1 0))) ; def sel_9
(assert (= sel_10 (ite let124 1 0))) ; def sel_10
(assert (= sel_11 (ite let121 1 0))) ; def sel_11
(assert (= sel_12 (ite let118 1 0))) ; def sel_12
(assert (= sel_13 (ite let113 1 0))) ; def sel_13
(assert (= sel_14 (ite let110 1 0))) ; def sel_14
(assert (= sel_15 (ite let106 1 0))) ; def sel_15
(assert (= sel_16 (ite let102 1 0))) ; def sel_16
(assert (= sel_17 (ite let98 1 0))) ; def sel_17
(assert (= sel_18 (ite let94 1 0))) ; def sel_18
(assert (= sel_19 (ite let90 1 0))) ; def sel_19
(assert (= sel_20 (ite let86 1 0))) ; def sel_20
(assert (= sel_21 (ite let82 1 0))) ; def sel_21
(assert (= sel_22 (ite let78 1 0))) ; def sel_22
(assert (= sel_23 (ite let74 1 0))) ; def sel_23
(assert (= sel_24 (ite let70 1 0))) ; def sel_24
; algebraic part
(assert (eqmodP1 let194!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let192!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let190!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let188!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let186!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let184!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let182!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let180!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let178!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let176!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let174!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let172!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let170!p let155!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let168!p let154!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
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
(check-sat)
(exit)
