; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvsub_11.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 13/13/13/13 disj 0/0/0/0 neg 1/0/1/0 other 24/0/24/0; selectors 22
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
(declare-fun fresh_pf10_sub_bit10 () Int)
(declare-fun b () (_ BitVec 11))
(declare-fun a () (_ BitVec 11))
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
(declare-fun fresh_pf11_sub_bit11 () Int)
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
(define-fun let0 () Int fresh_pf10_sub_bit10)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 11) b)
(define-fun let5 () (_ BitVec 11) a)
(define-fun let6 () (_ BitVec 11) (bvsub let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 10 10) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf9_sub_bit9)
(define-fun let12 () (_ BitVec 1) ((_ extract 9 9) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf8_sub_bit8)
(define-fun let17 () (_ BitVec 1) ((_ extract 8 8) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf7_sub_bit7)
(define-fun let22 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf6_sub_bit6)
(define-fun let27 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf5_sub_bit5)
(define-fun let32 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf4_sub_bit4)
(define-fun let37 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf3_sub_bit3)
(define-fun let42 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Int fresh_pf2_sub_bit2)
(define-fun let47 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let48 () Bool (= let47 let3))
(define-fun let49 () Int (ite let48 let2 let1))
(define-fun let50 () Bool (= (mod (- let49 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let51 () Int fresh_pf1_sub_bit1)
(define-fun let52 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let2 let1))
(define-fun let55 () Bool (= (mod (- let54 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let56 () Int fresh_pf0_sub_bit0)
(define-fun let57 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let58 () Bool (= let57 let3))
(define-fun let59 () Int (ite let58 let2 let1))
(define-fun let60 () Bool (= (mod (- let59 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Bool (and let60 let55 let50 let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let62 () Int 2048)
(define-fun let63 () Int 1024)
(define-fun let64 () (_ BitVec 1) ((_ extract 10 10) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let63 let1))
(define-fun let67 () Int 512)
(define-fun let68 () (_ BitVec 1) ((_ extract 9 9) let4))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let67 let1))
(define-fun let71 () Int 256)
(define-fun let72 () (_ BitVec 1) ((_ extract 8 8) let4))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let71 let1))
(define-fun let75 () Int 128)
(define-fun let76 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let77 () Bool (= let76 let3))
(define-fun let78 () Int (ite let77 let75 let1))
(define-fun let79 () Int 64)
(define-fun let80 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let81 () Bool (= let80 let3))
(define-fun let82 () Int (ite let81 let79 let1))
(define-fun let83 () Int 32)
(define-fun let84 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let85 () Bool (= let84 let3))
(define-fun let86 () Int (ite let85 let83 let1))
(define-fun let87 () Int 16)
(define-fun let88 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let87 let1))
(define-fun let91 () Int 8)
(define-fun let92 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let93 () Bool (= let92 let3))
(define-fun let94 () Int (ite let93 let91 let1))
(define-fun let95 () Int 4)
(define-fun let96 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let97 () Bool (= let96 let3))
(define-fun let98 () Int (ite let97 let95 let1))
(define-fun let99 () Int 2)
(define-fun let100 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let99 let1))
(define-fun let103 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let104 () Bool (= let103 let3))
(define-fun let105 () Int (ite let104 let2 let1))
(define-fun let106 () Int (+ let105 let102 let98 let94 let90 let86 let82 let78 let74 let70 let66))
(define-fun let107 () Int (- let106))
(define-fun let108 () (_ BitVec 1) ((_ extract 10 10) let5))
(define-fun let109 () Bool (= let108 let3))
(define-fun let110 () Int (ite let109 let63 let1))
(define-fun let111 () (_ BitVec 1) ((_ extract 9 9) let5))
(define-fun let112 () Bool (= let111 let3))
(define-fun let113 () Int (ite let112 let67 let1))
(define-fun let114 () (_ BitVec 1) ((_ extract 8 8) let5))
(define-fun let115 () Bool (= let114 let3))
(define-fun let116 () Int (ite let115 let71 let1))
(define-fun let117 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let118 () Bool (= let117 let3))
(define-fun let119 () Int (ite let118 let75 let1))
(define-fun let120 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let121 () Bool (= let120 let3))
(define-fun let122 () Int (ite let121 let79 let1))
(define-fun let123 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let124 () Bool (= let123 let3))
(define-fun let125 () Int (ite let124 let83 let1))
(define-fun let126 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let127 () Bool (= let126 let3))
(define-fun let128 () Int (ite let127 let87 let1))
(define-fun let129 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let130 () Bool (= let129 let3))
(define-fun let131 () Int (ite let130 let91 let1))
(define-fun let132 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let133 () Bool (= let132 let3))
(define-fun let134 () Int (ite let133 let95 let1))
(define-fun let135 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let136 () Bool (= let135 let3))
(define-fun let137 () Int (ite let136 let99 let1))
(define-fun let138 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let139 () Bool (= let138 let3))
(define-fun let140 () Int (ite let139 let2 let1))
(define-fun let141 () Int (+ let140 let137 let134 let131 let128 let125 let122 let119 let116 let113 let110))
(define-fun let142 () Int (+ let141 let107 let62))
(define-fun let143 () Int fresh_pf11_sub_bit11)
(define-fun let144 () Int (* let143 let62))
(define-fun let145 () Int (* let0 let63))
(define-fun let146 () Int (* let11 let67))
(define-fun let147 () Int (* let16 let71))
(define-fun let148 () Int (* let21 let75))
(define-fun let149 () Int (* let26 let79))
(define-fun let150 () Int (* let31 let83))
(define-fun let151 () Int (* let36 let87))
(define-fun let152 () Int (* let41 let91))
(define-fun let153 () Int (* let46 let95))
(define-fun let154 () Int (* let51 let99))
(define-fun let155 () Int (+ let56 let154 let153 let152 let151 let150 let149 let148 let147 let146 let145 let144))
(define-fun let156 () Bool (= (mod (- let155 let142) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let157 () Int (* let143 let143))
(define-fun let158 () Bool (= (mod (- let157 let143) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let159 () Int (* let0 let0))
(define-fun let160 () Bool (= (mod (- let159 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let161 () Int (* let11 let11))
(define-fun let162 () Bool (= (mod (- let161 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let163 () Int (* let16 let16))
(define-fun let164 () Bool (= (mod (- let163 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let165 () Int (* let21 let21))
(define-fun let166 () Bool (= (mod (- let165 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let167 () Int (* let26 let26))
(define-fun let168 () Bool (= (mod (- let167 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let169 () Int (* let31 let31))
(define-fun let170 () Bool (= (mod (- let169 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let171 () Int (* let36 let36))
(define-fun let172 () Bool (= (mod (- let171 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let173 () Int (* let41 let41))
(define-fun let174 () Bool (= (mod (- let173 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let175 () Int (* let46 let46))
(define-fun let176 () Bool (= (mod (- let175 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int (* let51 let51))
(define-fun let178 () Bool (= (mod (- let177 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let179 () Int (* let56 let56))
(define-fun let180 () Bool (= (mod (- let179 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let181 () Bool (and let180 let178 let176 let174 let172 let170 let168 let166 let164 let162 let160 let158 let156))
(define-fun let182 () Bool (=> let181 let61))
(define-fun let183 () Bool (not let182))
(define-fun let56!p () (Poly Int) (PConst fresh_pf0_sub_bit0))
(define-fun let179!p () (Poly Int) (PMul let56!p let56!p))
(define-fun let51!p () (Poly Int) (PConst fresh_pf1_sub_bit1))
(define-fun let177!p () (Poly Int) (PMul let51!p let51!p))
(define-fun let46!p () (Poly Int) (PConst fresh_pf2_sub_bit2))
(define-fun let175!p () (Poly Int) (PMul let46!p let46!p))
(define-fun let41!p () (Poly Int) (PConst fresh_pf3_sub_bit3))
(define-fun let173!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf4_sub_bit4))
(define-fun let171!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf5_sub_bit5))
(define-fun let169!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf6_sub_bit6))
(define-fun let167!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf7_sub_bit7))
(define-fun let165!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf8_sub_bit8))
(define-fun let163!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf9_sub_bit9))
(define-fun let161!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf10_sub_bit10))
(define-fun let159!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let143!p () (Poly Int) (PConst fresh_pf11_sub_bit11))
(define-fun let157!p () (Poly Int) (PMul let143!p let143!p))
(define-fun let99!p () (Poly Int) (PConst 2))
(define-fun let154!p () (Poly Int) (PMul let51!p let99!p))
(define-fun let95!p () (Poly Int) (PConst 4))
(define-fun let153!p () (Poly Int) (PMul let46!p let95!p))
(define-fun let91!p () (Poly Int) (PConst 8))
(define-fun let152!p () (Poly Int) (PMul let41!p let91!p))
(define-fun let87!p () (Poly Int) (PConst 16))
(define-fun let151!p () (Poly Int) (PMul let36!p let87!p))
(define-fun let83!p () (Poly Int) (PConst 32))
(define-fun let150!p () (Poly Int) (PMul let31!p let83!p))
(define-fun let79!p () (Poly Int) (PConst 64))
(define-fun let149!p () (Poly Int) (PMul let26!p let79!p))
(define-fun let75!p () (Poly Int) (PConst 128))
(define-fun let148!p () (Poly Int) (PMul let21!p let75!p))
(define-fun let71!p () (Poly Int) (PConst 256))
(define-fun let147!p () (Poly Int) (PMul let16!p let71!p))
(define-fun let67!p () (Poly Int) (PConst 512))
(define-fun let146!p () (Poly Int) (PMul let11!p let67!p))
(define-fun let63!p () (Poly Int) (PConst 1024))
(define-fun let145!p () (Poly Int) (PMul let0!p let63!p))
(define-fun let62!p () (Poly Int) (PConst 2048))
(define-fun let144!p () (Poly Int) (PMul let143!p let62!p))
(define-fun let155!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let56!p let154!p) let153!p) let152!p) let151!p) let150!p) let149!p) let148!p) let147!p) let146!p) let145!p) let144!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_2) let99!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_3) let95!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_4) let91!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_5) let87!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_6) let83!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_7) let79!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_8) let75!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_9) let71!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_10) let67!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_11) let63!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let141!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let140!p let137!p) let134!p) let131!p) let128!p) let125!p) let122!p) let119!p) let116!p) let113!p) let110!p))
(define-fun let105!p () (Poly Int) (PAdd (PMul (PConst sel_12) let2!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_13) let99!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let98!p () (Poly Int) (PAdd (PMul (PConst sel_14) let95!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let94!p () (Poly Int) (PAdd (PMul (PConst sel_15) let91!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_16) let87!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let86!p () (Poly Int) (PAdd (PMul (PConst sel_17) let83!p) (PMul (PSub (PConst 1) (PConst sel_17)) let1!p)))
(define-fun let82!p () (Poly Int) (PAdd (PMul (PConst sel_18) let79!p) (PMul (PSub (PConst 1) (PConst sel_18)) let1!p)))
(define-fun let78!p () (Poly Int) (PAdd (PMul (PConst sel_19) let75!p) (PMul (PSub (PConst 1) (PConst sel_19)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_20) let71!p) (PMul (PSub (PConst 1) (PConst sel_20)) let1!p)))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_21) let67!p) (PMul (PSub (PConst 1) (PConst sel_21)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_22) let63!p) (PMul (PSub (PConst 1) (PConst sel_22)) let1!p)))
(define-fun let106!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let105!p let102!p) let98!p) let94!p) let90!p) let86!p) let82!p) let78!p) let74!p) let70!p) let66!p))
(define-fun let107!p () (Poly Int) (PNeg let106!p))
(define-fun let142!p () (Poly Int) (PAdd (PAdd let141!p let107!p) let62!p))
; native part
(assert (>= fresh_pf10_sub_bit10 0)) ; native 0
(assert (< fresh_pf10_sub_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf9_sub_bit9 0)) ; native 2
(assert (< fresh_pf9_sub_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf8_sub_bit8 0)) ; native 4
(assert (< fresh_pf8_sub_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf7_sub_bit7 0)) ; native 6
(assert (< fresh_pf7_sub_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf6_sub_bit6 0)) ; native 8
(assert (< fresh_pf6_sub_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf5_sub_bit5 0)) ; native 10
(assert (< fresh_pf5_sub_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf4_sub_bit4 0)) ; native 12
(assert (< fresh_pf4_sub_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf3_sub_bit3 0)) ; native 14
(assert (< fresh_pf3_sub_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf2_sub_bit2 0)) ; native 16
(assert (< fresh_pf2_sub_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf1_sub_bit1 0)) ; native 18
(assert (< fresh_pf1_sub_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf0_sub_bit0 0)) ; native 20
(assert (< fresh_pf0_sub_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf11_sub_bit11 0)) ; native 22
(assert (< fresh_pf11_sub_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert let180) ; native 24
(assert let178) ; native 25
(assert let176) ; native 26
(assert let174) ; native 27
(assert let172) ; native 28
(assert let170) ; native 29
(assert let168) ; native 30
(assert let166) ; native 31
(assert let164) ; native 32
(assert let162) ; native 33
(assert let160) ; native 34
(assert let158) ; native 35
(assert let156) ; native 36
(assert (not let61)) ; native 37
; selector definitions
(assert (= sel_1 (ite let139 1 0))) ; def sel_1
(assert (= sel_2 (ite let136 1 0))) ; def sel_2
(assert (= sel_3 (ite let133 1 0))) ; def sel_3
(assert (= sel_4 (ite let130 1 0))) ; def sel_4
(assert (= sel_5 (ite let127 1 0))) ; def sel_5
(assert (= sel_6 (ite let124 1 0))) ; def sel_6
(assert (= sel_7 (ite let121 1 0))) ; def sel_7
(assert (= sel_8 (ite let118 1 0))) ; def sel_8
(assert (= sel_9 (ite let115 1 0))) ; def sel_9
(assert (= sel_10 (ite let112 1 0))) ; def sel_10
(assert (= sel_11 (ite let109 1 0))) ; def sel_11
(assert (= sel_12 (ite let104 1 0))) ; def sel_12
(assert (= sel_13 (ite let101 1 0))) ; def sel_13
(assert (= sel_14 (ite let97 1 0))) ; def sel_14
(assert (= sel_15 (ite let93 1 0))) ; def sel_15
(assert (= sel_16 (ite let89 1 0))) ; def sel_16
(assert (= sel_17 (ite let85 1 0))) ; def sel_17
(assert (= sel_18 (ite let81 1 0))) ; def sel_18
(assert (= sel_19 (ite let77 1 0))) ; def sel_19
(assert (= sel_20 (ite let73 1 0))) ; def sel_20
(assert (= sel_21 (ite let69 1 0))) ; def sel_21
(assert (= sel_22 (ite let65 1 0))) ; def sel_22
; algebraic part
(assert (eqmodP1 let179!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 24
(assert (eqmodP1 let177!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 25
(assert (eqmodP1 let175!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 26
(assert (eqmodP1 let173!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 27
(assert (eqmodP1 let171!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 28
(assert (eqmodP1 let169!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 29
(assert (eqmodP1 let167!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 30
(assert (eqmodP1 let165!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 31
(assert (eqmodP1 let163!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let161!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let159!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let157!p let143!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let155!p let142!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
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
(check-sat)
(exit)
