; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvxor_14.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 28/28/28/28 disj 0/0/0/0 neg 1/1/1/1 other 112/0/112/0; selectors 0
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
(declare-fun a_def_2_bit13 () Int)
(declare-fun b_def_2_bit13 () Int)
(declare-fun a_def_2_bit12 () Int)
(declare-fun b_def_2_bit12 () Int)
(declare-fun a_def_2_bit11 () Int)
(declare-fun b_def_2_bit11 () Int)
(declare-fun a_def_2_bit10 () Int)
(declare-fun b_def_2_bit10 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun b_def_2_bit9 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_1_bit13 () Int)
(declare-fun b_def_1_bit13 () Int)
(declare-fun a_def_1_bit12 () Int)
(declare-fun b_def_1_bit12 () Int)
(declare-fun a_def_1_bit11 () Int)
(declare-fun b_def_1_bit11 () Int)
(declare-fun a_def_1_bit10 () Int)
(declare-fun b_def_1_bit10 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit0 () Int)
(declare-fun b_def_1_bit0 () Int)
(define-fun let0 () Int 8192)
(define-fun let1 () Int 2)
(define-fun let2 () Int a_def_2_bit13)
(define-fun let3 () Int b_def_2_bit13)
(define-fun let4 () Int (* let3 let2 let1))
(define-fun let5 () Int (- let4))
(define-fun let6 () Int (+ let3 let2 let5))
(define-fun let7 () Int (* let6 let0))
(define-fun let8 () Int 4096)
(define-fun let9 () Int a_def_2_bit12)
(define-fun let10 () Int b_def_2_bit12)
(define-fun let11 () Int (* let10 let9 let1))
(define-fun let12 () Int (- let11))
(define-fun let13 () Int (+ let10 let9 let12))
(define-fun let14 () Int (* let13 let8))
(define-fun let15 () Int 2048)
(define-fun let16 () Int a_def_2_bit11)
(define-fun let17 () Int b_def_2_bit11)
(define-fun let18 () Int (* let17 let16 let1))
(define-fun let19 () Int (- let18))
(define-fun let20 () Int (+ let17 let16 let19))
(define-fun let21 () Int (* let20 let15))
(define-fun let22 () Int 1024)
(define-fun let23 () Int a_def_2_bit10)
(define-fun let24 () Int b_def_2_bit10)
(define-fun let25 () Int (* let24 let23 let1))
(define-fun let26 () Int (- let25))
(define-fun let27 () Int (+ let24 let23 let26))
(define-fun let28 () Int (* let27 let22))
(define-fun let29 () Int 512)
(define-fun let30 () Int a_def_2_bit9)
(define-fun let31 () Int b_def_2_bit9)
(define-fun let32 () Int (* let31 let30 let1))
(define-fun let33 () Int (- let32))
(define-fun let34 () Int (+ let31 let30 let33))
(define-fun let35 () Int (* let34 let29))
(define-fun let36 () Int 256)
(define-fun let37 () Int a_def_2_bit8)
(define-fun let38 () Int b_def_2_bit8)
(define-fun let39 () Int (* let38 let37 let1))
(define-fun let40 () Int (- let39))
(define-fun let41 () Int (+ let38 let37 let40))
(define-fun let42 () Int (* let41 let36))
(define-fun let43 () Int 128)
(define-fun let44 () Int a_def_2_bit7)
(define-fun let45 () Int b_def_2_bit7)
(define-fun let46 () Int (* let45 let44 let1))
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let45 let44 let47))
(define-fun let49 () Int (* let48 let43))
(define-fun let50 () Int 64)
(define-fun let51 () Int a_def_2_bit6)
(define-fun let52 () Int b_def_2_bit6)
(define-fun let53 () Int (* let52 let51 let1))
(define-fun let54 () Int (- let53))
(define-fun let55 () Int (+ let52 let51 let54))
(define-fun let56 () Int (* let55 let50))
(define-fun let57 () Int 32)
(define-fun let58 () Int a_def_2_bit5)
(define-fun let59 () Int b_def_2_bit5)
(define-fun let60 () Int (* let59 let58 let1))
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let59 let58 let61))
(define-fun let63 () Int (* let62 let57))
(define-fun let64 () Int 16)
(define-fun let65 () Int a_def_2_bit4)
(define-fun let66 () Int b_def_2_bit4)
(define-fun let67 () Int (* let66 let65 let1))
(define-fun let68 () Int (- let67))
(define-fun let69 () Int (+ let66 let65 let68))
(define-fun let70 () Int (* let69 let64))
(define-fun let71 () Int 8)
(define-fun let72 () Int a_def_2_bit3)
(define-fun let73 () Int b_def_2_bit3)
(define-fun let74 () Int (* let73 let72 let1))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let73 let72 let75))
(define-fun let77 () Int (* let76 let71))
(define-fun let78 () Int 4)
(define-fun let79 () Int a_def_2_bit2)
(define-fun let80 () Int b_def_2_bit2)
(define-fun let81 () Int (* let80 let79 let1))
(define-fun let82 () Int (- let81))
(define-fun let83 () Int (+ let80 let79 let82))
(define-fun let84 () Int (* let83 let78))
(define-fun let85 () Int a_def_2_bit1)
(define-fun let86 () Int b_def_2_bit1)
(define-fun let87 () Int (* let86 let85 let1))
(define-fun let88 () Int (- let87))
(define-fun let89 () Int (+ let86 let85 let88))
(define-fun let90 () Int (* let89 let1))
(define-fun let91 () Int a_def_2_bit0)
(define-fun let92 () Int b_def_2_bit0)
(define-fun let93 () Int (* let92 let91 let1))
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let92 let91 let94))
(define-fun let96 () Int (+ let95 let90 let84 let77 let70 let63 let56 let49 let42 let35 let28 let21 let14 let7))
(define-fun let97 () Int a_def_1_bit13)
(define-fun let98 () Int b_def_1_bit13)
(define-fun let99 () Int (* let98 let97 let1))
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let98 let97 let100))
(define-fun let102 () Int (* let101 let0))
(define-fun let103 () Int a_def_1_bit12)
(define-fun let104 () Int b_def_1_bit12)
(define-fun let105 () Int (* let104 let103 let1))
(define-fun let106 () Int (- let105))
(define-fun let107 () Int (+ let104 let103 let106))
(define-fun let108 () Int (* let107 let8))
(define-fun let109 () Int a_def_1_bit11)
(define-fun let110 () Int b_def_1_bit11)
(define-fun let111 () Int (* let110 let109 let1))
(define-fun let112 () Int (- let111))
(define-fun let113 () Int (+ let110 let109 let112))
(define-fun let114 () Int (* let113 let15))
(define-fun let115 () Int a_def_1_bit10)
(define-fun let116 () Int b_def_1_bit10)
(define-fun let117 () Int (* let116 let115 let1))
(define-fun let118 () Int (- let117))
(define-fun let119 () Int (+ let116 let115 let118))
(define-fun let120 () Int (* let119 let22))
(define-fun let121 () Int a_def_1_bit9)
(define-fun let122 () Int b_def_1_bit9)
(define-fun let123 () Int (* let122 let121 let1))
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let122 let121 let124))
(define-fun let126 () Int (* let125 let29))
(define-fun let127 () Int a_def_1_bit8)
(define-fun let128 () Int b_def_1_bit8)
(define-fun let129 () Int (* let128 let127 let1))
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let128 let127 let130))
(define-fun let132 () Int (* let131 let36))
(define-fun let133 () Int a_def_1_bit7)
(define-fun let134 () Int b_def_1_bit7)
(define-fun let135 () Int (* let134 let133 let1))
(define-fun let136 () Int (- let135))
(define-fun let137 () Int (+ let134 let133 let136))
(define-fun let138 () Int (* let137 let43))
(define-fun let139 () Int a_def_1_bit6)
(define-fun let140 () Int b_def_1_bit6)
(define-fun let141 () Int (* let140 let139 let1))
(define-fun let142 () Int (- let141))
(define-fun let143 () Int (+ let140 let139 let142))
(define-fun let144 () Int (* let143 let50))
(define-fun let145 () Int a_def_1_bit5)
(define-fun let146 () Int b_def_1_bit5)
(define-fun let147 () Int (* let146 let145 let1))
(define-fun let148 () Int (- let147))
(define-fun let149 () Int (+ let146 let145 let148))
(define-fun let150 () Int (* let149 let57))
(define-fun let151 () Int a_def_1_bit4)
(define-fun let152 () Int b_def_1_bit4)
(define-fun let153 () Int (* let152 let151 let1))
(define-fun let154 () Int (- let153))
(define-fun let155 () Int (+ let152 let151 let154))
(define-fun let156 () Int (* let155 let64))
(define-fun let157 () Int a_def_1_bit3)
(define-fun let158 () Int b_def_1_bit3)
(define-fun let159 () Int (* let158 let157 let1))
(define-fun let160 () Int (- let159))
(define-fun let161 () Int (+ let158 let157 let160))
(define-fun let162 () Int (* let161 let71))
(define-fun let163 () Int a_def_1_bit2)
(define-fun let164 () Int b_def_1_bit2)
(define-fun let165 () Int (* let164 let163 let1))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (+ let164 let163 let166))
(define-fun let168 () Int (* let167 let78))
(define-fun let169 () Int a_def_1_bit1)
(define-fun let170 () Int b_def_1_bit1)
(define-fun let171 () Int (* let170 let169 let1))
(define-fun let172 () Int (- let171))
(define-fun let173 () Int (+ let170 let169 let172))
(define-fun let174 () Int (* let173 let1))
(define-fun let175 () Int a_def_1_bit0)
(define-fun let176 () Int b_def_1_bit0)
(define-fun let177 () Int (* let176 let175 let1))
(define-fun let178 () Int (- let177))
(define-fun let179 () Int (+ let176 let175 let178))
(define-fun let180 () Int (+ let179 let174 let168 let162 let156 let150 let144 let138 let132 let126 let120 let114 let108 let102))
(define-fun let181 () Bool (= (mod (- let180 let96) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let182 () Bool (= (mod (- let98 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Bool (= (mod (- let104 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let184 () Bool (= (mod (- let110 let17) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let185 () Bool (= (mod (- let116 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Bool (= (mod (- let122 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let187 () Bool (= (mod (- let128 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let188 () Bool (= (mod (- let134 let45) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Bool (= (mod (- let140 let52) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Bool (= (mod (- let146 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Bool (= (mod (- let152 let66) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Bool (= (mod (- let158 let73) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Bool (= (mod (- let164 let80) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Bool (= (mod (- let170 let86) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (= (mod (- let176 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Bool (and let195 let194 let193 let192 let191 let190 let189 let188 let187 let186 let185 let184 let183 let182))
(define-fun let197 () Bool (= (mod (- let97 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Bool (= (mod (- let103 let9) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Bool (= (mod (- let109 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Bool (= (mod (- let115 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Bool (= (mod (- let121 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Bool (= (mod (- let127 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Bool (= (mod (- let133 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Bool (= (mod (- let139 let51) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Bool (= (mod (- let145 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Bool (= (mod (- let151 let65) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Bool (= (mod (- let157 let72) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Bool (= (mod (- let163 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Bool (= (mod (- let169 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let210 () Bool (= (mod (- let175 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Bool (and let210 let209 let208 let207 let206 let205 let204 let203 let202 let201 let200 let199 let198 let197))
(define-fun let212 () Bool (and let211 let196))
(define-fun let213 () Bool (=> let212 let181))
(define-fun let214 () Bool (not let213))
(define-fun let175!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let91!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let169!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let85!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let163!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let79!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let157!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let72!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let151!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let65!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let145!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let58!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let139!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let51!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let133!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let44!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let127!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let37!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let121!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let30!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let115!p () (Poly Int) (PConst a_def_1_bit10))
(define-fun let23!p () (Poly Int) (PConst a_def_2_bit10))
(define-fun let109!p () (Poly Int) (PConst a_def_1_bit11))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit11))
(define-fun let103!p () (Poly Int) (PConst a_def_1_bit12))
(define-fun let9!p () (Poly Int) (PConst a_def_2_bit12))
(define-fun let97!p () (Poly Int) (PConst a_def_1_bit13))
(define-fun let2!p () (Poly Int) (PConst a_def_2_bit13))
(define-fun let176!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let92!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let170!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let86!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let164!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let80!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let158!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let73!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let152!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let66!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let146!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let59!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let140!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let52!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let134!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let45!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let128!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let38!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let122!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let31!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let116!p () (Poly Int) (PConst b_def_1_bit10))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit10))
(define-fun let110!p () (Poly Int) (PConst b_def_1_bit11))
(define-fun let17!p () (Poly Int) (PConst b_def_2_bit11))
(define-fun let104!p () (Poly Int) (PConst b_def_1_bit12))
(define-fun let10!p () (Poly Int) (PConst b_def_2_bit12))
(define-fun let98!p () (Poly Int) (PConst b_def_1_bit13))
(define-fun let3!p () (Poly Int) (PConst b_def_2_bit13))
(define-fun let1!p () (Poly Int) (PConst 2))
(define-fun let177!p () (Poly Int) (PMul (PMul let176!p let175!p) let1!p))
(define-fun let178!p () (Poly Int) (PNeg let177!p))
(define-fun let179!p () (Poly Int) (PAdd (PAdd let176!p let175!p) let178!p))
(define-fun let171!p () (Poly Int) (PMul (PMul let170!p let169!p) let1!p))
(define-fun let172!p () (Poly Int) (PNeg let171!p))
(define-fun let173!p () (Poly Int) (PAdd (PAdd let170!p let169!p) let172!p))
(define-fun let174!p () (Poly Int) (PMul let173!p let1!p))
(define-fun let165!p () (Poly Int) (PMul (PMul let164!p let163!p) let1!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd let164!p let163!p) let166!p))
(define-fun let78!p () (Poly Int) (PConst 4))
(define-fun let168!p () (Poly Int) (PMul let167!p let78!p))
(define-fun let159!p () (Poly Int) (PMul (PMul let158!p let157!p) let1!p))
(define-fun let160!p () (Poly Int) (PNeg let159!p))
(define-fun let161!p () (Poly Int) (PAdd (PAdd let158!p let157!p) let160!p))
(define-fun let71!p () (Poly Int) (PConst 8))
(define-fun let162!p () (Poly Int) (PMul let161!p let71!p))
(define-fun let153!p () (Poly Int) (PMul (PMul let152!p let151!p) let1!p))
(define-fun let154!p () (Poly Int) (PNeg let153!p))
(define-fun let155!p () (Poly Int) (PAdd (PAdd let152!p let151!p) let154!p))
(define-fun let64!p () (Poly Int) (PConst 16))
(define-fun let156!p () (Poly Int) (PMul let155!p let64!p))
(define-fun let147!p () (Poly Int) (PMul (PMul let146!p let145!p) let1!p))
(define-fun let148!p () (Poly Int) (PNeg let147!p))
(define-fun let149!p () (Poly Int) (PAdd (PAdd let146!p let145!p) let148!p))
(define-fun let57!p () (Poly Int) (PConst 32))
(define-fun let150!p () (Poly Int) (PMul let149!p let57!p))
(define-fun let141!p () (Poly Int) (PMul (PMul let140!p let139!p) let1!p))
(define-fun let142!p () (Poly Int) (PNeg let141!p))
(define-fun let143!p () (Poly Int) (PAdd (PAdd let140!p let139!p) let142!p))
(define-fun let50!p () (Poly Int) (PConst 64))
(define-fun let144!p () (Poly Int) (PMul let143!p let50!p))
(define-fun let135!p () (Poly Int) (PMul (PMul let134!p let133!p) let1!p))
(define-fun let136!p () (Poly Int) (PNeg let135!p))
(define-fun let137!p () (Poly Int) (PAdd (PAdd let134!p let133!p) let136!p))
(define-fun let43!p () (Poly Int) (PConst 128))
(define-fun let138!p () (Poly Int) (PMul let137!p let43!p))
(define-fun let129!p () (Poly Int) (PMul (PMul let128!p let127!p) let1!p))
(define-fun let130!p () (Poly Int) (PNeg let129!p))
(define-fun let131!p () (Poly Int) (PAdd (PAdd let128!p let127!p) let130!p))
(define-fun let36!p () (Poly Int) (PConst 256))
(define-fun let132!p () (Poly Int) (PMul let131!p let36!p))
(define-fun let123!p () (Poly Int) (PMul (PMul let122!p let121!p) let1!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd let122!p let121!p) let124!p))
(define-fun let29!p () (Poly Int) (PConst 512))
(define-fun let126!p () (Poly Int) (PMul let125!p let29!p))
(define-fun let117!p () (Poly Int) (PMul (PMul let116!p let115!p) let1!p))
(define-fun let118!p () (Poly Int) (PNeg let117!p))
(define-fun let119!p () (Poly Int) (PAdd (PAdd let116!p let115!p) let118!p))
(define-fun let22!p () (Poly Int) (PConst 1024))
(define-fun let120!p () (Poly Int) (PMul let119!p let22!p))
(define-fun let111!p () (Poly Int) (PMul (PMul let110!p let109!p) let1!p))
(define-fun let112!p () (Poly Int) (PNeg let111!p))
(define-fun let113!p () (Poly Int) (PAdd (PAdd let110!p let109!p) let112!p))
(define-fun let15!p () (Poly Int) (PConst 2048))
(define-fun let114!p () (Poly Int) (PMul let113!p let15!p))
(define-fun let105!p () (Poly Int) (PMul (PMul let104!p let103!p) let1!p))
(define-fun let106!p () (Poly Int) (PNeg let105!p))
(define-fun let107!p () (Poly Int) (PAdd (PAdd let104!p let103!p) let106!p))
(define-fun let8!p () (Poly Int) (PConst 4096))
(define-fun let108!p () (Poly Int) (PMul let107!p let8!p))
(define-fun let99!p () (Poly Int) (PMul (PMul let98!p let97!p) let1!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let101!p () (Poly Int) (PAdd (PAdd let98!p let97!p) let100!p))
(define-fun let0!p () (Poly Int) (PConst 8192))
(define-fun let102!p () (Poly Int) (PMul let101!p let0!p))
(define-fun let180!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let179!p let174!p) let168!p) let162!p) let156!p) let150!p) let144!p) let138!p) let132!p) let126!p) let120!p) let114!p) let108!p) let102!p))
(define-fun let93!p () (Poly Int) (PMul (PMul let92!p let91!p) let1!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let95!p () (Poly Int) (PAdd (PAdd let92!p let91!p) let94!p))
(define-fun let87!p () (Poly Int) (PMul (PMul let86!p let85!p) let1!p))
(define-fun let88!p () (Poly Int) (PNeg let87!p))
(define-fun let89!p () (Poly Int) (PAdd (PAdd let86!p let85!p) let88!p))
(define-fun let90!p () (Poly Int) (PMul let89!p let1!p))
(define-fun let81!p () (Poly Int) (PMul (PMul let80!p let79!p) let1!p))
(define-fun let82!p () (Poly Int) (PNeg let81!p))
(define-fun let83!p () (Poly Int) (PAdd (PAdd let80!p let79!p) let82!p))
(define-fun let84!p () (Poly Int) (PMul let83!p let78!p))
(define-fun let74!p () (Poly Int) (PMul (PMul let73!p let72!p) let1!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd (PAdd let73!p let72!p) let75!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let71!p))
(define-fun let67!p () (Poly Int) (PMul (PMul let66!p let65!p) let1!p))
(define-fun let68!p () (Poly Int) (PNeg let67!p))
(define-fun let69!p () (Poly Int) (PAdd (PAdd let66!p let65!p) let68!p))
(define-fun let70!p () (Poly Int) (PMul let69!p let64!p))
(define-fun let60!p () (Poly Int) (PMul (PMul let59!p let58!p) let1!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd (PAdd let59!p let58!p) let61!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let57!p))
(define-fun let53!p () (Poly Int) (PMul (PMul let52!p let51!p) let1!p))
(define-fun let54!p () (Poly Int) (PNeg let53!p))
(define-fun let55!p () (Poly Int) (PAdd (PAdd let52!p let51!p) let54!p))
(define-fun let56!p () (Poly Int) (PMul let55!p let50!p))
(define-fun let46!p () (Poly Int) (PMul (PMul let45!p let44!p) let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd (PAdd let45!p let44!p) let47!p))
(define-fun let49!p () (Poly Int) (PMul let48!p let43!p))
(define-fun let39!p () (Poly Int) (PMul (PMul let38!p let37!p) let1!p))
(define-fun let40!p () (Poly Int) (PNeg let39!p))
(define-fun let41!p () (Poly Int) (PAdd (PAdd let38!p let37!p) let40!p))
(define-fun let42!p () (Poly Int) (PMul let41!p let36!p))
(define-fun let32!p () (Poly Int) (PMul (PMul let31!p let30!p) let1!p))
(define-fun let33!p () (Poly Int) (PNeg let32!p))
(define-fun let34!p () (Poly Int) (PAdd (PAdd let31!p let30!p) let33!p))
(define-fun let35!p () (Poly Int) (PMul let34!p let29!p))
(define-fun let25!p () (Poly Int) (PMul (PMul let24!p let23!p) let1!p))
(define-fun let26!p () (Poly Int) (PNeg let25!p))
(define-fun let27!p () (Poly Int) (PAdd (PAdd let24!p let23!p) let26!p))
(define-fun let28!p () (Poly Int) (PMul let27!p let22!p))
(define-fun let18!p () (Poly Int) (PMul (PMul let17!p let16!p) let1!p))
(define-fun let19!p () (Poly Int) (PNeg let18!p))
(define-fun let20!p () (Poly Int) (PAdd (PAdd let17!p let16!p) let19!p))
(define-fun let21!p () (Poly Int) (PMul let20!p let15!p))
(define-fun let11!p () (Poly Int) (PMul (PMul let10!p let9!p) let1!p))
(define-fun let12!p () (Poly Int) (PNeg let11!p))
(define-fun let13!p () (Poly Int) (PAdd (PAdd let10!p let9!p) let12!p))
(define-fun let14!p () (Poly Int) (PMul let13!p let8!p))
(define-fun let4!p () (Poly Int) (PMul (PMul let3!p let2!p) let1!p))
(define-fun let5!p () (Poly Int) (PNeg let4!p))
(define-fun let6!p () (Poly Int) (PAdd (PAdd let3!p let2!p) let5!p))
(define-fun let7!p () (Poly Int) (PMul let6!p let0!p))
(define-fun let96!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let95!p let90!p) let84!p) let77!p) let70!p) let63!p) let56!p) let49!p) let42!p) let35!p) let28!p) let21!p) let14!p) let7!p))
; native part
(assert (>= a_def_2_bit13 0)) ; native 0
(assert (< a_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= b_def_2_bit13 0)) ; native 2
(assert (< b_def_2_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= a_def_2_bit12 0)) ; native 4
(assert (< a_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= b_def_2_bit12 0)) ; native 6
(assert (< b_def_2_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_def_2_bit11 0)) ; native 8
(assert (< a_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= b_def_2_bit11 0)) ; native 10
(assert (< b_def_2_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= a_def_2_bit10 0)) ; native 12
(assert (< a_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= b_def_2_bit10 0)) ; native 14
(assert (< b_def_2_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= a_def_2_bit9 0)) ; native 16
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= b_def_2_bit9 0)) ; native 18
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= a_def_2_bit8 0)) ; native 20
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= b_def_2_bit8 0)) ; native 22
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= a_def_2_bit7 0)) ; native 24
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= b_def_2_bit7 0)) ; native 26
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= a_def_2_bit6 0)) ; native 28
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_def_2_bit6 0)) ; native 30
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= a_def_2_bit5 0)) ; native 32
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= b_def_2_bit5 0)) ; native 34
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= a_def_2_bit4 0)) ; native 36
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= b_def_2_bit4 0)) ; native 38
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= a_def_2_bit3 0)) ; native 40
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= b_def_2_bit3 0)) ; native 42
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= a_def_2_bit2 0)) ; native 44
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= b_def_2_bit2 0)) ; native 46
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= a_def_2_bit1 0)) ; native 48
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= b_def_2_bit1 0)) ; native 50
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= a_def_2_bit0 0)) ; native 52
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= b_def_2_bit0 0)) ; native 54
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= a_def_1_bit13 0)) ; native 56
(assert (< a_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= b_def_1_bit13 0)) ; native 58
(assert (< b_def_1_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= a_def_1_bit12 0)) ; native 60
(assert (< a_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= b_def_1_bit12 0)) ; native 62
(assert (< b_def_1_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= a_def_1_bit11 0)) ; native 64
(assert (< a_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= b_def_1_bit11 0)) ; native 66
(assert (< b_def_1_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= a_def_1_bit10 0)) ; native 68
(assert (< a_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= b_def_1_bit10 0)) ; native 70
(assert (< b_def_1_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= a_def_1_bit9 0)) ; native 72
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= b_def_1_bit9 0)) ; native 74
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= a_def_1_bit8 0)) ; native 76
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= b_def_1_bit8 0)) ; native 78
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= a_def_1_bit7 0)) ; native 80
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= b_def_1_bit7 0)) ; native 82
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= a_def_1_bit6 0)) ; native 84
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= b_def_1_bit6 0)) ; native 86
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= a_def_1_bit5 0)) ; native 88
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert (>= b_def_1_bit5 0)) ; native 90
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 91
(assert (>= a_def_1_bit4 0)) ; native 92
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 93
(assert (>= b_def_1_bit4 0)) ; native 94
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 95
(assert (>= a_def_1_bit3 0)) ; native 96
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 97
(assert (>= b_def_1_bit3 0)) ; native 98
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 99
(assert (>= a_def_1_bit2 0)) ; native 100
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 101
(assert (>= b_def_1_bit2 0)) ; native 102
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 103
(assert (>= a_def_1_bit1 0)) ; native 104
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 105
(assert (>= b_def_1_bit1 0)) ; native 106
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 107
(assert (>= a_def_1_bit0 0)) ; native 108
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 109
(assert (>= b_def_1_bit0 0)) ; native 110
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 111
(assert let210) ; native 112
(assert let209) ; native 113
(assert let208) ; native 114
(assert let207) ; native 115
(assert let206) ; native 116
(assert let205) ; native 117
(assert let204) ; native 118
(assert let203) ; native 119
(assert let202) ; native 120
(assert let201) ; native 121
(assert let200) ; native 122
(assert let199) ; native 123
(assert let198) ; native 124
(assert let197) ; native 125
(assert let195) ; native 126
(assert let194) ; native 127
(assert let193) ; native 128
(assert let192) ; native 129
(assert let191) ; native 130
(assert let190) ; native 131
(assert let189) ; native 132
(assert let188) ; native 133
(assert let187) ; native 134
(assert let186) ; native 135
(assert let185) ; native 136
(assert let184) ; native 137
(assert let183) ; native 138
(assert let182) ; native 139
(assert (not let181)) ; native 140
; algebraic part
(assert (eqmodP1 let175!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let169!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let163!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let157!p let72!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let151!p let65!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let145!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let139!p let51!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let133!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let127!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let121!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let115!p let23!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let109!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let103!p let9!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let97!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let176!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let170!p let86!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let164!p let80!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let158!p let73!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let152!p let66!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let146!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let140!p let52!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let134!p let45!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let128!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let122!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let116!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let110!p let17!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let104!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let98!p let3!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (not (eqmodP1 let180!p let96!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 140
(check-sat)
(exit)
