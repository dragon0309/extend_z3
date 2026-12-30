; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_10.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 20/20/20/20 disj 0/0/0/0 neg 1/1/1/1 other 80/0/80/0; selectors 0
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
(declare-fun b_def_2_bit9 () Int)
(declare-fun a_def_2_bit9 () Int)
(declare-fun b_def_2_bit8 () Int)
(declare-fun a_def_2_bit8 () Int)
(declare-fun b_def_2_bit7 () Int)
(declare-fun a_def_2_bit7 () Int)
(declare-fun b_def_2_bit6 () Int)
(declare-fun a_def_2_bit6 () Int)
(declare-fun b_def_2_bit5 () Int)
(declare-fun a_def_2_bit5 () Int)
(declare-fun b_def_2_bit4 () Int)
(declare-fun a_def_2_bit4 () Int)
(declare-fun b_def_2_bit3 () Int)
(declare-fun a_def_2_bit3 () Int)
(declare-fun b_def_2_bit2 () Int)
(declare-fun a_def_2_bit2 () Int)
(declare-fun b_def_2_bit1 () Int)
(declare-fun a_def_2_bit1 () Int)
(declare-fun b_def_2_bit0 () Int)
(declare-fun a_def_2_bit0 () Int)
(declare-fun b_def_1_bit9 () Int)
(declare-fun a_def_1_bit9 () Int)
(declare-fun b_def_1_bit8 () Int)
(declare-fun a_def_1_bit8 () Int)
(declare-fun b_def_1_bit7 () Int)
(declare-fun a_def_1_bit7 () Int)
(declare-fun b_def_1_bit6 () Int)
(declare-fun a_def_1_bit6 () Int)
(declare-fun b_def_1_bit5 () Int)
(declare-fun a_def_1_bit5 () Int)
(declare-fun b_def_1_bit4 () Int)
(declare-fun a_def_1_bit4 () Int)
(declare-fun b_def_1_bit3 () Int)
(declare-fun a_def_1_bit3 () Int)
(declare-fun b_def_1_bit2 () Int)
(declare-fun a_def_1_bit2 () Int)
(declare-fun b_def_1_bit1 () Int)
(declare-fun a_def_1_bit1 () Int)
(declare-fun b_def_1_bit0 () Int)
(declare-fun a_def_1_bit0 () Int)
(define-fun let0 () Int 512)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit9)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit9)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 256)
(define-fun let13 () Int b_def_2_bit8)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit8)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 128)
(define-fun let24 () Int b_def_2_bit7)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit7)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 64)
(define-fun let35 () Int b_def_2_bit6)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit6)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 32)
(define-fun let46 () Int b_def_2_bit5)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit5)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 16)
(define-fun let57 () Int b_def_2_bit4)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit4)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 8)
(define-fun let68 () Int b_def_2_bit3)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit3)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int 4)
(define-fun let79 () Int b_def_2_bit2)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int a_def_2_bit2)
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int (* let87 let78))
(define-fun let89 () Int 2)
(define-fun let90 () Int b_def_2_bit1)
(define-fun let91 () Int (- let90))
(define-fun let92 () Int (+ let91 let1))
(define-fun let93 () Int a_def_2_bit1)
(define-fun let94 () Int (- let93))
(define-fun let95 () Int (+ let94 let1))
(define-fun let96 () Int (* let95 let92))
(define-fun let97 () Int (- let96))
(define-fun let98 () Int (+ let97 let1))
(define-fun let99 () Int (* let98 let89))
(define-fun let100 () Int b_def_2_bit0)
(define-fun let101 () Int (- let100))
(define-fun let102 () Int (+ let101 let1))
(define-fun let103 () Int a_def_2_bit0)
(define-fun let104 () Int (- let103))
(define-fun let105 () Int (+ let104 let1))
(define-fun let106 () Int (* let105 let102))
(define-fun let107 () Int (- let106))
(define-fun let108 () Int (+ let107 let1))
(define-fun let109 () Int (+ let108 let99 let88 let77 let66 let55 let44 let33 let22 let11))
(define-fun let110 () Int b_def_1_bit9)
(define-fun let111 () Int (- let110))
(define-fun let112 () Int (+ let111 let1))
(define-fun let113 () Int a_def_1_bit9)
(define-fun let114 () Int (- let113))
(define-fun let115 () Int (+ let114 let1))
(define-fun let116 () Int (* let115 let112))
(define-fun let117 () Int (- let116))
(define-fun let118 () Int (+ let117 let1))
(define-fun let119 () Int (* let118 let0))
(define-fun let120 () Int b_def_1_bit8)
(define-fun let121 () Int (- let120))
(define-fun let122 () Int (+ let121 let1))
(define-fun let123 () Int a_def_1_bit8)
(define-fun let124 () Int (- let123))
(define-fun let125 () Int (+ let124 let1))
(define-fun let126 () Int (* let125 let122))
(define-fun let127 () Int (- let126))
(define-fun let128 () Int (+ let127 let1))
(define-fun let129 () Int (* let128 let12))
(define-fun let130 () Int b_def_1_bit7)
(define-fun let131 () Int (- let130))
(define-fun let132 () Int (+ let131 let1))
(define-fun let133 () Int a_def_1_bit7)
(define-fun let134 () Int (- let133))
(define-fun let135 () Int (+ let134 let1))
(define-fun let136 () Int (* let135 let132))
(define-fun let137 () Int (- let136))
(define-fun let138 () Int (+ let137 let1))
(define-fun let139 () Int (* let138 let23))
(define-fun let140 () Int b_def_1_bit6)
(define-fun let141 () Int (- let140))
(define-fun let142 () Int (+ let141 let1))
(define-fun let143 () Int a_def_1_bit6)
(define-fun let144 () Int (- let143))
(define-fun let145 () Int (+ let144 let1))
(define-fun let146 () Int (* let145 let142))
(define-fun let147 () Int (- let146))
(define-fun let148 () Int (+ let147 let1))
(define-fun let149 () Int (* let148 let34))
(define-fun let150 () Int b_def_1_bit5)
(define-fun let151 () Int (- let150))
(define-fun let152 () Int (+ let151 let1))
(define-fun let153 () Int a_def_1_bit5)
(define-fun let154 () Int (- let153))
(define-fun let155 () Int (+ let154 let1))
(define-fun let156 () Int (* let155 let152))
(define-fun let157 () Int (- let156))
(define-fun let158 () Int (+ let157 let1))
(define-fun let159 () Int (* let158 let45))
(define-fun let160 () Int b_def_1_bit4)
(define-fun let161 () Int (- let160))
(define-fun let162 () Int (+ let161 let1))
(define-fun let163 () Int a_def_1_bit4)
(define-fun let164 () Int (- let163))
(define-fun let165 () Int (+ let164 let1))
(define-fun let166 () Int (* let165 let162))
(define-fun let167 () Int (- let166))
(define-fun let168 () Int (+ let167 let1))
(define-fun let169 () Int (* let168 let56))
(define-fun let170 () Int b_def_1_bit3)
(define-fun let171 () Int (- let170))
(define-fun let172 () Int (+ let171 let1))
(define-fun let173 () Int a_def_1_bit3)
(define-fun let174 () Int (- let173))
(define-fun let175 () Int (+ let174 let1))
(define-fun let176 () Int (* let175 let172))
(define-fun let177 () Int (- let176))
(define-fun let178 () Int (+ let177 let1))
(define-fun let179 () Int (* let178 let67))
(define-fun let180 () Int b_def_1_bit2)
(define-fun let181 () Int (- let180))
(define-fun let182 () Int (+ let181 let1))
(define-fun let183 () Int a_def_1_bit2)
(define-fun let184 () Int (- let183))
(define-fun let185 () Int (+ let184 let1))
(define-fun let186 () Int (* let185 let182))
(define-fun let187 () Int (- let186))
(define-fun let188 () Int (+ let187 let1))
(define-fun let189 () Int (* let188 let78))
(define-fun let190 () Int b_def_1_bit1)
(define-fun let191 () Int (- let190))
(define-fun let192 () Int (+ let191 let1))
(define-fun let193 () Int a_def_1_bit1)
(define-fun let194 () Int (- let193))
(define-fun let195 () Int (+ let194 let1))
(define-fun let196 () Int (* let195 let192))
(define-fun let197 () Int (- let196))
(define-fun let198 () Int (+ let197 let1))
(define-fun let199 () Int (* let198 let89))
(define-fun let200 () Int b_def_1_bit0)
(define-fun let201 () Int (- let200))
(define-fun let202 () Int (+ let201 let1))
(define-fun let203 () Int a_def_1_bit0)
(define-fun let204 () Int (- let203))
(define-fun let205 () Int (+ let204 let1))
(define-fun let206 () Int (* let205 let202))
(define-fun let207 () Int (- let206))
(define-fun let208 () Int (+ let207 let1))
(define-fun let209 () Int (+ let208 let199 let189 let179 let169 let159 let149 let139 let129 let119))
(define-fun let210 () Bool (= (mod (- let209 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Bool (= (mod (- let110 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let212 () Bool (= (mod (- let120 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Bool (= (mod (- let130 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let214 () Bool (= (mod (- let140 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Bool (= (mod (- let150 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let216 () Bool (= (mod (- let160 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Bool (= (mod (- let170 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let218 () Bool (= (mod (- let180 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Bool (= (mod (- let190 let90) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let220 () Bool (= (mod (- let200 let100) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Bool (and let220 let219 let218 let217 let216 let215 let214 let213 let212 let211))
(define-fun let222 () Bool (= (mod (- let113 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Bool (= (mod (- let123 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let224 () Bool (= (mod (- let133 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Bool (= (mod (- let143 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let226 () Bool (= (mod (- let153 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let227 () Bool (= (mod (- let163 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let228 () Bool (= (mod (- let173 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let229 () Bool (= (mod (- let183 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let230 () Bool (= (mod (- let193 let93) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let231 () Bool (= (mod (- let203 let103) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let232 () Bool (and let231 let230 let229 let228 let227 let226 let225 let224 let223 let222))
(define-fun let233 () Bool (and let232 let221))
(define-fun let234 () Bool (=> let233 let210))
(define-fun let235 () Bool (not let234))
(define-fun let203!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let103!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let193!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let93!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let183!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let173!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let163!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let153!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let143!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let133!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let123!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let113!p () (Poly Int) (PConst a_def_1_bit9))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit9))
(define-fun let200!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let100!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let190!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let90!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let180!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let170!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let160!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let150!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let140!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let130!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let120!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let110!p () (Poly Int) (PConst b_def_1_bit9))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit9))
(define-fun let204!p () (Poly Int) (PNeg let203!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let205!p () (Poly Int) (PAdd let204!p let1!p))
(define-fun let201!p () (Poly Int) (PNeg let200!p))
(define-fun let202!p () (Poly Int) (PAdd let201!p let1!p))
(define-fun let206!p () (Poly Int) (PMul let205!p let202!p))
(define-fun let207!p () (Poly Int) (PNeg let206!p))
(define-fun let208!p () (Poly Int) (PAdd let207!p let1!p))
(define-fun let194!p () (Poly Int) (PNeg let193!p))
(define-fun let195!p () (Poly Int) (PAdd let194!p let1!p))
(define-fun let191!p () (Poly Int) (PNeg let190!p))
(define-fun let192!p () (Poly Int) (PAdd let191!p let1!p))
(define-fun let196!p () (Poly Int) (PMul let195!p let192!p))
(define-fun let197!p () (Poly Int) (PNeg let196!p))
(define-fun let198!p () (Poly Int) (PAdd let197!p let1!p))
(define-fun let89!p () (Poly Int) (PConst 2))
(define-fun let199!p () (Poly Int) (PMul let198!p let89!p))
(define-fun let184!p () (Poly Int) (PNeg let183!p))
(define-fun let185!p () (Poly Int) (PAdd let184!p let1!p))
(define-fun let181!p () (Poly Int) (PNeg let180!p))
(define-fun let182!p () (Poly Int) (PAdd let181!p let1!p))
(define-fun let186!p () (Poly Int) (PMul let185!p let182!p))
(define-fun let187!p () (Poly Int) (PNeg let186!p))
(define-fun let188!p () (Poly Int) (PAdd let187!p let1!p))
(define-fun let78!p () (Poly Int) (PConst 4))
(define-fun let189!p () (Poly Int) (PMul let188!p let78!p))
(define-fun let174!p () (Poly Int) (PNeg let173!p))
(define-fun let175!p () (Poly Int) (PAdd let174!p let1!p))
(define-fun let171!p () (Poly Int) (PNeg let170!p))
(define-fun let172!p () (Poly Int) (PAdd let171!p let1!p))
(define-fun let176!p () (Poly Int) (PMul let175!p let172!p))
(define-fun let177!p () (Poly Int) (PNeg let176!p))
(define-fun let178!p () (Poly Int) (PAdd let177!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 8))
(define-fun let179!p () (Poly Int) (PMul let178!p let67!p))
(define-fun let164!p () (Poly Int) (PNeg let163!p))
(define-fun let165!p () (Poly Int) (PAdd let164!p let1!p))
(define-fun let161!p () (Poly Int) (PNeg let160!p))
(define-fun let162!p () (Poly Int) (PAdd let161!p let1!p))
(define-fun let166!p () (Poly Int) (PMul let165!p let162!p))
(define-fun let167!p () (Poly Int) (PNeg let166!p))
(define-fun let168!p () (Poly Int) (PAdd let167!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 16))
(define-fun let169!p () (Poly Int) (PMul let168!p let56!p))
(define-fun let154!p () (Poly Int) (PNeg let153!p))
(define-fun let155!p () (Poly Int) (PAdd let154!p let1!p))
(define-fun let151!p () (Poly Int) (PNeg let150!p))
(define-fun let152!p () (Poly Int) (PAdd let151!p let1!p))
(define-fun let156!p () (Poly Int) (PMul let155!p let152!p))
(define-fun let157!p () (Poly Int) (PNeg let156!p))
(define-fun let158!p () (Poly Int) (PAdd let157!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 32))
(define-fun let159!p () (Poly Int) (PMul let158!p let45!p))
(define-fun let144!p () (Poly Int) (PNeg let143!p))
(define-fun let145!p () (Poly Int) (PAdd let144!p let1!p))
(define-fun let141!p () (Poly Int) (PNeg let140!p))
(define-fun let142!p () (Poly Int) (PAdd let141!p let1!p))
(define-fun let146!p () (Poly Int) (PMul let145!p let142!p))
(define-fun let147!p () (Poly Int) (PNeg let146!p))
(define-fun let148!p () (Poly Int) (PAdd let147!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 64))
(define-fun let149!p () (Poly Int) (PMul let148!p let34!p))
(define-fun let134!p () (Poly Int) (PNeg let133!p))
(define-fun let135!p () (Poly Int) (PAdd let134!p let1!p))
(define-fun let131!p () (Poly Int) (PNeg let130!p))
(define-fun let132!p () (Poly Int) (PAdd let131!p let1!p))
(define-fun let136!p () (Poly Int) (PMul let135!p let132!p))
(define-fun let137!p () (Poly Int) (PNeg let136!p))
(define-fun let138!p () (Poly Int) (PAdd let137!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 128))
(define-fun let139!p () (Poly Int) (PMul let138!p let23!p))
(define-fun let124!p () (Poly Int) (PNeg let123!p))
(define-fun let125!p () (Poly Int) (PAdd let124!p let1!p))
(define-fun let121!p () (Poly Int) (PNeg let120!p))
(define-fun let122!p () (Poly Int) (PAdd let121!p let1!p))
(define-fun let126!p () (Poly Int) (PMul let125!p let122!p))
(define-fun let127!p () (Poly Int) (PNeg let126!p))
(define-fun let128!p () (Poly Int) (PAdd let127!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 256))
(define-fun let129!p () (Poly Int) (PMul let128!p let12!p))
(define-fun let114!p () (Poly Int) (PNeg let113!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let1!p))
(define-fun let111!p () (Poly Int) (PNeg let110!p))
(define-fun let112!p () (Poly Int) (PAdd let111!p let1!p))
(define-fun let116!p () (Poly Int) (PMul let115!p let112!p))
(define-fun let117!p () (Poly Int) (PNeg let116!p))
(define-fun let118!p () (Poly Int) (PAdd let117!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 512))
(define-fun let119!p () (Poly Int) (PMul let118!p let0!p))
(define-fun let209!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let208!p let199!p) let189!p) let179!p) let169!p) let159!p) let149!p) let139!p) let129!p) let119!p))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let1!p))
(define-fun let101!p () (Poly Int) (PNeg let100!p))
(define-fun let102!p () (Poly Int) (PAdd let101!p let1!p))
(define-fun let106!p () (Poly Int) (PMul let105!p let102!p))
(define-fun let107!p () (Poly Int) (PNeg let106!p))
(define-fun let108!p () (Poly Int) (PAdd let107!p let1!p))
(define-fun let94!p () (Poly Int) (PNeg let93!p))
(define-fun let95!p () (Poly Int) (PAdd let94!p let1!p))
(define-fun let91!p () (Poly Int) (PNeg let90!p))
(define-fun let92!p () (Poly Int) (PAdd let91!p let1!p))
(define-fun let96!p () (Poly Int) (PMul let95!p let92!p))
(define-fun let97!p () (Poly Int) (PNeg let96!p))
(define-fun let98!p () (Poly Int) (PAdd let97!p let1!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let89!p))
(define-fun let83!p () (Poly Int) (PNeg let82!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let1!p))
(define-fun let80!p () (Poly Int) (PNeg let79!p))
(define-fun let81!p () (Poly Int) (PAdd let80!p let1!p))
(define-fun let85!p () (Poly Int) (PMul let84!p let81!p))
(define-fun let86!p () (Poly Int) (PNeg let85!p))
(define-fun let87!p () (Poly Int) (PAdd let86!p let1!p))
(define-fun let88!p () (Poly Int) (PMul let87!p let78!p))
(define-fun let72!p () (Poly Int) (PNeg let71!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let1!p))
(define-fun let69!p () (Poly Int) (PNeg let68!p))
(define-fun let70!p () (Poly Int) (PAdd let69!p let1!p))
(define-fun let74!p () (Poly Int) (PMul let73!p let70!p))
(define-fun let75!p () (Poly Int) (PNeg let74!p))
(define-fun let76!p () (Poly Int) (PAdd let75!p let1!p))
(define-fun let77!p () (Poly Int) (PMul let76!p let67!p))
(define-fun let61!p () (Poly Int) (PNeg let60!p))
(define-fun let62!p () (Poly Int) (PAdd let61!p let1!p))
(define-fun let58!p () (Poly Int) (PNeg let57!p))
(define-fun let59!p () (Poly Int) (PAdd let58!p let1!p))
(define-fun let63!p () (Poly Int) (PMul let62!p let59!p))
(define-fun let64!p () (Poly Int) (PNeg let63!p))
(define-fun let65!p () (Poly Int) (PAdd let64!p let1!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let56!p))
(define-fun let50!p () (Poly Int) (PNeg let49!p))
(define-fun let51!p () (Poly Int) (PAdd let50!p let1!p))
(define-fun let47!p () (Poly Int) (PNeg let46!p))
(define-fun let48!p () (Poly Int) (PAdd let47!p let1!p))
(define-fun let52!p () (Poly Int) (PMul let51!p let48!p))
(define-fun let53!p () (Poly Int) (PNeg let52!p))
(define-fun let54!p () (Poly Int) (PAdd let53!p let1!p))
(define-fun let55!p () (Poly Int) (PMul let54!p let45!p))
(define-fun let39!p () (Poly Int) (PNeg let38!p))
(define-fun let40!p () (Poly Int) (PAdd let39!p let1!p))
(define-fun let36!p () (Poly Int) (PNeg let35!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let1!p))
(define-fun let41!p () (Poly Int) (PMul let40!p let37!p))
(define-fun let42!p () (Poly Int) (PNeg let41!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let1!p))
(define-fun let44!p () (Poly Int) (PMul let43!p let34!p))
(define-fun let28!p () (Poly Int) (PNeg let27!p))
(define-fun let29!p () (Poly Int) (PAdd let28!p let1!p))
(define-fun let25!p () (Poly Int) (PNeg let24!p))
(define-fun let26!p () (Poly Int) (PAdd let25!p let1!p))
(define-fun let30!p () (Poly Int) (PMul let29!p let26!p))
(define-fun let31!p () (Poly Int) (PNeg let30!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let1!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let23!p))
(define-fun let17!p () (Poly Int) (PNeg let16!p))
(define-fun let18!p () (Poly Int) (PAdd let17!p let1!p))
(define-fun let14!p () (Poly Int) (PNeg let13!p))
(define-fun let15!p () (Poly Int) (PAdd let14!p let1!p))
(define-fun let19!p () (Poly Int) (PMul let18!p let15!p))
(define-fun let20!p () (Poly Int) (PNeg let19!p))
(define-fun let21!p () (Poly Int) (PAdd let20!p let1!p))
(define-fun let22!p () (Poly Int) (PMul let21!p let12!p))
(define-fun let6!p () (Poly Int) (PNeg let5!p))
(define-fun let7!p () (Poly Int) (PAdd let6!p let1!p))
(define-fun let3!p () (Poly Int) (PNeg let2!p))
(define-fun let4!p () (Poly Int) (PAdd let3!p let1!p))
(define-fun let8!p () (Poly Int) (PMul let7!p let4!p))
(define-fun let9!p () (Poly Int) (PNeg let8!p))
(define-fun let10!p () (Poly Int) (PAdd let9!p let1!p))
(define-fun let11!p () (Poly Int) (PMul let10!p let0!p))
(define-fun let109!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let108!p let99!p) let88!p) let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit9 0)) ; native 0
(assert (< b_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit9 0)) ; native 2
(assert (< a_def_2_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit8 0)) ; native 4
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit8 0)) ; native 6
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit7 0)) ; native 8
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit7 0)) ; native 10
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit6 0)) ; native 12
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit6 0)) ; native 14
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit5 0)) ; native 16
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit5 0)) ; native 18
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit4 0)) ; native 20
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit4 0)) ; native 22
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit3 0)) ; native 24
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit3 0)) ; native 26
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit2 0)) ; native 28
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit2 0)) ; native 30
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit1 0)) ; native 32
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_2_bit1 0)) ; native 34
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_2_bit0 0)) ; native 36
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_2_bit0 0)) ; native 38
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_1_bit9 0)) ; native 40
(assert (< b_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit9 0)) ; native 42
(assert (< a_def_1_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_1_bit8 0)) ; native 44
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit8 0)) ; native 46
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_1_bit7 0)) ; native 48
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit7 0)) ; native 50
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_1_bit6 0)) ; native 52
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit6 0)) ; native 54
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_1_bit5 0)) ; native 56
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit5 0)) ; native 58
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_1_bit4 0)) ; native 60
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit4 0)) ; native 62
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_1_bit3 0)) ; native 64
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit3 0)) ; native 66
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_1_bit2 0)) ; native 68
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit2 0)) ; native 70
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= b_def_1_bit1 0)) ; native 72
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= a_def_1_bit1 0)) ; native 74
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= b_def_1_bit0 0)) ; native 76
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= a_def_1_bit0 0)) ; native 78
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert let231) ; native 80
(assert let230) ; native 81
(assert let229) ; native 82
(assert let228) ; native 83
(assert let227) ; native 84
(assert let226) ; native 85
(assert let225) ; native 86
(assert let224) ; native 87
(assert let223) ; native 88
(assert let222) ; native 89
(assert let220) ; native 90
(assert let219) ; native 91
(assert let218) ; native 92
(assert let217) ; native 93
(assert let216) ; native 94
(assert let215) ; native 95
(assert let214) ; native 96
(assert let213) ; native 97
(assert let212) ; native 98
(assert let211) ; native 99
(assert (not let210)) ; native 100
; algebraic part
(assert (eqmodP1 let203!p let103!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let193!p let93!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let183!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let173!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let163!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let153!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let143!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let133!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let123!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let113!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (eqmodP1 let200!p let100!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let190!p let90!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let180!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let170!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let160!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let150!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let140!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let130!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let120!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let110!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (not (eqmodP1 let209!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 100
(check-sat)
(exit)
