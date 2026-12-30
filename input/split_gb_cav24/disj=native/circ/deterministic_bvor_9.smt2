; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/deterministic_bvor_9.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 18/18/18/18 disj 0/0/0/0 neg 1/1/1/1 other 72/0/72/0; selectors 0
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
(define-fun let0 () Int 256)
(define-fun let1 () Int 1)
(define-fun let2 () Int b_def_2_bit8)
(define-fun let3 () Int (- let2))
(define-fun let4 () Int (+ let3 let1))
(define-fun let5 () Int a_def_2_bit8)
(define-fun let6 () Int (- let5))
(define-fun let7 () Int (+ let6 let1))
(define-fun let8 () Int (* let7 let4))
(define-fun let9 () Int (- let8))
(define-fun let10 () Int (+ let9 let1))
(define-fun let11 () Int (* let10 let0))
(define-fun let12 () Int 128)
(define-fun let13 () Int b_def_2_bit7)
(define-fun let14 () Int (- let13))
(define-fun let15 () Int (+ let14 let1))
(define-fun let16 () Int a_def_2_bit7)
(define-fun let17 () Int (- let16))
(define-fun let18 () Int (+ let17 let1))
(define-fun let19 () Int (* let18 let15))
(define-fun let20 () Int (- let19))
(define-fun let21 () Int (+ let20 let1))
(define-fun let22 () Int (* let21 let12))
(define-fun let23 () Int 64)
(define-fun let24 () Int b_def_2_bit6)
(define-fun let25 () Int (- let24))
(define-fun let26 () Int (+ let25 let1))
(define-fun let27 () Int a_def_2_bit6)
(define-fun let28 () Int (- let27))
(define-fun let29 () Int (+ let28 let1))
(define-fun let30 () Int (* let29 let26))
(define-fun let31 () Int (- let30))
(define-fun let32 () Int (+ let31 let1))
(define-fun let33 () Int (* let32 let23))
(define-fun let34 () Int 32)
(define-fun let35 () Int b_def_2_bit5)
(define-fun let36 () Int (- let35))
(define-fun let37 () Int (+ let36 let1))
(define-fun let38 () Int a_def_2_bit5)
(define-fun let39 () Int (- let38))
(define-fun let40 () Int (+ let39 let1))
(define-fun let41 () Int (* let40 let37))
(define-fun let42 () Int (- let41))
(define-fun let43 () Int (+ let42 let1))
(define-fun let44 () Int (* let43 let34))
(define-fun let45 () Int 16)
(define-fun let46 () Int b_def_2_bit4)
(define-fun let47 () Int (- let46))
(define-fun let48 () Int (+ let47 let1))
(define-fun let49 () Int a_def_2_bit4)
(define-fun let50 () Int (- let49))
(define-fun let51 () Int (+ let50 let1))
(define-fun let52 () Int (* let51 let48))
(define-fun let53 () Int (- let52))
(define-fun let54 () Int (+ let53 let1))
(define-fun let55 () Int (* let54 let45))
(define-fun let56 () Int 8)
(define-fun let57 () Int b_def_2_bit3)
(define-fun let58 () Int (- let57))
(define-fun let59 () Int (+ let58 let1))
(define-fun let60 () Int a_def_2_bit3)
(define-fun let61 () Int (- let60))
(define-fun let62 () Int (+ let61 let1))
(define-fun let63 () Int (* let62 let59))
(define-fun let64 () Int (- let63))
(define-fun let65 () Int (+ let64 let1))
(define-fun let66 () Int (* let65 let56))
(define-fun let67 () Int 4)
(define-fun let68 () Int b_def_2_bit2)
(define-fun let69 () Int (- let68))
(define-fun let70 () Int (+ let69 let1))
(define-fun let71 () Int a_def_2_bit2)
(define-fun let72 () Int (- let71))
(define-fun let73 () Int (+ let72 let1))
(define-fun let74 () Int (* let73 let70))
(define-fun let75 () Int (- let74))
(define-fun let76 () Int (+ let75 let1))
(define-fun let77 () Int (* let76 let67))
(define-fun let78 () Int 2)
(define-fun let79 () Int b_def_2_bit1)
(define-fun let80 () Int (- let79))
(define-fun let81 () Int (+ let80 let1))
(define-fun let82 () Int a_def_2_bit1)
(define-fun let83 () Int (- let82))
(define-fun let84 () Int (+ let83 let1))
(define-fun let85 () Int (* let84 let81))
(define-fun let86 () Int (- let85))
(define-fun let87 () Int (+ let86 let1))
(define-fun let88 () Int (* let87 let78))
(define-fun let89 () Int b_def_2_bit0)
(define-fun let90 () Int (- let89))
(define-fun let91 () Int (+ let90 let1))
(define-fun let92 () Int a_def_2_bit0)
(define-fun let93 () Int (- let92))
(define-fun let94 () Int (+ let93 let1))
(define-fun let95 () Int (* let94 let91))
(define-fun let96 () Int (- let95))
(define-fun let97 () Int (+ let96 let1))
(define-fun let98 () Int (+ let97 let88 let77 let66 let55 let44 let33 let22 let11))
(define-fun let99 () Int b_def_1_bit8)
(define-fun let100 () Int (- let99))
(define-fun let101 () Int (+ let100 let1))
(define-fun let102 () Int a_def_1_bit8)
(define-fun let103 () Int (- let102))
(define-fun let104 () Int (+ let103 let1))
(define-fun let105 () Int (* let104 let101))
(define-fun let106 () Int (- let105))
(define-fun let107 () Int (+ let106 let1))
(define-fun let108 () Int (* let107 let0))
(define-fun let109 () Int b_def_1_bit7)
(define-fun let110 () Int (- let109))
(define-fun let111 () Int (+ let110 let1))
(define-fun let112 () Int a_def_1_bit7)
(define-fun let113 () Int (- let112))
(define-fun let114 () Int (+ let113 let1))
(define-fun let115 () Int (* let114 let111))
(define-fun let116 () Int (- let115))
(define-fun let117 () Int (+ let116 let1))
(define-fun let118 () Int (* let117 let12))
(define-fun let119 () Int b_def_1_bit6)
(define-fun let120 () Int (- let119))
(define-fun let121 () Int (+ let120 let1))
(define-fun let122 () Int a_def_1_bit6)
(define-fun let123 () Int (- let122))
(define-fun let124 () Int (+ let123 let1))
(define-fun let125 () Int (* let124 let121))
(define-fun let126 () Int (- let125))
(define-fun let127 () Int (+ let126 let1))
(define-fun let128 () Int (* let127 let23))
(define-fun let129 () Int b_def_1_bit5)
(define-fun let130 () Int (- let129))
(define-fun let131 () Int (+ let130 let1))
(define-fun let132 () Int a_def_1_bit5)
(define-fun let133 () Int (- let132))
(define-fun let134 () Int (+ let133 let1))
(define-fun let135 () Int (* let134 let131))
(define-fun let136 () Int (- let135))
(define-fun let137 () Int (+ let136 let1))
(define-fun let138 () Int (* let137 let34))
(define-fun let139 () Int b_def_1_bit4)
(define-fun let140 () Int (- let139))
(define-fun let141 () Int (+ let140 let1))
(define-fun let142 () Int a_def_1_bit4)
(define-fun let143 () Int (- let142))
(define-fun let144 () Int (+ let143 let1))
(define-fun let145 () Int (* let144 let141))
(define-fun let146 () Int (- let145))
(define-fun let147 () Int (+ let146 let1))
(define-fun let148 () Int (* let147 let45))
(define-fun let149 () Int b_def_1_bit3)
(define-fun let150 () Int (- let149))
(define-fun let151 () Int (+ let150 let1))
(define-fun let152 () Int a_def_1_bit3)
(define-fun let153 () Int (- let152))
(define-fun let154 () Int (+ let153 let1))
(define-fun let155 () Int (* let154 let151))
(define-fun let156 () Int (- let155))
(define-fun let157 () Int (+ let156 let1))
(define-fun let158 () Int (* let157 let56))
(define-fun let159 () Int b_def_1_bit2)
(define-fun let160 () Int (- let159))
(define-fun let161 () Int (+ let160 let1))
(define-fun let162 () Int a_def_1_bit2)
(define-fun let163 () Int (- let162))
(define-fun let164 () Int (+ let163 let1))
(define-fun let165 () Int (* let164 let161))
(define-fun let166 () Int (- let165))
(define-fun let167 () Int (+ let166 let1))
(define-fun let168 () Int (* let167 let67))
(define-fun let169 () Int b_def_1_bit1)
(define-fun let170 () Int (- let169))
(define-fun let171 () Int (+ let170 let1))
(define-fun let172 () Int a_def_1_bit1)
(define-fun let173 () Int (- let172))
(define-fun let174 () Int (+ let173 let1))
(define-fun let175 () Int (* let174 let171))
(define-fun let176 () Int (- let175))
(define-fun let177 () Int (+ let176 let1))
(define-fun let178 () Int (* let177 let78))
(define-fun let179 () Int b_def_1_bit0)
(define-fun let180 () Int (- let179))
(define-fun let181 () Int (+ let180 let1))
(define-fun let182 () Int a_def_1_bit0)
(define-fun let183 () Int (- let182))
(define-fun let184 () Int (+ let183 let1))
(define-fun let185 () Int (* let184 let181))
(define-fun let186 () Int (- let185))
(define-fun let187 () Int (+ let186 let1))
(define-fun let188 () Int (+ let187 let178 let168 let158 let148 let138 let128 let118 let108))
(define-fun let189 () Bool (= (mod (- let188 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let190 () Bool (= (mod (- let99 let2) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let191 () Bool (= (mod (- let109 let13) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Bool (= (mod (- let119 let24) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let193 () Bool (= (mod (- let129 let35) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Bool (= (mod (- let139 let46) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let195 () Bool (= (mod (- let149 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Bool (= (mod (- let159 let68) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let197 () Bool (= (mod (- let169 let79) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Bool (= (mod (- let179 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let199 () Bool (and let198 let197 let196 let195 let194 let193 let192 let191 let190))
(define-fun let200 () Bool (= (mod (- let102 let5) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let201 () Bool (= (mod (- let112 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Bool (= (mod (- let122 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let203 () Bool (= (mod (- let132 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Bool (= (mod (- let142 let49) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let205 () Bool (= (mod (- let152 let60) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Bool (= (mod (- let162 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let207 () Bool (= (mod (- let172 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Bool (= (mod (- let182 let92) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let209 () Bool (and let208 let207 let206 let205 let204 let203 let202 let201 let200))
(define-fun let210 () Bool (and let209 let199))
(define-fun let211 () Bool (=> let210 let189))
(define-fun let212 () Bool (not let211))
(define-fun let182!p () (Poly Int) (PConst a_def_1_bit0))
(define-fun let92!p () (Poly Int) (PConst a_def_2_bit0))
(define-fun let172!p () (Poly Int) (PConst a_def_1_bit1))
(define-fun let82!p () (Poly Int) (PConst a_def_2_bit1))
(define-fun let162!p () (Poly Int) (PConst a_def_1_bit2))
(define-fun let71!p () (Poly Int) (PConst a_def_2_bit2))
(define-fun let152!p () (Poly Int) (PConst a_def_1_bit3))
(define-fun let60!p () (Poly Int) (PConst a_def_2_bit3))
(define-fun let142!p () (Poly Int) (PConst a_def_1_bit4))
(define-fun let49!p () (Poly Int) (PConst a_def_2_bit4))
(define-fun let132!p () (Poly Int) (PConst a_def_1_bit5))
(define-fun let38!p () (Poly Int) (PConst a_def_2_bit5))
(define-fun let122!p () (Poly Int) (PConst a_def_1_bit6))
(define-fun let27!p () (Poly Int) (PConst a_def_2_bit6))
(define-fun let112!p () (Poly Int) (PConst a_def_1_bit7))
(define-fun let16!p () (Poly Int) (PConst a_def_2_bit7))
(define-fun let102!p () (Poly Int) (PConst a_def_1_bit8))
(define-fun let5!p () (Poly Int) (PConst a_def_2_bit8))
(define-fun let179!p () (Poly Int) (PConst b_def_1_bit0))
(define-fun let89!p () (Poly Int) (PConst b_def_2_bit0))
(define-fun let169!p () (Poly Int) (PConst b_def_1_bit1))
(define-fun let79!p () (Poly Int) (PConst b_def_2_bit1))
(define-fun let159!p () (Poly Int) (PConst b_def_1_bit2))
(define-fun let68!p () (Poly Int) (PConst b_def_2_bit2))
(define-fun let149!p () (Poly Int) (PConst b_def_1_bit3))
(define-fun let57!p () (Poly Int) (PConst b_def_2_bit3))
(define-fun let139!p () (Poly Int) (PConst b_def_1_bit4))
(define-fun let46!p () (Poly Int) (PConst b_def_2_bit4))
(define-fun let129!p () (Poly Int) (PConst b_def_1_bit5))
(define-fun let35!p () (Poly Int) (PConst b_def_2_bit5))
(define-fun let119!p () (Poly Int) (PConst b_def_1_bit6))
(define-fun let24!p () (Poly Int) (PConst b_def_2_bit6))
(define-fun let109!p () (Poly Int) (PConst b_def_1_bit7))
(define-fun let13!p () (Poly Int) (PConst b_def_2_bit7))
(define-fun let99!p () (Poly Int) (PConst b_def_1_bit8))
(define-fun let2!p () (Poly Int) (PConst b_def_2_bit8))
(define-fun let183!p () (Poly Int) (PNeg let182!p))
(define-fun let1!p () (Poly Int) (PConst 1))
(define-fun let184!p () (Poly Int) (PAdd let183!p let1!p))
(define-fun let180!p () (Poly Int) (PNeg let179!p))
(define-fun let181!p () (Poly Int) (PAdd let180!p let1!p))
(define-fun let185!p () (Poly Int) (PMul let184!p let181!p))
(define-fun let186!p () (Poly Int) (PNeg let185!p))
(define-fun let187!p () (Poly Int) (PAdd let186!p let1!p))
(define-fun let173!p () (Poly Int) (PNeg let172!p))
(define-fun let174!p () (Poly Int) (PAdd let173!p let1!p))
(define-fun let170!p () (Poly Int) (PNeg let169!p))
(define-fun let171!p () (Poly Int) (PAdd let170!p let1!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let171!p))
(define-fun let176!p () (Poly Int) (PNeg let175!p))
(define-fun let177!p () (Poly Int) (PAdd let176!p let1!p))
(define-fun let78!p () (Poly Int) (PConst 2))
(define-fun let178!p () (Poly Int) (PMul let177!p let78!p))
(define-fun let163!p () (Poly Int) (PNeg let162!p))
(define-fun let164!p () (Poly Int) (PAdd let163!p let1!p))
(define-fun let160!p () (Poly Int) (PNeg let159!p))
(define-fun let161!p () (Poly Int) (PAdd let160!p let1!p))
(define-fun let165!p () (Poly Int) (PMul let164!p let161!p))
(define-fun let166!p () (Poly Int) (PNeg let165!p))
(define-fun let167!p () (Poly Int) (PAdd let166!p let1!p))
(define-fun let67!p () (Poly Int) (PConst 4))
(define-fun let168!p () (Poly Int) (PMul let167!p let67!p))
(define-fun let153!p () (Poly Int) (PNeg let152!p))
(define-fun let154!p () (Poly Int) (PAdd let153!p let1!p))
(define-fun let150!p () (Poly Int) (PNeg let149!p))
(define-fun let151!p () (Poly Int) (PAdd let150!p let1!p))
(define-fun let155!p () (Poly Int) (PMul let154!p let151!p))
(define-fun let156!p () (Poly Int) (PNeg let155!p))
(define-fun let157!p () (Poly Int) (PAdd let156!p let1!p))
(define-fun let56!p () (Poly Int) (PConst 8))
(define-fun let158!p () (Poly Int) (PMul let157!p let56!p))
(define-fun let143!p () (Poly Int) (PNeg let142!p))
(define-fun let144!p () (Poly Int) (PAdd let143!p let1!p))
(define-fun let140!p () (Poly Int) (PNeg let139!p))
(define-fun let141!p () (Poly Int) (PAdd let140!p let1!p))
(define-fun let145!p () (Poly Int) (PMul let144!p let141!p))
(define-fun let146!p () (Poly Int) (PNeg let145!p))
(define-fun let147!p () (Poly Int) (PAdd let146!p let1!p))
(define-fun let45!p () (Poly Int) (PConst 16))
(define-fun let148!p () (Poly Int) (PMul let147!p let45!p))
(define-fun let133!p () (Poly Int) (PNeg let132!p))
(define-fun let134!p () (Poly Int) (PAdd let133!p let1!p))
(define-fun let130!p () (Poly Int) (PNeg let129!p))
(define-fun let131!p () (Poly Int) (PAdd let130!p let1!p))
(define-fun let135!p () (Poly Int) (PMul let134!p let131!p))
(define-fun let136!p () (Poly Int) (PNeg let135!p))
(define-fun let137!p () (Poly Int) (PAdd let136!p let1!p))
(define-fun let34!p () (Poly Int) (PConst 32))
(define-fun let138!p () (Poly Int) (PMul let137!p let34!p))
(define-fun let123!p () (Poly Int) (PNeg let122!p))
(define-fun let124!p () (Poly Int) (PAdd let123!p let1!p))
(define-fun let120!p () (Poly Int) (PNeg let119!p))
(define-fun let121!p () (Poly Int) (PAdd let120!p let1!p))
(define-fun let125!p () (Poly Int) (PMul let124!p let121!p))
(define-fun let126!p () (Poly Int) (PNeg let125!p))
(define-fun let127!p () (Poly Int) (PAdd let126!p let1!p))
(define-fun let23!p () (Poly Int) (PConst 64))
(define-fun let128!p () (Poly Int) (PMul let127!p let23!p))
(define-fun let113!p () (Poly Int) (PNeg let112!p))
(define-fun let114!p () (Poly Int) (PAdd let113!p let1!p))
(define-fun let110!p () (Poly Int) (PNeg let109!p))
(define-fun let111!p () (Poly Int) (PAdd let110!p let1!p))
(define-fun let115!p () (Poly Int) (PMul let114!p let111!p))
(define-fun let116!p () (Poly Int) (PNeg let115!p))
(define-fun let117!p () (Poly Int) (PAdd let116!p let1!p))
(define-fun let12!p () (Poly Int) (PConst 128))
(define-fun let118!p () (Poly Int) (PMul let117!p let12!p))
(define-fun let103!p () (Poly Int) (PNeg let102!p))
(define-fun let104!p () (Poly Int) (PAdd let103!p let1!p))
(define-fun let100!p () (Poly Int) (PNeg let99!p))
(define-fun let101!p () (Poly Int) (PAdd let100!p let1!p))
(define-fun let105!p () (Poly Int) (PMul let104!p let101!p))
(define-fun let106!p () (Poly Int) (PNeg let105!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let1!p))
(define-fun let0!p () (Poly Int) (PConst 256))
(define-fun let108!p () (Poly Int) (PMul let107!p let0!p))
(define-fun let188!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let187!p let178!p) let168!p) let158!p) let148!p) let138!p) let128!p) let118!p) let108!p))
(define-fun let93!p () (Poly Int) (PNeg let92!p))
(define-fun let94!p () (Poly Int) (PAdd let93!p let1!p))
(define-fun let90!p () (Poly Int) (PNeg let89!p))
(define-fun let91!p () (Poly Int) (PAdd let90!p let1!p))
(define-fun let95!p () (Poly Int) (PMul let94!p let91!p))
(define-fun let96!p () (Poly Int) (PNeg let95!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let1!p))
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
(define-fun let98!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let97!p let88!p) let77!p) let66!p) let55!p) let44!p) let33!p) let22!p) let11!p))
; native part
(assert (>= b_def_2_bit8 0)) ; native 0
(assert (< b_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= a_def_2_bit8 0)) ; native 2
(assert (< a_def_2_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= b_def_2_bit7 0)) ; native 4
(assert (< b_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= a_def_2_bit7 0)) ; native 6
(assert (< a_def_2_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= b_def_2_bit6 0)) ; native 8
(assert (< b_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= a_def_2_bit6 0)) ; native 10
(assert (< a_def_2_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= b_def_2_bit5 0)) ; native 12
(assert (< b_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= a_def_2_bit5 0)) ; native 14
(assert (< a_def_2_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= b_def_2_bit4 0)) ; native 16
(assert (< b_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= a_def_2_bit4 0)) ; native 18
(assert (< a_def_2_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= b_def_2_bit3 0)) ; native 20
(assert (< b_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= a_def_2_bit3 0)) ; native 22
(assert (< a_def_2_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= b_def_2_bit2 0)) ; native 24
(assert (< b_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= a_def_2_bit2 0)) ; native 26
(assert (< a_def_2_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= b_def_2_bit1 0)) ; native 28
(assert (< b_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= a_def_2_bit1 0)) ; native 30
(assert (< a_def_2_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= b_def_2_bit0 0)) ; native 32
(assert (< b_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= a_def_2_bit0 0)) ; native 34
(assert (< a_def_2_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= b_def_1_bit8 0)) ; native 36
(assert (< b_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= a_def_1_bit8 0)) ; native 38
(assert (< a_def_1_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= b_def_1_bit7 0)) ; native 40
(assert (< b_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= a_def_1_bit7 0)) ; native 42
(assert (< a_def_1_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= b_def_1_bit6 0)) ; native 44
(assert (< b_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= a_def_1_bit6 0)) ; native 46
(assert (< a_def_1_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= b_def_1_bit5 0)) ; native 48
(assert (< b_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= a_def_1_bit5 0)) ; native 50
(assert (< a_def_1_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= b_def_1_bit4 0)) ; native 52
(assert (< b_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= a_def_1_bit4 0)) ; native 54
(assert (< a_def_1_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= b_def_1_bit3 0)) ; native 56
(assert (< b_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= a_def_1_bit3 0)) ; native 58
(assert (< a_def_1_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= b_def_1_bit2 0)) ; native 60
(assert (< b_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= a_def_1_bit2 0)) ; native 62
(assert (< a_def_1_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= b_def_1_bit1 0)) ; native 64
(assert (< b_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= a_def_1_bit1 0)) ; native 66
(assert (< a_def_1_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= b_def_1_bit0 0)) ; native 68
(assert (< b_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= a_def_1_bit0 0)) ; native 70
(assert (< a_def_1_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert let208) ; native 72
(assert let207) ; native 73
(assert let206) ; native 74
(assert let205) ; native 75
(assert let204) ; native 76
(assert let203) ; native 77
(assert let202) ; native 78
(assert let201) ; native 79
(assert let200) ; native 80
(assert let198) ; native 81
(assert let197) ; native 82
(assert let196) ; native 83
(assert let195) ; native 84
(assert let194) ; native 85
(assert let193) ; native 86
(assert let192) ; native 87
(assert let191) ; native 88
(assert let190) ; native 89
(assert (not let189)) ; native 90
; algebraic part
(assert (eqmodP1 let182!p let92!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let172!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let162!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
(assert (eqmodP1 let152!p let60!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 75
(assert (eqmodP1 let142!p let49!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 76
(assert (eqmodP1 let132!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 77
(assert (eqmodP1 let122!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 78
(assert (eqmodP1 let112!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 79
(assert (eqmodP1 let102!p let5!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 80
(assert (eqmodP1 let179!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 81
(assert (eqmodP1 let169!p let79!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 82
(assert (eqmodP1 let159!p let68!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 83
(assert (eqmodP1 let149!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 84
(assert (eqmodP1 let139!p let46!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 85
(assert (eqmodP1 let129!p let35!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 86
(assert (eqmodP1 let119!p let24!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 87
(assert (eqmodP1 let109!p let13!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 88
(assert (eqmodP1 let99!p let2!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 89
(assert (not (eqmodP1 let188!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513)))) ; poly 90
(check-sat)
(exit)
