; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-last-08v-016t-ff-zokref-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 52/52/52/52 disj 0/0/0/0 neg 1/0/1/0 other 90/0/90/0; selectors 8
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
(declare-fun a () Bool)
(declare-fun f () Bool)
(declare-fun e () Bool)
(declare-fun d () Bool)
(declare-fun g () Bool)
(declare-fun c () Bool)
(declare-fun b () Bool)
(declare-fun h () Bool)
(declare-fun out () Int)
(declare-fun _55 () Int)
(declare-fun _27 () Int)
(declare-fun _54 () Int)
(declare-fun _20 () Int)
(declare-fun _53 () Int)
(declare-fun _7 () Int)
(declare-fun _52 () Int)
(declare-fun _33 () Int)
(declare-fun _32 () Int)
(declare-fun _51 () Int)
(declare-fun _15 () Int)
(declare-fun _50 () Int)
(declare-fun _45 () Int)
(declare-fun _49 () Int)
(declare-fun _48 () Int)
(declare-fun _1 () Int)
(declare-fun _47 () Int)
(declare-fun _46 () Int)
(declare-fun _36 () Int)
(declare-fun _4 () Int)
(declare-fun _0 () Int)
(declare-fun _8 () Int)
(declare-fun _44 () Int)
(declare-fun _41 () Int)
(declare-fun _40 () Int)
(declare-fun _43 () Int)
(declare-fun _3 () Int)
(declare-fun _6 () Int)
(declare-fun _35 () Int)
(declare-fun _10 () Int)
(declare-fun _16 () Int)
(declare-fun _26 () Int)
(declare-fun _25 () Int)
(declare-fun _24 () Int)
(declare-fun _23 () Int)
(declare-fun _21 () Int)
(declare-fun _22 () Int)
(declare-fun _19 () Int)
(declare-fun _18 () Int)
(declare-fun _5 () Int)
(declare-fun _14 () Int)
(declare-fun _13 () Int)
(declare-fun _12 () Int)
(declare-fun _2 () Int)
(declare-fun sel_1 () Int)
(declare-fun sel_2 () Int)
(declare-fun sel_3 () Int)
(declare-fun sel_4 () Int)
(declare-fun sel_5 () Int)
(declare-fun sel_6 () Int)
(declare-fun sel_7 () Int)
(declare-fun sel_8 () Int)
(define-fun let0 () Bool a)
(define-fun let1 () Bool f)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Bool e)
(define-fun let4 () Bool d)
(define-fun let5 () Bool (= let4 let3))
(define-fun let6 () Bool g)
(define-fun let7 () Bool c)
(define-fun let8 () Bool b)
(define-fun let9 () Bool (and let8 let7 let3 let6 let5))
(define-fun let10 () Bool (= let9 let0))
(define-fun let11 () Bool (or let4 let10 let1 let2))
(define-fun let12 () Bool (and let8 let2))
(define-fun let13 () Bool (or let10 let9 let12 let12 let5 let11 let11))
(define-fun let14 () Bool h)
(define-fun let15 () Bool (not let14))
(define-fun let16 () Bool (ite let14 let10 let5))
(define-fun let17 () Bool (or let6 let15 let15))
(define-fun let18 () Bool (ite let6 let14 let17))
(define-fun let19 () Bool (and let13 let4 let18 let2))
(define-fun let20 () Bool (=> let3 let0))
(define-fun let21 () Bool (or let17 let20))
(define-fun let22 () Bool (and let21 let8 let19 let19 let9 let16 let15 let11 let13))
(define-fun let23 () Int out)
(define-fun let24 () Int 1)
(define-fun let25 () Bool (= (mod (- let24 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Bool (= let25 let22))
(define-fun let27 () Int 0)
(define-fun let28 () Bool (= (mod (- let27 let23) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let29 () Bool (or let25 let28))
(define-fun let30 () Bool (and let29 let26))
(define-fun let31 () Int _55)
(define-fun let32 () Int _27)
(define-fun let33 () Int _54)
(define-fun let34 () Int (* let33 let32))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int _20)
(define-fun let37 () Int _53)
(define-fun let38 () Int (* let37 let36))
(define-fun let39 () Bool (= (mod (- let38 let33) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let40 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let41 () Int _7)
(define-fun let42 () Int (* let41 let40))
(define-fun let43 () Int (+ let42 let24))
(define-fun let44 () Int _52)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let37) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int _33)
(define-fun let48 () Int _32)
(define-fun let49 () Int (+ let48 let47))
(define-fun let50 () Int _51)
(define-fun let51 () Int (* let50 let49))
(define-fun let52 () Bool (= (mod (- let51 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int _15)
(define-fun let54 () Int _50)
(define-fun let55 () Int (* let54 let53))
(define-fun let56 () Bool (= (mod (- let55 let50) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let57 () Int _45)
(define-fun let58 () Int _49)
(define-fun let59 () Int (* let58 let57))
(define-fun let60 () Bool (= (mod (- let59 let54) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let61 () Int _48)
(define-fun let62 () Int (* let61 let57))
(define-fun let63 () Bool (= (mod (- let62 let58) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let64 () Int _1)
(define-fun let65 () Int _47)
(define-fun let66 () Int (* let65 let64))
(define-fun let67 () Bool (= (mod (- let66 let61) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let68 () Int (* let65 let40))
(define-fun let69 () Int _46)
(define-fun let70 () Int _36)
(define-fun let71 () Int (+ let70 let69 let68))
(define-fun let72 () Int (* let70 let69))
(define-fun let73 () Bool (= (mod (- let72 let71) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let74 () Int (* let69 let40))
(define-fun let75 () Int _4)
(define-fun let76 () Int (* let75 let40))
(define-fun let77 () Int _0)
(define-fun let78 () Int (+ let77 let76 let74 let24))
(define-fun let79 () Int (+ let76 let24))
(define-fun let80 () Int (* let79 let77))
(define-fun let81 () Bool (= (mod (- let80 let78) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let82 () Int _8)
(define-fun let83 () Int (* let82 let40))
(define-fun let84 () Int (+ let83 let24))
(define-fun let85 () Int _44)
(define-fun let86 () Int (* let85 let84))
(define-fun let87 () Bool (= (mod (- let86 let57) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int _41)
(define-fun let89 () Int _40)
(define-fun let90 () Int (+ let89 let88))
(define-fun let91 () Int _43)
(define-fun let92 () Int (* let91 let90))
(define-fun let93 () Bool (= (mod (- let92 let85) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let94 () Int _3)
(define-fun let95 () Int (* let32 let94))
(define-fun let96 () Bool (= (mod (- let95 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let97 () Int _6)
(define-fun let98 () Int (* let97 let40))
(define-fun let99 () Int (+ let98 let24))
(define-fun let100 () Int (* let99 let70))
(define-fun let101 () Bool (= (mod (- let100 let88) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let102 () Int (* let97 let41))
(define-fun let103 () Bool (= (mod (- let102 let89) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let70 let40))
(define-fun let105 () Int _35)
(define-fun let106 () Int (+ let42 let105 let104 let24))
(define-fun let107 () Int (* let105 let43))
(define-fun let108 () Bool (= (mod (- let107 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let109 () Int (* let105 let40))
(define-fun let110 () Int (+ let97 let42 let109 let24))
(define-fun let111 () Int (* let97 let43))
(define-fun let112 () Bool (= (mod (- let111 let110) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int _10)
(define-fun let114 () Int (* let113 let40))
(define-fun let115 () Int (+ let114 let24))
(define-fun let116 () Int (* let43 let115))
(define-fun let117 () Bool (= (mod (- let116 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let118 () Int _16)
(define-fun let119 () Int (* let118 let40))
(define-fun let120 () Int (+ let119 let24))
(define-fun let121 () Int (* let41 let120))
(define-fun let122 () Bool (= (mod (- let121 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (* let32 let40))
(define-fun let124 () Int _26)
(define-fun let125 () Int (+ let36 let124 let123))
(define-fun let126 () Int (* let124 let36))
(define-fun let127 () Bool (= (mod (- let126 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let128 () Int (* let124 let40))
(define-fun let129 () Int _25)
(define-fun let130 () Int (+ let36 let129 let128))
(define-fun let131 () Int (* let129 let36))
(define-fun let132 () Bool (= (mod (- let131 let130) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let133 () Int (* let129 let40))
(define-fun let134 () Int _24)
(define-fun let135 () Int (+ let114 let134 let133 let24))
(define-fun let136 () Int (* let134 let115))
(define-fun let137 () Bool (= (mod (- let136 let135) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let134 let40))
(define-fun let139 () Int _23)
(define-fun let140 () Int _21)
(define-fun let141 () Int (+ let140 let139 let138))
(define-fun let142 () Int (* let139 let140))
(define-fun let143 () Bool (= (mod (- let142 let141) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let139 let40))
(define-fun let145 () Int _22)
(define-fun let146 () Int (+ let140 let145 let144))
(define-fun let147 () Int (* let145 let140))
(define-fun let148 () Bool (= (mod (- let147 let146) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let149 () Int (* let145 let40))
(define-fun let150 () Int (+ let53 let119 let149 let24))
(define-fun let151 () Int (* let120 let53))
(define-fun let152 () Bool (= (mod (- let151 let150) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let153 () Int (* let64 let84))
(define-fun let154 () Bool (= (mod (- let153 let140) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let155 () Int (* let36 let40))
(define-fun let156 () Int _19)
(define-fun let157 () Int (+ let83 let156 let155 let24))
(define-fun let158 () Int (* let156 let84))
(define-fun let159 () Bool (= (mod (- let158 let157) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let156 let40))
(define-fun let161 () Int _18)
(define-fun let162 () Int _5)
(define-fun let163 () Int (+ let162 let161 let160))
(define-fun let164 () Int (* let161 let162))
(define-fun let165 () Bool (= (mod (- let164 let163) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let161 let40))
(define-fun let167 () Int (+ let94 let119 let166 let24))
(define-fun let168 () Int (* let94 let120))
(define-fun let169 () Bool (= (mod (- let168 let167) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Int (* let77 let40))
(define-fun let171 () Int (+ let170 let53))
(define-fun let172 () Int (* let171 let171))
(define-fun let173 () Bool (= (mod (- let172 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let174 () Int _14)
(define-fun let175 () Int (* let174 let115))
(define-fun let176 () Bool (= (mod (- let175 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let177 () Int _13)
(define-fun let178 () Int (* let177 let97))
(define-fun let179 () Bool (= (mod (- let178 let174) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let180 () Int _12)
(define-fun let181 () Int (* let180 let75))
(define-fun let182 () Bool (= (mod (- let181 let177) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Int _2)
(define-fun let184 () Int (* let64 let183))
(define-fun let185 () Bool (= (mod (- let184 let180) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let186 () Int (+ let94 let76))
(define-fun let187 () Int (* let186 let186))
(define-fun let188 () Bool (= (mod (- let187 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let189 () Int (+ let170 let162))
(define-fun let190 () Int (* let189 let189))
(define-fun let191 () Bool (= (mod (- let190 let82) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let192 () Int (* let41 let41))
(define-fun let193 () Bool (= (mod (- let192 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let194 () Int (* let97 let97))
(define-fun let195 () Bool (= (mod (- let194 let97) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let196 () Int (* let162 let162))
(define-fun let197 () Bool (= (mod (- let196 let162) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let198 () Int (* let75 let75))
(define-fun let199 () Bool (= (mod (- let198 let75) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let200 () Int (* let94 let94))
(define-fun let201 () Bool (= (mod (- let200 let94) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let202 () Int (* let183 let183))
(define-fun let203 () Bool (= (mod (- let202 let183) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let204 () Int (* let64 let64))
(define-fun let205 () Bool (= (mod (- let204 let64) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let206 () Int (* let77 let77))
(define-fun let207 () Bool (= (mod (- let206 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let208 () Bool (and let207 let205 let203 let201 let199 let197 let195 let193 let191 let188 let185 let182 let179 let176 let173 let169 let165 let159 let154 let152 let148 let143 let137 let132 let127 let122 let117 let112 let108 let103 let101 let96 let93 let87 let81 let73 let67 let63 let60 let56 let52 let46 let39 let35))
(define-fun let209 () Int (ite let6 let24 let27))
(define-fun let210 () Bool (= (mod (- let97 let209) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let211 () Int (ite let0 let24 let27))
(define-fun let212 () Bool (= (mod (- let77 let211) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let213 () Int (ite let14 let24 let27))
(define-fun let214 () Bool (= (mod (- let41 let213) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let215 () Int (ite let8 let24 let27))
(define-fun let216 () Bool (= (mod (- let64 let215) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let217 () Int (ite let4 let24 let27))
(define-fun let218 () Bool (= (mod (- let94 let217) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let219 () Int (ite let1 let24 let27))
(define-fun let220 () Bool (= (mod (- let162 let219) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let221 () Int (ite let3 let24 let27))
(define-fun let222 () Bool (= (mod (- let75 let221) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let223 () Int (ite let7 let24 let27))
(define-fun let224 () Bool (= (mod (- let183 let223) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let225 () Bool (and let224 let222 let220 let218 let216 let214 let212 let210))
(define-fun let226 () Bool (and let225 let208))
(define-fun let227 () Bool (=> let226 let30))
(define-fun let228 () Bool (not let227))
(define-fun let183!p () (Poly Int) (PConst _2))
(define-fun let24!p () (Poly Int) (PConst 1))
(define-fun let27!p () (Poly Int) (PConst 0))
(define-fun let223!p () (Poly Int) (PAdd (PMul (PConst sel_1) let24!p) (PMul (PSub (PConst 1) (PConst sel_1)) let27!p)))
(define-fun let75!p () (Poly Int) (PConst _4))
(define-fun let221!p () (Poly Int) (PAdd (PMul (PConst sel_2) let24!p) (PMul (PSub (PConst 1) (PConst sel_2)) let27!p)))
(define-fun let162!p () (Poly Int) (PConst _5))
(define-fun let219!p () (Poly Int) (PAdd (PMul (PConst sel_3) let24!p) (PMul (PSub (PConst 1) (PConst sel_3)) let27!p)))
(define-fun let94!p () (Poly Int) (PConst _3))
(define-fun let217!p () (Poly Int) (PAdd (PMul (PConst sel_4) let24!p) (PMul (PSub (PConst 1) (PConst sel_4)) let27!p)))
(define-fun let64!p () (Poly Int) (PConst _1))
(define-fun let215!p () (Poly Int) (PAdd (PMul (PConst sel_5) let24!p) (PMul (PSub (PConst 1) (PConst sel_5)) let27!p)))
(define-fun let41!p () (Poly Int) (PConst _7))
(define-fun let213!p () (Poly Int) (PAdd (PMul (PConst sel_6) let24!p) (PMul (PSub (PConst 1) (PConst sel_6)) let27!p)))
(define-fun let77!p () (Poly Int) (PConst _0))
(define-fun let211!p () (Poly Int) (PAdd (PMul (PConst sel_7) let24!p) (PMul (PSub (PConst 1) (PConst sel_7)) let27!p)))
(define-fun let97!p () (Poly Int) (PConst _6))
(define-fun let209!p () (Poly Int) (PAdd (PMul (PConst sel_8) let24!p) (PMul (PSub (PConst 1) (PConst sel_8)) let27!p)))
(define-fun let206!p () (Poly Int) (PMul let77!p let77!p))
(define-fun let204!p () (Poly Int) (PMul let64!p let64!p))
(define-fun let202!p () (Poly Int) (PMul let183!p let183!p))
(define-fun let200!p () (Poly Int) (PMul let94!p let94!p))
(define-fun let198!p () (Poly Int) (PMul let75!p let75!p))
(define-fun let196!p () (Poly Int) (PMul let162!p let162!p))
(define-fun let194!p () (Poly Int) (PMul let97!p let97!p))
(define-fun let192!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let40!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let170!p () (Poly Int) (PMul let77!p let40!p))
(define-fun let189!p () (Poly Int) (PAdd let170!p let162!p))
(define-fun let190!p () (Poly Int) (PMul let189!p let189!p))
(define-fun let82!p () (Poly Int) (PConst _8))
(define-fun let76!p () (Poly Int) (PMul let75!p let40!p))
(define-fun let186!p () (Poly Int) (PAdd let94!p let76!p))
(define-fun let187!p () (Poly Int) (PMul let186!p let186!p))
(define-fun let113!p () (Poly Int) (PConst _10))
(define-fun let184!p () (Poly Int) (PMul let64!p let183!p))
(define-fun let180!p () (Poly Int) (PConst _12))
(define-fun let181!p () (Poly Int) (PMul let180!p let75!p))
(define-fun let177!p () (Poly Int) (PConst _13))
(define-fun let178!p () (Poly Int) (PMul let177!p let97!p))
(define-fun let174!p () (Poly Int) (PConst _14))
(define-fun let114!p () (Poly Int) (PMul let113!p let40!p))
(define-fun let115!p () (Poly Int) (PAdd let114!p let24!p))
(define-fun let175!p () (Poly Int) (PMul let174!p let115!p))
(define-fun let53!p () (Poly Int) (PConst _15))
(define-fun let171!p () (Poly Int) (PAdd let170!p let53!p))
(define-fun let172!p () (Poly Int) (PMul let171!p let171!p))
(define-fun let118!p () (Poly Int) (PConst _16))
(define-fun let119!p () (Poly Int) (PMul let118!p let40!p))
(define-fun let120!p () (Poly Int) (PAdd let119!p let24!p))
(define-fun let168!p () (Poly Int) (PMul let94!p let120!p))
(define-fun let161!p () (Poly Int) (PConst _18))
(define-fun let166!p () (Poly Int) (PMul let161!p let40!p))
(define-fun let167!p () (Poly Int) (PAdd (PAdd (PAdd let94!p let119!p) let166!p) let24!p))
(define-fun let164!p () (Poly Int) (PMul let161!p let162!p))
(define-fun let156!p () (Poly Int) (PConst _19))
(define-fun let160!p () (Poly Int) (PMul let156!p let40!p))
(define-fun let163!p () (Poly Int) (PAdd (PAdd let162!p let161!p) let160!p))
(define-fun let83!p () (Poly Int) (PMul let82!p let40!p))
(define-fun let84!p () (Poly Int) (PAdd let83!p let24!p))
(define-fun let158!p () (Poly Int) (PMul let156!p let84!p))
(define-fun let36!p () (Poly Int) (PConst _20))
(define-fun let155!p () (Poly Int) (PMul let36!p let40!p))
(define-fun let157!p () (Poly Int) (PAdd (PAdd (PAdd let83!p let156!p) let155!p) let24!p))
(define-fun let153!p () (Poly Int) (PMul let64!p let84!p))
(define-fun let140!p () (Poly Int) (PConst _21))
(define-fun let151!p () (Poly Int) (PMul let120!p let53!p))
(define-fun let145!p () (Poly Int) (PConst _22))
(define-fun let149!p () (Poly Int) (PMul let145!p let40!p))
(define-fun let150!p () (Poly Int) (PAdd (PAdd (PAdd let53!p let119!p) let149!p) let24!p))
(define-fun let147!p () (Poly Int) (PMul let145!p let140!p))
(define-fun let139!p () (Poly Int) (PConst _23))
(define-fun let144!p () (Poly Int) (PMul let139!p let40!p))
(define-fun let146!p () (Poly Int) (PAdd (PAdd let140!p let145!p) let144!p))
(define-fun let142!p () (Poly Int) (PMul let139!p let140!p))
(define-fun let134!p () (Poly Int) (PConst _24))
(define-fun let138!p () (Poly Int) (PMul let134!p let40!p))
(define-fun let141!p () (Poly Int) (PAdd (PAdd let140!p let139!p) let138!p))
(define-fun let136!p () (Poly Int) (PMul let134!p let115!p))
(define-fun let129!p () (Poly Int) (PConst _25))
(define-fun let133!p () (Poly Int) (PMul let129!p let40!p))
(define-fun let135!p () (Poly Int) (PAdd (PAdd (PAdd let114!p let134!p) let133!p) let24!p))
(define-fun let131!p () (Poly Int) (PMul let129!p let36!p))
(define-fun let124!p () (Poly Int) (PConst _26))
(define-fun let128!p () (Poly Int) (PMul let124!p let40!p))
(define-fun let130!p () (Poly Int) (PAdd (PAdd let36!p let129!p) let128!p))
(define-fun let126!p () (Poly Int) (PMul let124!p let36!p))
(define-fun let32!p () (Poly Int) (PConst _27))
(define-fun let123!p () (Poly Int) (PMul let32!p let40!p))
(define-fun let125!p () (Poly Int) (PAdd (PAdd let36!p let124!p) let123!p))
(define-fun let121!p () (Poly Int) (PMul let41!p let120!p))
(define-fun let48!p () (Poly Int) (PConst _32))
(define-fun let42!p () (Poly Int) (PMul let41!p let40!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let24!p))
(define-fun let116!p () (Poly Int) (PMul let43!p let115!p))
(define-fun let47!p () (Poly Int) (PConst _33))
(define-fun let111!p () (Poly Int) (PMul let97!p let43!p))
(define-fun let105!p () (Poly Int) (PConst _35))
(define-fun let109!p () (Poly Int) (PMul let105!p let40!p))
(define-fun let110!p () (Poly Int) (PAdd (PAdd (PAdd let97!p let42!p) let109!p) let24!p))
(define-fun let107!p () (Poly Int) (PMul let105!p let43!p))
(define-fun let70!p () (Poly Int) (PConst _36))
(define-fun let104!p () (Poly Int) (PMul let70!p let40!p))
(define-fun let106!p () (Poly Int) (PAdd (PAdd (PAdd let42!p let105!p) let104!p) let24!p))
(define-fun let102!p () (Poly Int) (PMul let97!p let41!p))
(define-fun let89!p () (Poly Int) (PConst _40))
(define-fun let98!p () (Poly Int) (PMul let97!p let40!p))
(define-fun let99!p () (Poly Int) (PAdd let98!p let24!p))
(define-fun let100!p () (Poly Int) (PMul let99!p let70!p))
(define-fun let88!p () (Poly Int) (PConst _41))
(define-fun let95!p () (Poly Int) (PMul let32!p let94!p))
(define-fun let91!p () (Poly Int) (PConst _43))
(define-fun let90!p () (Poly Int) (PAdd let89!p let88!p))
(define-fun let92!p () (Poly Int) (PMul let91!p let90!p))
(define-fun let85!p () (Poly Int) (PConst _44))
(define-fun let86!p () (Poly Int) (PMul let85!p let84!p))
(define-fun let57!p () (Poly Int) (PConst _45))
(define-fun let79!p () (Poly Int) (PAdd let76!p let24!p))
(define-fun let80!p () (Poly Int) (PMul let79!p let77!p))
(define-fun let69!p () (Poly Int) (PConst _46))
(define-fun let74!p () (Poly Int) (PMul let69!p let40!p))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd let77!p let76!p) let74!p) let24!p))
(define-fun let72!p () (Poly Int) (PMul let70!p let69!p))
(define-fun let65!p () (Poly Int) (PConst _47))
(define-fun let68!p () (Poly Int) (PMul let65!p let40!p))
(define-fun let71!p () (Poly Int) (PAdd (PAdd let70!p let69!p) let68!p))
(define-fun let66!p () (Poly Int) (PMul let65!p let64!p))
(define-fun let61!p () (Poly Int) (PConst _48))
(define-fun let62!p () (Poly Int) (PMul let61!p let57!p))
(define-fun let58!p () (Poly Int) (PConst _49))
(define-fun let59!p () (Poly Int) (PMul let58!p let57!p))
(define-fun let54!p () (Poly Int) (PConst _50))
(define-fun let55!p () (Poly Int) (PMul let54!p let53!p))
(define-fun let50!p () (Poly Int) (PConst _51))
(define-fun let49!p () (Poly Int) (PAdd let48!p let47!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let49!p))
(define-fun let44!p () (Poly Int) (PConst _52))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let37!p () (Poly Int) (PConst _53))
(define-fun let38!p () (Poly Int) (PMul let37!p let36!p))
(define-fun let33!p () (Poly Int) (PConst _54))
(define-fun let34!p () (Poly Int) (PMul let33!p let32!p))
(define-fun let31!p () (Poly Int) (PConst _55))
; native part
(assert (>= out 0)) ; native 0
(assert (< out 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= _55 0)) ; native 2
(assert (< _55 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= _27 0)) ; native 4
(assert (< _27 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= _54 0)) ; native 6
(assert (< _54 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= _20 0)) ; native 8
(assert (< _20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= _53 0)) ; native 10
(assert (< _53 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= _7 0)) ; native 12
(assert (< _7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= _52 0)) ; native 14
(assert (< _52 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= _33 0)) ; native 16
(assert (< _33 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= _32 0)) ; native 18
(assert (< _32 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= _51 0)) ; native 20
(assert (< _51 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= _15 0)) ; native 22
(assert (< _15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= _50 0)) ; native 24
(assert (< _50 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= _45 0)) ; native 26
(assert (< _45 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= _49 0)) ; native 28
(assert (< _49 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= _48 0)) ; native 30
(assert (< _48 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= _1 0)) ; native 32
(assert (< _1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= _47 0)) ; native 34
(assert (< _47 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= _46 0)) ; native 36
(assert (< _46 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= _36 0)) ; native 38
(assert (< _36 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= _4 0)) ; native 40
(assert (< _4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= _0 0)) ; native 42
(assert (< _0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= _8 0)) ; native 44
(assert (< _8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= _44 0)) ; native 46
(assert (< _44 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= _41 0)) ; native 48
(assert (< _41 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert (>= _40 0)) ; native 50
(assert (< _40 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 51
(assert (>= _43 0)) ; native 52
(assert (< _43 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 53
(assert (>= _3 0)) ; native 54
(assert (< _3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 55
(assert (>= _6 0)) ; native 56
(assert (< _6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 57
(assert (>= _35 0)) ; native 58
(assert (< _35 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 59
(assert (>= _10 0)) ; native 60
(assert (< _10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 61
(assert (>= _16 0)) ; native 62
(assert (< _16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 63
(assert (>= _26 0)) ; native 64
(assert (< _26 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 65
(assert (>= _25 0)) ; native 66
(assert (< _25 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 67
(assert (>= _24 0)) ; native 68
(assert (< _24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 69
(assert (>= _23 0)) ; native 70
(assert (< _23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 71
(assert (>= _21 0)) ; native 72
(assert (< _21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 73
(assert (>= _22 0)) ; native 74
(assert (< _22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 75
(assert (>= _19 0)) ; native 76
(assert (< _19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 77
(assert (>= _18 0)) ; native 78
(assert (< _18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 79
(assert (>= _5 0)) ; native 80
(assert (< _5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 81
(assert (>= _14 0)) ; native 82
(assert (< _14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 83
(assert (>= _13 0)) ; native 84
(assert (< _13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 85
(assert (>= _12 0)) ; native 86
(assert (< _12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 87
(assert (>= _2 0)) ; native 88
(assert (< _2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 89
(assert let224) ; native 90
(assert let222) ; native 91
(assert let220) ; native 92
(assert let218) ; native 93
(assert let216) ; native 94
(assert let214) ; native 95
(assert let212) ; native 96
(assert let210) ; native 97
(assert let207) ; native 98
(assert let205) ; native 99
(assert let203) ; native 100
(assert let201) ; native 101
(assert let199) ; native 102
(assert let197) ; native 103
(assert let195) ; native 104
(assert let193) ; native 105
(assert let191) ; native 106
(assert let188) ; native 107
(assert let185) ; native 108
(assert let182) ; native 109
(assert let179) ; native 110
(assert let176) ; native 111
(assert let173) ; native 112
(assert let169) ; native 113
(assert let165) ; native 114
(assert let159) ; native 115
(assert let154) ; native 116
(assert let152) ; native 117
(assert let148) ; native 118
(assert let143) ; native 119
(assert let137) ; native 120
(assert let132) ; native 121
(assert let127) ; native 122
(assert let122) ; native 123
(assert let117) ; native 124
(assert let112) ; native 125
(assert let108) ; native 126
(assert let103) ; native 127
(assert let101) ; native 128
(assert let96) ; native 129
(assert let93) ; native 130
(assert let87) ; native 131
(assert let81) ; native 132
(assert let73) ; native 133
(assert let67) ; native 134
(assert let63) ; native 135
(assert let60) ; native 136
(assert let56) ; native 137
(assert let52) ; native 138
(assert let46) ; native 139
(assert let39) ; native 140
(assert let35) ; native 141
(assert (not let30)) ; native 142
; selector definitions
(assert (= sel_1 (ite let7 1 0))) ; def sel_1
(assert (= sel_2 (ite let3 1 0))) ; def sel_2
(assert (= sel_3 (ite let1 1 0))) ; def sel_3
(assert (= sel_4 (ite let4 1 0))) ; def sel_4
(assert (= sel_5 (ite let8 1 0))) ; def sel_5
(assert (= sel_6 (ite let14 1 0))) ; def sel_6
(assert (= sel_7 (ite let0 1 0))) ; def sel_7
(assert (= sel_8 (ite let6 1 0))) ; def sel_8
; algebraic part
(assert (eqmodP1 let183!p let223!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 90
(assert (eqmodP1 let75!p let221!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 91
(assert (eqmodP1 let162!p let219!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 92
(assert (eqmodP1 let94!p let217!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 93
(assert (eqmodP1 let64!p let215!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 94
(assert (eqmodP1 let41!p let213!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 95
(assert (eqmodP1 let77!p let211!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 96
(assert (eqmodP1 let97!p let209!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 97
(assert (eqmodP1 let206!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 98
(assert (eqmodP1 let204!p let64!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 99
(assert (eqmodP1 let202!p let183!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 100
(assert (eqmodP1 let200!p let94!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 101
(assert (eqmodP1 let198!p let75!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 102
(assert (eqmodP1 let196!p let162!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 103
(assert (eqmodP1 let194!p let97!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 104
(assert (eqmodP1 let192!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 105
(assert (eqmodP1 let190!p let82!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 106
(assert (eqmodP1 let187!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 107
(assert (eqmodP1 let184!p let180!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 108
(assert (eqmodP1 let181!p let177!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 109
(assert (eqmodP1 let178!p let174!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 110
(assert (eqmodP1 let175!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 111
(assert (eqmodP1 let172!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 112
(assert (eqmodP1 let168!p let167!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 113
(assert (eqmodP1 let164!p let163!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 114
(assert (eqmodP1 let158!p let157!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 115
(assert (eqmodP1 let153!p let140!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 116
(assert (eqmodP1 let151!p let150!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 117
(assert (eqmodP1 let147!p let146!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 118
(assert (eqmodP1 let142!p let141!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 119
(assert (eqmodP1 let136!p let135!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 120
(assert (eqmodP1 let131!p let130!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 121
(assert (eqmodP1 let126!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 122
(assert (eqmodP1 let121!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 123
(assert (eqmodP1 let116!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 124
(assert (eqmodP1 let111!p let110!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 125
(assert (eqmodP1 let107!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 126
(assert (eqmodP1 let102!p let89!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 127
(assert (eqmodP1 let100!p let88!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 128
(assert (eqmodP1 let95!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 129
(assert (eqmodP1 let92!p let85!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 130
(assert (eqmodP1 let86!p let57!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 131
(assert (eqmodP1 let80!p let78!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 132
(assert (eqmodP1 let72!p let71!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 133
(assert (eqmodP1 let66!p let61!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 134
(assert (eqmodP1 let62!p let58!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 135
(assert (eqmodP1 let59!p let54!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 136
(assert (eqmodP1 let55!p let50!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 137
(assert (eqmodP1 let51!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 138
(assert (eqmodP1 let45!p let37!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 139
(assert (eqmodP1 let38!p let33!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 140
(assert (eqmodP1 let34!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 141
; selector facts
(assert (eqP (PMul (PConst sel_1) (PSub (PConst sel_1) (PConst 1))) (PConst 0))) ; selfact sel_1
(assert (eqP (PMul (PConst sel_2) (PSub (PConst sel_2) (PConst 1))) (PConst 0))) ; selfact sel_2
(assert (eqP (PMul (PConst sel_3) (PSub (PConst sel_3) (PConst 1))) (PConst 0))) ; selfact sel_3
(assert (eqP (PMul (PConst sel_4) (PSub (PConst sel_4) (PConst 1))) (PConst 0))) ; selfact sel_4
(assert (eqP (PMul (PConst sel_5) (PSub (PConst sel_5) (PConst 1))) (PConst 0))) ; selfact sel_5
(assert (eqP (PMul (PConst sel_6) (PSub (PConst sel_6) (PConst 1))) (PConst 0))) ; selfact sel_6
(assert (eqP (PMul (PConst sel_7) (PSub (PConst sel_7) (PConst 1))) (PConst 0))) ; selfact sel_7
(assert (eqP (PMul (PConst sel_8) (PSub (PConst sel_8) (PConst 1))) (PConst 0))) ; selfact sel_8
(check-sat)
(exit)
