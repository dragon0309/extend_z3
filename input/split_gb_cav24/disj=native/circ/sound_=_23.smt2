; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_=_23.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 2/2/2/2 disj 0/0/0/0 neg 1/0/1/0 other 4/0/4/0; selectors 46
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
(declare-fun b () (_ BitVec 23))
(declare-fun a () (_ BitVec 23))
(declare-fun fresh_pf1_is_zero () Int)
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
(declare-fun sel_27 () Int)
(declare-fun sel_28 () Int)
(declare-fun sel_29 () Int)
(declare-fun sel_30 () Int)
(declare-fun sel_31 () Int)
(declare-fun sel_32 () Int)
(declare-fun sel_33 () Int)
(declare-fun sel_34 () Int)
(declare-fun sel_35 () Int)
(declare-fun sel_36 () Int)
(declare-fun sel_37 () Int)
(declare-fun sel_38 () Int)
(declare-fun sel_39 () Int)
(declare-fun sel_40 () Int)
(declare-fun sel_41 () Int)
(declare-fun sel_42 () Int)
(declare-fun sel_43 () Int)
(declare-fun sel_44 () Int)
(declare-fun sel_45 () Int)
(declare-fun sel_46 () Int)
(define-fun let0 () (_ BitVec 23) b)
(define-fun let1 () (_ BitVec 23) a)
(define-fun let2 () Bool (= let1 let0))
(define-fun let3 () Int fresh_pf1_is_zero)
(define-fun let4 () Int 1)
(define-fun let5 () Bool (= (mod (- let4 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let6 () Bool (= let5 let2))
(define-fun let7 () Int (* let3 let3))
(define-fun let8 () Bool (= (mod (- let7 let3) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let9 () Bool (and let8 let6))
(define-fun let10 () Int 0)
(define-fun let11 () Int 4194304)
(define-fun let12 () (_ BitVec 1) #b1)
(define-fun let13 () (_ BitVec 1) ((_ extract 22 22) let0))
(define-fun let14 () Bool (= let13 let12))
(define-fun let15 () Int (ite let14 let11 let10))
(define-fun let16 () Int 2097152)
(define-fun let17 () (_ BitVec 1) ((_ extract 21 21) let0))
(define-fun let18 () Bool (= let17 let12))
(define-fun let19 () Int (ite let18 let16 let10))
(define-fun let20 () Int 1048576)
(define-fun let21 () (_ BitVec 1) ((_ extract 20 20) let0))
(define-fun let22 () Bool (= let21 let12))
(define-fun let23 () Int (ite let22 let20 let10))
(define-fun let24 () Int 524288)
(define-fun let25 () (_ BitVec 1) ((_ extract 19 19) let0))
(define-fun let26 () Bool (= let25 let12))
(define-fun let27 () Int (ite let26 let24 let10))
(define-fun let28 () Int 262144)
(define-fun let29 () (_ BitVec 1) ((_ extract 18 18) let0))
(define-fun let30 () Bool (= let29 let12))
(define-fun let31 () Int (ite let30 let28 let10))
(define-fun let32 () Int 131072)
(define-fun let33 () (_ BitVec 1) ((_ extract 17 17) let0))
(define-fun let34 () Bool (= let33 let12))
(define-fun let35 () Int (ite let34 let32 let10))
(define-fun let36 () Int 65536)
(define-fun let37 () (_ BitVec 1) ((_ extract 16 16) let0))
(define-fun let38 () Bool (= let37 let12))
(define-fun let39 () Int (ite let38 let36 let10))
(define-fun let40 () Int 32768)
(define-fun let41 () (_ BitVec 1) ((_ extract 15 15) let0))
(define-fun let42 () Bool (= let41 let12))
(define-fun let43 () Int (ite let42 let40 let10))
(define-fun let44 () Int 16384)
(define-fun let45 () (_ BitVec 1) ((_ extract 14 14) let0))
(define-fun let46 () Bool (= let45 let12))
(define-fun let47 () Int (ite let46 let44 let10))
(define-fun let48 () Int 8192)
(define-fun let49 () (_ BitVec 1) ((_ extract 13 13) let0))
(define-fun let50 () Bool (= let49 let12))
(define-fun let51 () Int (ite let50 let48 let10))
(define-fun let52 () Int 4096)
(define-fun let53 () (_ BitVec 1) ((_ extract 12 12) let0))
(define-fun let54 () Bool (= let53 let12))
(define-fun let55 () Int (ite let54 let52 let10))
(define-fun let56 () Int 2048)
(define-fun let57 () (_ BitVec 1) ((_ extract 11 11) let0))
(define-fun let58 () Bool (= let57 let12))
(define-fun let59 () Int (ite let58 let56 let10))
(define-fun let60 () Int 1024)
(define-fun let61 () (_ BitVec 1) ((_ extract 10 10) let0))
(define-fun let62 () Bool (= let61 let12))
(define-fun let63 () Int (ite let62 let60 let10))
(define-fun let64 () Int 512)
(define-fun let65 () (_ BitVec 1) ((_ extract 9 9) let0))
(define-fun let66 () Bool (= let65 let12))
(define-fun let67 () Int (ite let66 let64 let10))
(define-fun let68 () Int 256)
(define-fun let69 () (_ BitVec 1) ((_ extract 8 8) let0))
(define-fun let70 () Bool (= let69 let12))
(define-fun let71 () Int (ite let70 let68 let10))
(define-fun let72 () Int 128)
(define-fun let73 () (_ BitVec 1) ((_ extract 7 7) let0))
(define-fun let74 () Bool (= let73 let12))
(define-fun let75 () Int (ite let74 let72 let10))
(define-fun let76 () Int 64)
(define-fun let77 () (_ BitVec 1) ((_ extract 6 6) let0))
(define-fun let78 () Bool (= let77 let12))
(define-fun let79 () Int (ite let78 let76 let10))
(define-fun let80 () Int 32)
(define-fun let81 () (_ BitVec 1) ((_ extract 5 5) let0))
(define-fun let82 () Bool (= let81 let12))
(define-fun let83 () Int (ite let82 let80 let10))
(define-fun let84 () Int 16)
(define-fun let85 () (_ BitVec 1) ((_ extract 4 4) let0))
(define-fun let86 () Bool (= let85 let12))
(define-fun let87 () Int (ite let86 let84 let10))
(define-fun let88 () Int 8)
(define-fun let89 () (_ BitVec 1) ((_ extract 3 3) let0))
(define-fun let90 () Bool (= let89 let12))
(define-fun let91 () Int (ite let90 let88 let10))
(define-fun let92 () Int 4)
(define-fun let93 () (_ BitVec 1) ((_ extract 2 2) let0))
(define-fun let94 () Bool (= let93 let12))
(define-fun let95 () Int (ite let94 let92 let10))
(define-fun let96 () Int 2)
(define-fun let97 () (_ BitVec 1) ((_ extract 1 1) let0))
(define-fun let98 () Bool (= let97 let12))
(define-fun let99 () Int (ite let98 let96 let10))
(define-fun let100 () (_ BitVec 1) ((_ extract 0 0) let0))
(define-fun let101 () Bool (= let100 let12))
(define-fun let102 () Int (ite let101 let4 let10))
(define-fun let103 () Int (+ let102 let99 let95 let91 let87 let83 let79 let75 let71 let67 let63 let59 let55 let51 let47 let43 let39 let35 let31 let27 let23 let19 let15))
(define-fun let104 () Int (- let103))
(define-fun let105 () (_ BitVec 1) ((_ extract 22 22) let1))
(define-fun let106 () Bool (= let105 let12))
(define-fun let107 () Int (ite let106 let11 let10))
(define-fun let108 () (_ BitVec 1) ((_ extract 21 21) let1))
(define-fun let109 () Bool (= let108 let12))
(define-fun let110 () Int (ite let109 let16 let10))
(define-fun let111 () (_ BitVec 1) ((_ extract 20 20) let1))
(define-fun let112 () Bool (= let111 let12))
(define-fun let113 () Int (ite let112 let20 let10))
(define-fun let114 () (_ BitVec 1) ((_ extract 19 19) let1))
(define-fun let115 () Bool (= let114 let12))
(define-fun let116 () Int (ite let115 let24 let10))
(define-fun let117 () (_ BitVec 1) ((_ extract 18 18) let1))
(define-fun let118 () Bool (= let117 let12))
(define-fun let119 () Int (ite let118 let28 let10))
(define-fun let120 () (_ BitVec 1) ((_ extract 17 17) let1))
(define-fun let121 () Bool (= let120 let12))
(define-fun let122 () Int (ite let121 let32 let10))
(define-fun let123 () (_ BitVec 1) ((_ extract 16 16) let1))
(define-fun let124 () Bool (= let123 let12))
(define-fun let125 () Int (ite let124 let36 let10))
(define-fun let126 () (_ BitVec 1) ((_ extract 15 15) let1))
(define-fun let127 () Bool (= let126 let12))
(define-fun let128 () Int (ite let127 let40 let10))
(define-fun let129 () (_ BitVec 1) ((_ extract 14 14) let1))
(define-fun let130 () Bool (= let129 let12))
(define-fun let131 () Int (ite let130 let44 let10))
(define-fun let132 () (_ BitVec 1) ((_ extract 13 13) let1))
(define-fun let133 () Bool (= let132 let12))
(define-fun let134 () Int (ite let133 let48 let10))
(define-fun let135 () (_ BitVec 1) ((_ extract 12 12) let1))
(define-fun let136 () Bool (= let135 let12))
(define-fun let137 () Int (ite let136 let52 let10))
(define-fun let138 () (_ BitVec 1) ((_ extract 11 11) let1))
(define-fun let139 () Bool (= let138 let12))
(define-fun let140 () Int (ite let139 let56 let10))
(define-fun let141 () (_ BitVec 1) ((_ extract 10 10) let1))
(define-fun let142 () Bool (= let141 let12))
(define-fun let143 () Int (ite let142 let60 let10))
(define-fun let144 () (_ BitVec 1) ((_ extract 9 9) let1))
(define-fun let145 () Bool (= let144 let12))
(define-fun let146 () Int (ite let145 let64 let10))
(define-fun let147 () (_ BitVec 1) ((_ extract 8 8) let1))
(define-fun let148 () Bool (= let147 let12))
(define-fun let149 () Int (ite let148 let68 let10))
(define-fun let150 () (_ BitVec 1) ((_ extract 7 7) let1))
(define-fun let151 () Bool (= let150 let12))
(define-fun let152 () Int (ite let151 let72 let10))
(define-fun let153 () (_ BitVec 1) ((_ extract 6 6) let1))
(define-fun let154 () Bool (= let153 let12))
(define-fun let155 () Int (ite let154 let76 let10))
(define-fun let156 () (_ BitVec 1) ((_ extract 5 5) let1))
(define-fun let157 () Bool (= let156 let12))
(define-fun let158 () Int (ite let157 let80 let10))
(define-fun let159 () (_ BitVec 1) ((_ extract 4 4) let1))
(define-fun let160 () Bool (= let159 let12))
(define-fun let161 () Int (ite let160 let84 let10))
(define-fun let162 () (_ BitVec 1) ((_ extract 3 3) let1))
(define-fun let163 () Bool (= let162 let12))
(define-fun let164 () Int (ite let163 let88 let10))
(define-fun let165 () (_ BitVec 1) ((_ extract 2 2) let1))
(define-fun let166 () Bool (= let165 let12))
(define-fun let167 () Int (ite let166 let92 let10))
(define-fun let168 () (_ BitVec 1) ((_ extract 1 1) let1))
(define-fun let169 () Bool (= let168 let12))
(define-fun let170 () Int (ite let169 let96 let10))
(define-fun let171 () (_ BitVec 1) ((_ extract 0 0) let1))
(define-fun let172 () Bool (= let171 let12))
(define-fun let173 () Int (ite let172 let4 let10))
(define-fun let174 () Int (+ let173 let170 let167 let164 let161 let158 let155 let152 let149 let146 let143 let140 let137 let134 let131 let128 let125 let122 let119 let116 let113 let110 let107))
(define-fun let175 () Int (+ let174 let104))
(define-fun let176 () Int (* let3 let175))
(define-fun let177 () Bool (= (mod (- let176 let10) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let178 () Int (- let3))
(define-fun let179 () Int (+ let178 let4))
(define-fun let180 () Int fresh_pf0_is_zero_inv)
(define-fun let181 () Int (* let180 let175))
(define-fun let182 () Bool (= (mod (- let181 let179) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let183 () Bool (and let182 let177))
(define-fun let184 () Bool (=> let183 let9))
(define-fun let185 () Bool (not let184))
(define-fun let180!p () (Poly Int) (PConst fresh_pf0_is_zero_inv))
(define-fun let4!p () (Poly Int) (PConst 1))
(define-fun let10!p () (Poly Int) (PConst 0))
(define-fun let173!p () (Poly Int) (PAdd (PMul (PConst sel_1) let4!p) (PMul (PSub (PConst 1) (PConst sel_1)) let10!p)))
(define-fun let96!p () (Poly Int) (PConst 2))
(define-fun let170!p () (Poly Int) (PAdd (PMul (PConst sel_2) let96!p) (PMul (PSub (PConst 1) (PConst sel_2)) let10!p)))
(define-fun let92!p () (Poly Int) (PConst 4))
(define-fun let167!p () (Poly Int) (PAdd (PMul (PConst sel_3) let92!p) (PMul (PSub (PConst 1) (PConst sel_3)) let10!p)))
(define-fun let88!p () (Poly Int) (PConst 8))
(define-fun let164!p () (Poly Int) (PAdd (PMul (PConst sel_4) let88!p) (PMul (PSub (PConst 1) (PConst sel_4)) let10!p)))
(define-fun let84!p () (Poly Int) (PConst 16))
(define-fun let161!p () (Poly Int) (PAdd (PMul (PConst sel_5) let84!p) (PMul (PSub (PConst 1) (PConst sel_5)) let10!p)))
(define-fun let80!p () (Poly Int) (PConst 32))
(define-fun let158!p () (Poly Int) (PAdd (PMul (PConst sel_6) let80!p) (PMul (PSub (PConst 1) (PConst sel_6)) let10!p)))
(define-fun let76!p () (Poly Int) (PConst 64))
(define-fun let155!p () (Poly Int) (PAdd (PMul (PConst sel_7) let76!p) (PMul (PSub (PConst 1) (PConst sel_7)) let10!p)))
(define-fun let72!p () (Poly Int) (PConst 128))
(define-fun let152!p () (Poly Int) (PAdd (PMul (PConst sel_8) let72!p) (PMul (PSub (PConst 1) (PConst sel_8)) let10!p)))
(define-fun let68!p () (Poly Int) (PConst 256))
(define-fun let149!p () (Poly Int) (PAdd (PMul (PConst sel_9) let68!p) (PMul (PSub (PConst 1) (PConst sel_9)) let10!p)))
(define-fun let64!p () (Poly Int) (PConst 512))
(define-fun let146!p () (Poly Int) (PAdd (PMul (PConst sel_10) let64!p) (PMul (PSub (PConst 1) (PConst sel_10)) let10!p)))
(define-fun let60!p () (Poly Int) (PConst 1024))
(define-fun let143!p () (Poly Int) (PAdd (PMul (PConst sel_11) let60!p) (PMul (PSub (PConst 1) (PConst sel_11)) let10!p)))
(define-fun let56!p () (Poly Int) (PConst 2048))
(define-fun let140!p () (Poly Int) (PAdd (PMul (PConst sel_12) let56!p) (PMul (PSub (PConst 1) (PConst sel_12)) let10!p)))
(define-fun let52!p () (Poly Int) (PConst 4096))
(define-fun let137!p () (Poly Int) (PAdd (PMul (PConst sel_13) let52!p) (PMul (PSub (PConst 1) (PConst sel_13)) let10!p)))
(define-fun let48!p () (Poly Int) (PConst 8192))
(define-fun let134!p () (Poly Int) (PAdd (PMul (PConst sel_14) let48!p) (PMul (PSub (PConst 1) (PConst sel_14)) let10!p)))
(define-fun let44!p () (Poly Int) (PConst 16384))
(define-fun let131!p () (Poly Int) (PAdd (PMul (PConst sel_15) let44!p) (PMul (PSub (PConst 1) (PConst sel_15)) let10!p)))
(define-fun let40!p () (Poly Int) (PConst 32768))
(define-fun let128!p () (Poly Int) (PAdd (PMul (PConst sel_16) let40!p) (PMul (PSub (PConst 1) (PConst sel_16)) let10!p)))
(define-fun let36!p () (Poly Int) (PConst 65536))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_17) let36!p) (PMul (PSub (PConst 1) (PConst sel_17)) let10!p)))
(define-fun let32!p () (Poly Int) (PConst 131072))
(define-fun let122!p () (Poly Int) (PAdd (PMul (PConst sel_18) let32!p) (PMul (PSub (PConst 1) (PConst sel_18)) let10!p)))
(define-fun let28!p () (Poly Int) (PConst 262144))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_19) let28!p) (PMul (PSub (PConst 1) (PConst sel_19)) let10!p)))
(define-fun let24!p () (Poly Int) (PConst 524288))
(define-fun let116!p () (Poly Int) (PAdd (PMul (PConst sel_20) let24!p) (PMul (PSub (PConst 1) (PConst sel_20)) let10!p)))
(define-fun let20!p () (Poly Int) (PConst 1048576))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_21) let20!p) (PMul (PSub (PConst 1) (PConst sel_21)) let10!p)))
(define-fun let16!p () (Poly Int) (PConst 2097152))
(define-fun let110!p () (Poly Int) (PAdd (PMul (PConst sel_22) let16!p) (PMul (PSub (PConst 1) (PConst sel_22)) let10!p)))
(define-fun let11!p () (Poly Int) (PConst 4194304))
(define-fun let107!p () (Poly Int) (PAdd (PMul (PConst sel_23) let11!p) (PMul (PSub (PConst 1) (PConst sel_23)) let10!p)))
(define-fun let174!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let173!p let170!p) let167!p) let164!p) let161!p) let158!p) let155!p) let152!p) let149!p) let146!p) let143!p) let140!p) let137!p) let134!p) let131!p) let128!p) let125!p) let122!p) let119!p) let116!p) let113!p) let110!p) let107!p))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_24) let4!p) (PMul (PSub (PConst 1) (PConst sel_24)) let10!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_25) let96!p) (PMul (PSub (PConst 1) (PConst sel_25)) let10!p)))
(define-fun let95!p () (Poly Int) (PAdd (PMul (PConst sel_26) let92!p) (PMul (PSub (PConst 1) (PConst sel_26)) let10!p)))
(define-fun let91!p () (Poly Int) (PAdd (PMul (PConst sel_27) let88!p) (PMul (PSub (PConst 1) (PConst sel_27)) let10!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_28) let84!p) (PMul (PSub (PConst 1) (PConst sel_28)) let10!p)))
(define-fun let83!p () (Poly Int) (PAdd (PMul (PConst sel_29) let80!p) (PMul (PSub (PConst 1) (PConst sel_29)) let10!p)))
(define-fun let79!p () (Poly Int) (PAdd (PMul (PConst sel_30) let76!p) (PMul (PSub (PConst 1) (PConst sel_30)) let10!p)))
(define-fun let75!p () (Poly Int) (PAdd (PMul (PConst sel_31) let72!p) (PMul (PSub (PConst 1) (PConst sel_31)) let10!p)))
(define-fun let71!p () (Poly Int) (PAdd (PMul (PConst sel_32) let68!p) (PMul (PSub (PConst 1) (PConst sel_32)) let10!p)))
(define-fun let67!p () (Poly Int) (PAdd (PMul (PConst sel_33) let64!p) (PMul (PSub (PConst 1) (PConst sel_33)) let10!p)))
(define-fun let63!p () (Poly Int) (PAdd (PMul (PConst sel_34) let60!p) (PMul (PSub (PConst 1) (PConst sel_34)) let10!p)))
(define-fun let59!p () (Poly Int) (PAdd (PMul (PConst sel_35) let56!p) (PMul (PSub (PConst 1) (PConst sel_35)) let10!p)))
(define-fun let55!p () (Poly Int) (PAdd (PMul (PConst sel_36) let52!p) (PMul (PSub (PConst 1) (PConst sel_36)) let10!p)))
(define-fun let51!p () (Poly Int) (PAdd (PMul (PConst sel_37) let48!p) (PMul (PSub (PConst 1) (PConst sel_37)) let10!p)))
(define-fun let47!p () (Poly Int) (PAdd (PMul (PConst sel_38) let44!p) (PMul (PSub (PConst 1) (PConst sel_38)) let10!p)))
(define-fun let43!p () (Poly Int) (PAdd (PMul (PConst sel_39) let40!p) (PMul (PSub (PConst 1) (PConst sel_39)) let10!p)))
(define-fun let39!p () (Poly Int) (PAdd (PMul (PConst sel_40) let36!p) (PMul (PSub (PConst 1) (PConst sel_40)) let10!p)))
(define-fun let35!p () (Poly Int) (PAdd (PMul (PConst sel_41) let32!p) (PMul (PSub (PConst 1) (PConst sel_41)) let10!p)))
(define-fun let31!p () (Poly Int) (PAdd (PMul (PConst sel_42) let28!p) (PMul (PSub (PConst 1) (PConst sel_42)) let10!p)))
(define-fun let27!p () (Poly Int) (PAdd (PMul (PConst sel_43) let24!p) (PMul (PSub (PConst 1) (PConst sel_43)) let10!p)))
(define-fun let23!p () (Poly Int) (PAdd (PMul (PConst sel_44) let20!p) (PMul (PSub (PConst 1) (PConst sel_44)) let10!p)))
(define-fun let19!p () (Poly Int) (PAdd (PMul (PConst sel_45) let16!p) (PMul (PSub (PConst 1) (PConst sel_45)) let10!p)))
(define-fun let15!p () (Poly Int) (PAdd (PMul (PConst sel_46) let11!p) (PMul (PSub (PConst 1) (PConst sel_46)) let10!p)))
(define-fun let103!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let102!p let99!p) let95!p) let91!p) let87!p) let83!p) let79!p) let75!p) let71!p) let67!p) let63!p) let59!p) let55!p) let51!p) let47!p) let43!p) let39!p) let35!p) let31!p) let27!p) let23!p) let19!p) let15!p))
(define-fun let104!p () (Poly Int) (PNeg let103!p))
(define-fun let175!p () (Poly Int) (PAdd let174!p let104!p))
(define-fun let181!p () (Poly Int) (PMul let180!p let175!p))
(define-fun let3!p () (Poly Int) (PConst fresh_pf1_is_zero))
(define-fun let178!p () (Poly Int) (PNeg let3!p))
(define-fun let179!p () (Poly Int) (PAdd let178!p let4!p))
(define-fun let176!p () (Poly Int) (PMul let3!p let175!p))
; native part
(assert (>= fresh_pf1_is_zero 0)) ; native 0
(assert (< fresh_pf1_is_zero 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf0_is_zero_inv 0)) ; native 2
(assert (< fresh_pf0_is_zero_inv 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert let182) ; native 4
(assert let177) ; native 5
(assert (not let9)) ; native 6
; selector definitions
(assert (= sel_1 (ite let172 1 0))) ; def sel_1
(assert (= sel_2 (ite let169 1 0))) ; def sel_2
(assert (= sel_3 (ite let166 1 0))) ; def sel_3
(assert (= sel_4 (ite let163 1 0))) ; def sel_4
(assert (= sel_5 (ite let160 1 0))) ; def sel_5
(assert (= sel_6 (ite let157 1 0))) ; def sel_6
(assert (= sel_7 (ite let154 1 0))) ; def sel_7
(assert (= sel_8 (ite let151 1 0))) ; def sel_8
(assert (= sel_9 (ite let148 1 0))) ; def sel_9
(assert (= sel_10 (ite let145 1 0))) ; def sel_10
(assert (= sel_11 (ite let142 1 0))) ; def sel_11
(assert (= sel_12 (ite let139 1 0))) ; def sel_12
(assert (= sel_13 (ite let136 1 0))) ; def sel_13
(assert (= sel_14 (ite let133 1 0))) ; def sel_14
(assert (= sel_15 (ite let130 1 0))) ; def sel_15
(assert (= sel_16 (ite let127 1 0))) ; def sel_16
(assert (= sel_17 (ite let124 1 0))) ; def sel_17
(assert (= sel_18 (ite let121 1 0))) ; def sel_18
(assert (= sel_19 (ite let118 1 0))) ; def sel_19
(assert (= sel_20 (ite let115 1 0))) ; def sel_20
(assert (= sel_21 (ite let112 1 0))) ; def sel_21
(assert (= sel_22 (ite let109 1 0))) ; def sel_22
(assert (= sel_23 (ite let106 1 0))) ; def sel_23
(assert (= sel_24 (ite let101 1 0))) ; def sel_24
(assert (= sel_25 (ite let98 1 0))) ; def sel_25
(assert (= sel_26 (ite let94 1 0))) ; def sel_26
(assert (= sel_27 (ite let90 1 0))) ; def sel_27
(assert (= sel_28 (ite let86 1 0))) ; def sel_28
(assert (= sel_29 (ite let82 1 0))) ; def sel_29
(assert (= sel_30 (ite let78 1 0))) ; def sel_30
(assert (= sel_31 (ite let74 1 0))) ; def sel_31
(assert (= sel_32 (ite let70 1 0))) ; def sel_32
(assert (= sel_33 (ite let66 1 0))) ; def sel_33
(assert (= sel_34 (ite let62 1 0))) ; def sel_34
(assert (= sel_35 (ite let58 1 0))) ; def sel_35
(assert (= sel_36 (ite let54 1 0))) ; def sel_36
(assert (= sel_37 (ite let50 1 0))) ; def sel_37
(assert (= sel_38 (ite let46 1 0))) ; def sel_38
(assert (= sel_39 (ite let42 1 0))) ; def sel_39
(assert (= sel_40 (ite let38 1 0))) ; def sel_40
(assert (= sel_41 (ite let34 1 0))) ; def sel_41
(assert (= sel_42 (ite let30 1 0))) ; def sel_42
(assert (= sel_43 (ite let26 1 0))) ; def sel_43
(assert (= sel_44 (ite let22 1 0))) ; def sel_44
(assert (= sel_45 (ite let18 1 0))) ; def sel_45
(assert (= sel_46 (ite let14 1 0))) ; def sel_46
; algebraic part
(assert (eqmodP1 let181!p let179!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 4
(assert (eqmodP1 let176!p let10!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 5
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
(assert (eqP (PMul (PConst sel_27) (PSub (PConst sel_27) (PConst 1))) (PConst 0))) ; selfact sel_27
(assert (eqP (PMul (PConst sel_28) (PSub (PConst sel_28) (PConst 1))) (PConst 0))) ; selfact sel_28
(assert (eqP (PMul (PConst sel_29) (PSub (PConst sel_29) (PConst 1))) (PConst 0))) ; selfact sel_29
(assert (eqP (PMul (PConst sel_30) (PSub (PConst sel_30) (PConst 1))) (PConst 0))) ; selfact sel_30
(assert (eqP (PMul (PConst sel_31) (PSub (PConst sel_31) (PConst 1))) (PConst 0))) ; selfact sel_31
(assert (eqP (PMul (PConst sel_32) (PSub (PConst sel_32) (PConst 1))) (PConst 0))) ; selfact sel_32
(assert (eqP (PMul (PConst sel_33) (PSub (PConst sel_33) (PConst 1))) (PConst 0))) ; selfact sel_33
(assert (eqP (PMul (PConst sel_34) (PSub (PConst sel_34) (PConst 1))) (PConst 0))) ; selfact sel_34
(assert (eqP (PMul (PConst sel_35) (PSub (PConst sel_35) (PConst 1))) (PConst 0))) ; selfact sel_35
(assert (eqP (PMul (PConst sel_36) (PSub (PConst sel_36) (PConst 1))) (PConst 0))) ; selfact sel_36
(assert (eqP (PMul (PConst sel_37) (PSub (PConst sel_37) (PConst 1))) (PConst 0))) ; selfact sel_37
(assert (eqP (PMul (PConst sel_38) (PSub (PConst sel_38) (PConst 1))) (PConst 0))) ; selfact sel_38
(assert (eqP (PMul (PConst sel_39) (PSub (PConst sel_39) (PConst 1))) (PConst 0))) ; selfact sel_39
(assert (eqP (PMul (PConst sel_40) (PSub (PConst sel_40) (PConst 1))) (PConst 0))) ; selfact sel_40
(assert (eqP (PMul (PConst sel_41) (PSub (PConst sel_41) (PConst 1))) (PConst 0))) ; selfact sel_41
(assert (eqP (PMul (PConst sel_42) (PSub (PConst sel_42) (PConst 1))) (PConst 0))) ; selfact sel_42
(assert (eqP (PMul (PConst sel_43) (PSub (PConst sel_43) (PConst 1))) (PConst 0))) ; selfact sel_43
(assert (eqP (PMul (PConst sel_44) (PSub (PConst sel_44) (PConst 1))) (PConst 0))) ; selfact sel_44
(assert (eqP (PMul (PConst sel_45) (PSub (PConst sel_45) (PConst 1))) (PConst 0))) ; selfact sel_45
(assert (eqP (PMul (PConst sel_46) (PSub (PConst sel_46) (PConst 1))) (PConst 0))) ; selfact sel_46
(check-sat)
(exit)
