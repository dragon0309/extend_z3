; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/circ/sound_bvmul_8.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 17/17/17/17 disj 0/0/0/0 neg 1/0/1/0 other 32/0/32/0; selectors 16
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
(declare-fun fresh_pf7_sum_bit7 () Int)
(declare-fun b () (_ BitVec 8))
(declare-fun a () (_ BitVec 8))
(declare-fun fresh_pf6_sum_bit6 () Int)
(declare-fun fresh_pf5_sum_bit5 () Int)
(declare-fun fresh_pf4_sum_bit4 () Int)
(declare-fun fresh_pf3_sum_bit3 () Int)
(declare-fun fresh_pf2_sum_bit2 () Int)
(declare-fun fresh_pf1_sum_bit1 () Int)
(declare-fun fresh_pf0_sum_bit0 () Int)
(declare-fun fresh_pf15_sum_bit15 () Int)
(declare-fun fresh_pf14_sum_bit14 () Int)
(declare-fun fresh_pf13_sum_bit13 () Int)
(declare-fun fresh_pf12_sum_bit12 () Int)
(declare-fun fresh_pf11_sum_bit11 () Int)
(declare-fun fresh_pf10_sum_bit10 () Int)
(declare-fun fresh_pf9_sum_bit9 () Int)
(declare-fun fresh_pf8_sum_bit8 () Int)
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
(define-fun let0 () Int fresh_pf7_sum_bit7)
(define-fun let1 () Int 0)
(define-fun let2 () Int 1)
(define-fun let3 () (_ BitVec 1) #b1)
(define-fun let4 () (_ BitVec 8) b)
(define-fun let5 () (_ BitVec 8) a)
(define-fun let6 () (_ BitVec 8) (bvmul let5 let4))
(define-fun let7 () (_ BitVec 1) ((_ extract 7 7) let6))
(define-fun let8 () Bool (= let7 let3))
(define-fun let9 () Int (ite let8 let2 let1))
(define-fun let10 () Bool (= (mod (- let9 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let11 () Int fresh_pf6_sum_bit6)
(define-fun let12 () (_ BitVec 1) ((_ extract 6 6) let6))
(define-fun let13 () Bool (= let12 let3))
(define-fun let14 () Int (ite let13 let2 let1))
(define-fun let15 () Bool (= (mod (- let14 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let16 () Int fresh_pf5_sum_bit5)
(define-fun let17 () (_ BitVec 1) ((_ extract 5 5) let6))
(define-fun let18 () Bool (= let17 let3))
(define-fun let19 () Int (ite let18 let2 let1))
(define-fun let20 () Bool (= (mod (- let19 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Int fresh_pf4_sum_bit4)
(define-fun let22 () (_ BitVec 1) ((_ extract 4 4) let6))
(define-fun let23 () Bool (= let22 let3))
(define-fun let24 () Int (ite let23 let2 let1))
(define-fun let25 () Bool (= (mod (- let24 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let26 () Int fresh_pf3_sum_bit3)
(define-fun let27 () (_ BitVec 1) ((_ extract 3 3) let6))
(define-fun let28 () Bool (= let27 let3))
(define-fun let29 () Int (ite let28 let2 let1))
(define-fun let30 () Bool (= (mod (- let29 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let31 () Int fresh_pf2_sum_bit2)
(define-fun let32 () (_ BitVec 1) ((_ extract 2 2) let6))
(define-fun let33 () Bool (= let32 let3))
(define-fun let34 () Int (ite let33 let2 let1))
(define-fun let35 () Bool (= (mod (- let34 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let36 () Int fresh_pf1_sum_bit1)
(define-fun let37 () (_ BitVec 1) ((_ extract 1 1) let6))
(define-fun let38 () Bool (= let37 let3))
(define-fun let39 () Int (ite let38 let2 let1))
(define-fun let40 () Bool (= (mod (- let39 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int fresh_pf0_sum_bit0)
(define-fun let42 () (_ BitVec 1) ((_ extract 0 0) let6))
(define-fun let43 () Bool (= let42 let3))
(define-fun let44 () Int (ite let43 let2 let1))
(define-fun let45 () Bool (= (mod (- let44 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let46 () Bool (and let45 let40 let35 let30 let25 let20 let15 let10))
(define-fun let47 () Int 128)
(define-fun let48 () (_ BitVec 1) ((_ extract 7 7) let4))
(define-fun let49 () Bool (= let48 let3))
(define-fun let50 () Int (ite let49 let47 let1))
(define-fun let51 () Int 64)
(define-fun let52 () (_ BitVec 1) ((_ extract 6 6) let4))
(define-fun let53 () Bool (= let52 let3))
(define-fun let54 () Int (ite let53 let51 let1))
(define-fun let55 () Int 32)
(define-fun let56 () (_ BitVec 1) ((_ extract 5 5) let4))
(define-fun let57 () Bool (= let56 let3))
(define-fun let58 () Int (ite let57 let55 let1))
(define-fun let59 () Int 16)
(define-fun let60 () (_ BitVec 1) ((_ extract 4 4) let4))
(define-fun let61 () Bool (= let60 let3))
(define-fun let62 () Int (ite let61 let59 let1))
(define-fun let63 () Int 8)
(define-fun let64 () (_ BitVec 1) ((_ extract 3 3) let4))
(define-fun let65 () Bool (= let64 let3))
(define-fun let66 () Int (ite let65 let63 let1))
(define-fun let67 () Int 4)
(define-fun let68 () (_ BitVec 1) ((_ extract 2 2) let4))
(define-fun let69 () Bool (= let68 let3))
(define-fun let70 () Int (ite let69 let67 let1))
(define-fun let71 () Int 2)
(define-fun let72 () (_ BitVec 1) ((_ extract 1 1) let4))
(define-fun let73 () Bool (= let72 let3))
(define-fun let74 () Int (ite let73 let71 let1))
(define-fun let75 () (_ BitVec 1) ((_ extract 0 0) let4))
(define-fun let76 () Bool (= let75 let3))
(define-fun let77 () Int (ite let76 let2 let1))
(define-fun let78 () Int (+ let77 let74 let70 let66 let62 let58 let54 let50))
(define-fun let79 () (_ BitVec 1) ((_ extract 7 7) let5))
(define-fun let80 () Bool (= let79 let3))
(define-fun let81 () Int (ite let80 let47 let1))
(define-fun let82 () (_ BitVec 1) ((_ extract 6 6) let5))
(define-fun let83 () Bool (= let82 let3))
(define-fun let84 () Int (ite let83 let51 let1))
(define-fun let85 () (_ BitVec 1) ((_ extract 5 5) let5))
(define-fun let86 () Bool (= let85 let3))
(define-fun let87 () Int (ite let86 let55 let1))
(define-fun let88 () (_ BitVec 1) ((_ extract 4 4) let5))
(define-fun let89 () Bool (= let88 let3))
(define-fun let90 () Int (ite let89 let59 let1))
(define-fun let91 () (_ BitVec 1) ((_ extract 3 3) let5))
(define-fun let92 () Bool (= let91 let3))
(define-fun let93 () Int (ite let92 let63 let1))
(define-fun let94 () (_ BitVec 1) ((_ extract 2 2) let5))
(define-fun let95 () Bool (= let94 let3))
(define-fun let96 () Int (ite let95 let67 let1))
(define-fun let97 () (_ BitVec 1) ((_ extract 1 1) let5))
(define-fun let98 () Bool (= let97 let3))
(define-fun let99 () Int (ite let98 let71 let1))
(define-fun let100 () (_ BitVec 1) ((_ extract 0 0) let5))
(define-fun let101 () Bool (= let100 let3))
(define-fun let102 () Int (ite let101 let2 let1))
(define-fun let103 () Int (+ let102 let99 let96 let93 let90 let87 let84 let81))
(define-fun let104 () Int (* let103 let78))
(define-fun let105 () Int 32768)
(define-fun let106 () Int fresh_pf15_sum_bit15)
(define-fun let107 () Int (* let106 let105))
(define-fun let108 () Int 16384)
(define-fun let109 () Int fresh_pf14_sum_bit14)
(define-fun let110 () Int (* let109 let108))
(define-fun let111 () Int 8192)
(define-fun let112 () Int fresh_pf13_sum_bit13)
(define-fun let113 () Int (* let112 let111))
(define-fun let114 () Int 4096)
(define-fun let115 () Int fresh_pf12_sum_bit12)
(define-fun let116 () Int (* let115 let114))
(define-fun let117 () Int 2048)
(define-fun let118 () Int fresh_pf11_sum_bit11)
(define-fun let119 () Int (* let118 let117))
(define-fun let120 () Int 1024)
(define-fun let121 () Int fresh_pf10_sum_bit10)
(define-fun let122 () Int (* let121 let120))
(define-fun let123 () Int 512)
(define-fun let124 () Int fresh_pf9_sum_bit9)
(define-fun let125 () Int (* let124 let123))
(define-fun let126 () Int 256)
(define-fun let127 () Int fresh_pf8_sum_bit8)
(define-fun let128 () Int (* let127 let126))
(define-fun let129 () Int (* let0 let47))
(define-fun let130 () Int (* let11 let51))
(define-fun let131 () Int (* let16 let55))
(define-fun let132 () Int (* let21 let59))
(define-fun let133 () Int (* let26 let63))
(define-fun let134 () Int (* let31 let67))
(define-fun let135 () Int (* let36 let71))
(define-fun let136 () Int (+ let41 let135 let134 let133 let132 let131 let130 let129 let128 let125 let122 let119 let116 let113 let110 let107))
(define-fun let137 () Bool (= (mod (- let136 let104) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let138 () Int (* let106 let106))
(define-fun let139 () Bool (= (mod (- let138 let106) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let140 () Int (* let109 let109))
(define-fun let141 () Bool (= (mod (- let140 let109) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let142 () Int (* let112 let112))
(define-fun let143 () Bool (= (mod (- let142 let112) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let144 () Int (* let115 let115))
(define-fun let145 () Bool (= (mod (- let144 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let146 () Int (* let118 let118))
(define-fun let147 () Bool (= (mod (- let146 let118) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let148 () Int (* let121 let121))
(define-fun let149 () Bool (= (mod (- let148 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let150 () Int (* let124 let124))
(define-fun let151 () Bool (= (mod (- let150 let124) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let152 () Int (* let127 let127))
(define-fun let153 () Bool (= (mod (- let152 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let154 () Int (* let0 let0))
(define-fun let155 () Bool (= (mod (- let154 let0) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let156 () Int (* let11 let11))
(define-fun let157 () Bool (= (mod (- let156 let11) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let158 () Int (* let16 let16))
(define-fun let159 () Bool (= (mod (- let158 let16) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let160 () Int (* let21 let21))
(define-fun let161 () Bool (= (mod (- let160 let21) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let162 () Int (* let26 let26))
(define-fun let163 () Bool (= (mod (- let162 let26) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let164 () Int (* let31 let31))
(define-fun let165 () Bool (= (mod (- let164 let31) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let166 () Int (* let36 let36))
(define-fun let167 () Bool (= (mod (- let166 let36) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let168 () Int (* let41 let41))
(define-fun let169 () Bool (= (mod (- let168 let41) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let170 () Bool (and let169 let167 let165 let163 let161 let159 let157 let155 let153 let151 let149 let147 let145 let143 let141 let139 let137))
(define-fun let171 () Bool (=> let170 let46))
(define-fun let172 () Bool (not let171))
(define-fun let41!p () (Poly Int) (PConst fresh_pf0_sum_bit0))
(define-fun let168!p () (Poly Int) (PMul let41!p let41!p))
(define-fun let36!p () (Poly Int) (PConst fresh_pf1_sum_bit1))
(define-fun let166!p () (Poly Int) (PMul let36!p let36!p))
(define-fun let31!p () (Poly Int) (PConst fresh_pf2_sum_bit2))
(define-fun let164!p () (Poly Int) (PMul let31!p let31!p))
(define-fun let26!p () (Poly Int) (PConst fresh_pf3_sum_bit3))
(define-fun let162!p () (Poly Int) (PMul let26!p let26!p))
(define-fun let21!p () (Poly Int) (PConst fresh_pf4_sum_bit4))
(define-fun let160!p () (Poly Int) (PMul let21!p let21!p))
(define-fun let16!p () (Poly Int) (PConst fresh_pf5_sum_bit5))
(define-fun let158!p () (Poly Int) (PMul let16!p let16!p))
(define-fun let11!p () (Poly Int) (PConst fresh_pf6_sum_bit6))
(define-fun let156!p () (Poly Int) (PMul let11!p let11!p))
(define-fun let0!p () (Poly Int) (PConst fresh_pf7_sum_bit7))
(define-fun let154!p () (Poly Int) (PMul let0!p let0!p))
(define-fun let127!p () (Poly Int) (PConst fresh_pf8_sum_bit8))
(define-fun let152!p () (Poly Int) (PMul let127!p let127!p))
(define-fun let124!p () (Poly Int) (PConst fresh_pf9_sum_bit9))
(define-fun let150!p () (Poly Int) (PMul let124!p let124!p))
(define-fun let121!p () (Poly Int) (PConst fresh_pf10_sum_bit10))
(define-fun let148!p () (Poly Int) (PMul let121!p let121!p))
(define-fun let118!p () (Poly Int) (PConst fresh_pf11_sum_bit11))
(define-fun let146!p () (Poly Int) (PMul let118!p let118!p))
(define-fun let115!p () (Poly Int) (PConst fresh_pf12_sum_bit12))
(define-fun let144!p () (Poly Int) (PMul let115!p let115!p))
(define-fun let112!p () (Poly Int) (PConst fresh_pf13_sum_bit13))
(define-fun let142!p () (Poly Int) (PMul let112!p let112!p))
(define-fun let109!p () (Poly Int) (PConst fresh_pf14_sum_bit14))
(define-fun let140!p () (Poly Int) (PMul let109!p let109!p))
(define-fun let106!p () (Poly Int) (PConst fresh_pf15_sum_bit15))
(define-fun let138!p () (Poly Int) (PMul let106!p let106!p))
(define-fun let71!p () (Poly Int) (PConst 2))
(define-fun let135!p () (Poly Int) (PMul let36!p let71!p))
(define-fun let67!p () (Poly Int) (PConst 4))
(define-fun let134!p () (Poly Int) (PMul let31!p let67!p))
(define-fun let63!p () (Poly Int) (PConst 8))
(define-fun let133!p () (Poly Int) (PMul let26!p let63!p))
(define-fun let59!p () (Poly Int) (PConst 16))
(define-fun let132!p () (Poly Int) (PMul let21!p let59!p))
(define-fun let55!p () (Poly Int) (PConst 32))
(define-fun let131!p () (Poly Int) (PMul let16!p let55!p))
(define-fun let51!p () (Poly Int) (PConst 64))
(define-fun let130!p () (Poly Int) (PMul let11!p let51!p))
(define-fun let47!p () (Poly Int) (PConst 128))
(define-fun let129!p () (Poly Int) (PMul let0!p let47!p))
(define-fun let126!p () (Poly Int) (PConst 256))
(define-fun let128!p () (Poly Int) (PMul let127!p let126!p))
(define-fun let123!p () (Poly Int) (PConst 512))
(define-fun let125!p () (Poly Int) (PMul let124!p let123!p))
(define-fun let120!p () (Poly Int) (PConst 1024))
(define-fun let122!p () (Poly Int) (PMul let121!p let120!p))
(define-fun let117!p () (Poly Int) (PConst 2048))
(define-fun let119!p () (Poly Int) (PMul let118!p let117!p))
(define-fun let114!p () (Poly Int) (PConst 4096))
(define-fun let116!p () (Poly Int) (PMul let115!p let114!p))
(define-fun let111!p () (Poly Int) (PConst 8192))
(define-fun let113!p () (Poly Int) (PMul let112!p let111!p))
(define-fun let108!p () (Poly Int) (PConst 16384))
(define-fun let110!p () (Poly Int) (PMul let109!p let108!p))
(define-fun let105!p () (Poly Int) (PConst 32768))
(define-fun let107!p () (Poly Int) (PMul let106!p let105!p))
(define-fun let136!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let41!p let135!p) let134!p) let133!p) let132!p) let131!p) let130!p) let129!p) let128!p) let125!p) let122!p) let119!p) let116!p) let113!p) let110!p) let107!p))
(define-fun let2!p () (Poly Int) (PConst 1))
(define-fun let1!p () (Poly Int) (PConst 0))
(define-fun let102!p () (Poly Int) (PAdd (PMul (PConst sel_1) let2!p) (PMul (PSub (PConst 1) (PConst sel_1)) let1!p)))
(define-fun let99!p () (Poly Int) (PAdd (PMul (PConst sel_2) let71!p) (PMul (PSub (PConst 1) (PConst sel_2)) let1!p)))
(define-fun let96!p () (Poly Int) (PAdd (PMul (PConst sel_3) let67!p) (PMul (PSub (PConst 1) (PConst sel_3)) let1!p)))
(define-fun let93!p () (Poly Int) (PAdd (PMul (PConst sel_4) let63!p) (PMul (PSub (PConst 1) (PConst sel_4)) let1!p)))
(define-fun let90!p () (Poly Int) (PAdd (PMul (PConst sel_5) let59!p) (PMul (PSub (PConst 1) (PConst sel_5)) let1!p)))
(define-fun let87!p () (Poly Int) (PAdd (PMul (PConst sel_6) let55!p) (PMul (PSub (PConst 1) (PConst sel_6)) let1!p)))
(define-fun let84!p () (Poly Int) (PAdd (PMul (PConst sel_7) let51!p) (PMul (PSub (PConst 1) (PConst sel_7)) let1!p)))
(define-fun let81!p () (Poly Int) (PAdd (PMul (PConst sel_8) let47!p) (PMul (PSub (PConst 1) (PConst sel_8)) let1!p)))
(define-fun let103!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let102!p let99!p) let96!p) let93!p) let90!p) let87!p) let84!p) let81!p))
(define-fun let77!p () (Poly Int) (PAdd (PMul (PConst sel_9) let2!p) (PMul (PSub (PConst 1) (PConst sel_9)) let1!p)))
(define-fun let74!p () (Poly Int) (PAdd (PMul (PConst sel_10) let71!p) (PMul (PSub (PConst 1) (PConst sel_10)) let1!p)))
(define-fun let70!p () (Poly Int) (PAdd (PMul (PConst sel_11) let67!p) (PMul (PSub (PConst 1) (PConst sel_11)) let1!p)))
(define-fun let66!p () (Poly Int) (PAdd (PMul (PConst sel_12) let63!p) (PMul (PSub (PConst 1) (PConst sel_12)) let1!p)))
(define-fun let62!p () (Poly Int) (PAdd (PMul (PConst sel_13) let59!p) (PMul (PSub (PConst 1) (PConst sel_13)) let1!p)))
(define-fun let58!p () (Poly Int) (PAdd (PMul (PConst sel_14) let55!p) (PMul (PSub (PConst 1) (PConst sel_14)) let1!p)))
(define-fun let54!p () (Poly Int) (PAdd (PMul (PConst sel_15) let51!p) (PMul (PSub (PConst 1) (PConst sel_15)) let1!p)))
(define-fun let50!p () (Poly Int) (PAdd (PMul (PConst sel_16) let47!p) (PMul (PSub (PConst 1) (PConst sel_16)) let1!p)))
(define-fun let78!p () (Poly Int) (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd let77!p let74!p) let70!p) let66!p) let62!p) let58!p) let54!p) let50!p))
(define-fun let104!p () (Poly Int) (PMul let103!p let78!p))
; native part
(assert (>= fresh_pf7_sum_bit7 0)) ; native 0
(assert (< fresh_pf7_sum_bit7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= fresh_pf6_sum_bit6 0)) ; native 2
(assert (< fresh_pf6_sum_bit6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= fresh_pf5_sum_bit5 0)) ; native 4
(assert (< fresh_pf5_sum_bit5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= fresh_pf4_sum_bit4 0)) ; native 6
(assert (< fresh_pf4_sum_bit4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= fresh_pf3_sum_bit3 0)) ; native 8
(assert (< fresh_pf3_sum_bit3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= fresh_pf2_sum_bit2 0)) ; native 10
(assert (< fresh_pf2_sum_bit2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= fresh_pf1_sum_bit1 0)) ; native 12
(assert (< fresh_pf1_sum_bit1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= fresh_pf0_sum_bit0 0)) ; native 14
(assert (< fresh_pf0_sum_bit0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= fresh_pf15_sum_bit15 0)) ; native 16
(assert (< fresh_pf15_sum_bit15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= fresh_pf14_sum_bit14 0)) ; native 18
(assert (< fresh_pf14_sum_bit14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= fresh_pf13_sum_bit13 0)) ; native 20
(assert (< fresh_pf13_sum_bit13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= fresh_pf12_sum_bit12 0)) ; native 22
(assert (< fresh_pf12_sum_bit12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= fresh_pf11_sum_bit11 0)) ; native 24
(assert (< fresh_pf11_sum_bit11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= fresh_pf10_sum_bit10 0)) ; native 26
(assert (< fresh_pf10_sum_bit10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= fresh_pf9_sum_bit9 0)) ; native 28
(assert (< fresh_pf9_sum_bit9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= fresh_pf8_sum_bit8 0)) ; native 30
(assert (< fresh_pf8_sum_bit8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert let169) ; native 32
(assert let167) ; native 33
(assert let165) ; native 34
(assert let163) ; native 35
(assert let161) ; native 36
(assert let159) ; native 37
(assert let157) ; native 38
(assert let155) ; native 39
(assert let153) ; native 40
(assert let151) ; native 41
(assert let149) ; native 42
(assert let147) ; native 43
(assert let145) ; native 44
(assert let143) ; native 45
(assert let141) ; native 46
(assert let139) ; native 47
(assert let137) ; native 48
(assert (not let46)) ; native 49
; selector definitions
(assert (= sel_1 (ite let101 1 0))) ; def sel_1
(assert (= sel_2 (ite let98 1 0))) ; def sel_2
(assert (= sel_3 (ite let95 1 0))) ; def sel_3
(assert (= sel_4 (ite let92 1 0))) ; def sel_4
(assert (= sel_5 (ite let89 1 0))) ; def sel_5
(assert (= sel_6 (ite let86 1 0))) ; def sel_6
(assert (= sel_7 (ite let83 1 0))) ; def sel_7
(assert (= sel_8 (ite let80 1 0))) ; def sel_8
(assert (= sel_9 (ite let76 1 0))) ; def sel_9
(assert (= sel_10 (ite let73 1 0))) ; def sel_10
(assert (= sel_11 (ite let69 1 0))) ; def sel_11
(assert (= sel_12 (ite let65 1 0))) ; def sel_12
(assert (= sel_13 (ite let61 1 0))) ; def sel_13
(assert (= sel_14 (ite let57 1 0))) ; def sel_14
(assert (= sel_15 (ite let53 1 0))) ; def sel_15
(assert (= sel_16 (ite let49 1 0))) ; def sel_16
; algebraic part
(assert (eqmodP1 let168!p let41!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 32
(assert (eqmodP1 let166!p let36!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 33
(assert (eqmodP1 let164!p let31!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 34
(assert (eqmodP1 let162!p let26!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 35
(assert (eqmodP1 let160!p let21!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 36
(assert (eqmodP1 let158!p let16!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 37
(assert (eqmodP1 let156!p let11!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 38
(assert (eqmodP1 let154!p let0!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 39
(assert (eqmodP1 let152!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 40
(assert (eqmodP1 let150!p let124!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 41
(assert (eqmodP1 let148!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 42
(assert (eqmodP1 let146!p let118!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 43
(assert (eqmodP1 let144!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 44
(assert (eqmodP1 let142!p let112!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 45
(assert (eqmodP1 let140!p let109!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 46
(assert (eqmodP1 let138!p let106!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 47
(assert (eqmodP1 let136!p let104!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 48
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
