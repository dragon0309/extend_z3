; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/tx_val/compilation-sound-none-10v-008t-ff-zokcirc-255b-0s.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 25/25/25/25 disj 0/0/0/0 neg 1/0/1/0 other 50/0/50/0; selectors 10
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
(declare-fun e () Bool)
(declare-fun i () Bool)
(declare-fun j () Bool)
(declare-fun c () Bool)
(declare-fun g () Bool)
(declare-fun a () Bool)
(declare-fun h () Bool)
(declare-fun b () Bool)
(declare-fun f () Bool)
(declare-fun d () Bool)
(declare-fun return_n0 () Int)
(declare-fun e_n2 () Int)
(declare-fun mul_n14 () Int)
(declare-fun mul_n24 () Int)
(declare-fun a_n10 () Int)
(declare-fun mul_n23 () Int)
(declare-fun c_n6 () Int)
(declare-fun mul_n22 () Int)
(declare-fun mul_n17 () Int)
(declare-fun mul_n21 () Int)
(declare-fun mul_n18 () Int)
(declare-fun mul_n20 () Int)
(declare-fun mul_n19 () Int)
(declare-fun g_n9 () Int)
(declare-fun j_n3 () Int)
(declare-fun b_n8 () Int)
(declare-fun h_n7 () Int)
(declare-fun mul_n16 () Int)
(declare-fun mul_n15 () Int)
(declare-fun f_n1 () Int)
(declare-fun d_n4 () Int)
(declare-fun i_n5 () Int)
(declare-fun mul_n13 () Int)
(declare-fun mul_n12 () Int)
(declare-fun mul_n11 () Int)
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
(define-fun let0 () Bool e)
(define-fun let1 () Bool i)
(define-fun let2 () Bool j)
(define-fun let3 () Bool c)
(define-fun let4 () Bool (not let3))
(define-fun let5 () Bool g)
(define-fun let6 () Bool (or let1 let5 let4 let2))
(define-fun let7 () Bool (ite let6 let1 let0))
(define-fun let8 () Bool a)
(define-fun let9 () Bool h)
(define-fun let10 () Bool b)
(define-fun let11 () Bool f)
(define-fun let12 () Bool d)
(define-fun let13 () Bool (or let12 let11 let10 let9))
(define-fun let14 () Bool (or let8 let10))
(define-fun let15 () Bool (and let2 let5 let0 let14))
(define-fun let16 () Bool (or let15 let13 let3 let8))
(define-fun let17 () Bool (and let16 let7))
(define-fun let18 () Int return_n0)
(define-fun let19 () Int 1)
(define-fun let20 () Bool (= (mod (- let19 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let21 () Bool (= let20 let17))
(define-fun let22 () Int 0)
(define-fun let23 () Bool (= (mod (- let22 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let24 () Bool (or let20 let23))
(define-fun let25 () Bool (and let24 let21))
(define-fun let26 () Int e_n2)
(define-fun let27 () Int mul_n14)
(define-fun let28 () Int (+ let27 let26))
(define-fun let29 () Int 52435875175126190479447740508185965837690552500527637822603658699938581184512)
(define-fun let30 () Int mul_n24)
(define-fun let31 () Int (* let30 let29))
(define-fun let32 () Int (+ let31 let19))
(define-fun let33 () Int (* let32 let28))
(define-fun let34 () Bool (= (mod (- let33 let18) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let35 () Int a_n10)
(define-fun let36 () Int (* let35 let29))
(define-fun let37 () Int (+ let36 let19))
(define-fun let38 () Int mul_n23)
(define-fun let39 () Int (* let38 let37))
(define-fun let40 () Bool (= (mod (- let39 let30) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let41 () Int c_n6)
(define-fun let42 () Int (* let41 let29))
(define-fun let43 () Int (+ let42 let19))
(define-fun let44 () Int mul_n22)
(define-fun let45 () Int (* let44 let43))
(define-fun let46 () Bool (= (mod (- let45 let38) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let47 () Int mul_n17)
(define-fun let48 () Int mul_n21)
(define-fun let49 () Int (* let48 let29))
(define-fun let50 () Int (+ let49 let19))
(define-fun let51 () Int (* let50 let47))
(define-fun let52 () Bool (= (mod (- let51 let44) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let53 () Int mul_n18)
(define-fun let54 () Int (* let53 let29))
(define-fun let55 () Int (+ let54 let19))
(define-fun let56 () Int mul_n20)
(define-fun let57 () Int (* let56 let55))
(define-fun let58 () Bool (= (mod (- let57 let48) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let59 () Int mul_n19)
(define-fun let60 () Int (* let59 let26))
(define-fun let61 () Bool (= (mod (- let60 let56) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let62 () Int g_n9)
(define-fun let63 () Int j_n3)
(define-fun let64 () Int (* let63 let62))
(define-fun let65 () Bool (= (mod (- let64 let59) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let66 () Int b_n8)
(define-fun let67 () Int (* let66 let29))
(define-fun let68 () Int (+ let67 let19))
(define-fun let69 () Int (* let37 let68))
(define-fun let70 () Bool (= (mod (- let69 let53) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let71 () Int h_n7)
(define-fun let72 () Int (* let71 let29))
(define-fun let73 () Int (+ let72 let19))
(define-fun let74 () Int mul_n16)
(define-fun let75 () Int (* let74 let73))
(define-fun let76 () Bool (= (mod (- let75 let47) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let77 () Int mul_n15)
(define-fun let78 () Int (* let77 let68))
(define-fun let79 () Bool (= (mod (- let78 let74) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let80 () Int f_n1)
(define-fun let81 () Int (* let80 let29))
(define-fun let82 () Int (+ let81 let19))
(define-fun let83 () Int d_n4)
(define-fun let84 () Int (* let83 let29))
(define-fun let85 () Int (+ let84 let19))
(define-fun let86 () Int (* let85 let82))
(define-fun let87 () Bool (= (mod (- let86 let77) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let88 () Int (* let26 let29))
(define-fun let89 () Int i_n5)
(define-fun let90 () Int (+ let89 let88))
(define-fun let91 () Int mul_n13)
(define-fun let92 () Int (* let91 let29))
(define-fun let93 () Int (+ let92 let19))
(define-fun let94 () Int (* let93 let90))
(define-fun let95 () Bool (= (mod (- let94 let27) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let96 () Int (* let63 let29))
(define-fun let97 () Int (+ let96 let19))
(define-fun let98 () Int mul_n12)
(define-fun let99 () Int (* let98 let97))
(define-fun let100 () Bool (= (mod (- let99 let91) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let101 () Int mul_n11)
(define-fun let102 () Int (* let101 let41))
(define-fun let103 () Bool (= (mod (- let102 let98) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let104 () Int (* let62 let29))
(define-fun let105 () Int (+ let104 let19))
(define-fun let106 () Int (* let89 let29))
(define-fun let107 () Int (+ let106 let19))
(define-fun let108 () Int (* let107 let105))
(define-fun let109 () Bool (= (mod (- let108 let101) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let110 () Bool (and let109 let103 let100 let95 let87 let79 let76 let70 let65 let61 let58 let52 let46 let40 let34))
(define-fun let111 () Int (ite let3 let19 let22))
(define-fun let112 () Bool (= (mod (- let41 let111) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let113 () Int (ite let8 let19 let22))
(define-fun let114 () Bool (= (mod (- let35 let113) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let115 () Int (ite let10 let19 let22))
(define-fun let116 () Bool (= (mod (- let66 let115) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let117 () Int (ite let11 let19 let22))
(define-fun let118 () Bool (= (mod (- let80 let117) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let119 () Int (ite let1 let19 let22))
(define-fun let120 () Bool (= (mod (- let89 let119) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let121 () Int (ite let12 let19 let22))
(define-fun let122 () Bool (= (mod (- let83 let121) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let123 () Int (ite let9 let19 let22))
(define-fun let124 () Bool (= (mod (- let71 let123) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let125 () Int (ite let0 let19 let22))
(define-fun let126 () Bool (= (mod (- let26 let125) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let127 () Int (ite let5 let19 let22))
(define-fun let128 () Bool (= (mod (- let62 let127) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let129 () Int (ite let2 let19 let22))
(define-fun let130 () Bool (= (mod (- let63 let129) 52435875175126190479447740508185965837690552500527637822603658699938581184513) 0))
(define-fun let131 () Bool (and let130 let128 let126 let124 let122 let120 let118 let116 let114 let112))
(define-fun let132 () Bool (and let131 let110))
(define-fun let133 () Bool (=> let132 let25))
(define-fun let134 () Bool (not let133))
(define-fun let63!p () (Poly Int) (PConst j_n3))
(define-fun let19!p () (Poly Int) (PConst 1))
(define-fun let22!p () (Poly Int) (PConst 0))
(define-fun let129!p () (Poly Int) (PAdd (PMul (PConst sel_1) let19!p) (PMul (PSub (PConst 1) (PConst sel_1)) let22!p)))
(define-fun let62!p () (Poly Int) (PConst g_n9))
(define-fun let127!p () (Poly Int) (PAdd (PMul (PConst sel_2) let19!p) (PMul (PSub (PConst 1) (PConst sel_2)) let22!p)))
(define-fun let26!p () (Poly Int) (PConst e_n2))
(define-fun let125!p () (Poly Int) (PAdd (PMul (PConst sel_3) let19!p) (PMul (PSub (PConst 1) (PConst sel_3)) let22!p)))
(define-fun let71!p () (Poly Int) (PConst h_n7))
(define-fun let123!p () (Poly Int) (PAdd (PMul (PConst sel_4) let19!p) (PMul (PSub (PConst 1) (PConst sel_4)) let22!p)))
(define-fun let83!p () (Poly Int) (PConst d_n4))
(define-fun let121!p () (Poly Int) (PAdd (PMul (PConst sel_5) let19!p) (PMul (PSub (PConst 1) (PConst sel_5)) let22!p)))
(define-fun let89!p () (Poly Int) (PConst i_n5))
(define-fun let119!p () (Poly Int) (PAdd (PMul (PConst sel_6) let19!p) (PMul (PSub (PConst 1) (PConst sel_6)) let22!p)))
(define-fun let80!p () (Poly Int) (PConst f_n1))
(define-fun let117!p () (Poly Int) (PAdd (PMul (PConst sel_7) let19!p) (PMul (PSub (PConst 1) (PConst sel_7)) let22!p)))
(define-fun let66!p () (Poly Int) (PConst b_n8))
(define-fun let115!p () (Poly Int) (PAdd (PMul (PConst sel_8) let19!p) (PMul (PSub (PConst 1) (PConst sel_8)) let22!p)))
(define-fun let35!p () (Poly Int) (PConst a_n10))
(define-fun let113!p () (Poly Int) (PAdd (PMul (PConst sel_9) let19!p) (PMul (PSub (PConst 1) (PConst sel_9)) let22!p)))
(define-fun let41!p () (Poly Int) (PConst c_n6))
(define-fun let111!p () (Poly Int) (PAdd (PMul (PConst sel_10) let19!p) (PMul (PSub (PConst 1) (PConst sel_10)) let22!p)))
(define-fun let29!p () (Poly Int) (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184512))
(define-fun let106!p () (Poly Int) (PMul let89!p let29!p))
(define-fun let107!p () (Poly Int) (PAdd let106!p let19!p))
(define-fun let104!p () (Poly Int) (PMul let62!p let29!p))
(define-fun let105!p () (Poly Int) (PAdd let104!p let19!p))
(define-fun let108!p () (Poly Int) (PMul let107!p let105!p))
(define-fun let101!p () (Poly Int) (PConst mul_n11))
(define-fun let102!p () (Poly Int) (PMul let101!p let41!p))
(define-fun let98!p () (Poly Int) (PConst mul_n12))
(define-fun let96!p () (Poly Int) (PMul let63!p let29!p))
(define-fun let97!p () (Poly Int) (PAdd let96!p let19!p))
(define-fun let99!p () (Poly Int) (PMul let98!p let97!p))
(define-fun let91!p () (Poly Int) (PConst mul_n13))
(define-fun let92!p () (Poly Int) (PMul let91!p let29!p))
(define-fun let93!p () (Poly Int) (PAdd let92!p let19!p))
(define-fun let88!p () (Poly Int) (PMul let26!p let29!p))
(define-fun let90!p () (Poly Int) (PAdd let89!p let88!p))
(define-fun let94!p () (Poly Int) (PMul let93!p let90!p))
(define-fun let27!p () (Poly Int) (PConst mul_n14))
(define-fun let84!p () (Poly Int) (PMul let83!p let29!p))
(define-fun let85!p () (Poly Int) (PAdd let84!p let19!p))
(define-fun let81!p () (Poly Int) (PMul let80!p let29!p))
(define-fun let82!p () (Poly Int) (PAdd let81!p let19!p))
(define-fun let86!p () (Poly Int) (PMul let85!p let82!p))
(define-fun let77!p () (Poly Int) (PConst mul_n15))
(define-fun let67!p () (Poly Int) (PMul let66!p let29!p))
(define-fun let68!p () (Poly Int) (PAdd let67!p let19!p))
(define-fun let78!p () (Poly Int) (PMul let77!p let68!p))
(define-fun let74!p () (Poly Int) (PConst mul_n16))
(define-fun let72!p () (Poly Int) (PMul let71!p let29!p))
(define-fun let73!p () (Poly Int) (PAdd let72!p let19!p))
(define-fun let75!p () (Poly Int) (PMul let74!p let73!p))
(define-fun let47!p () (Poly Int) (PConst mul_n17))
(define-fun let36!p () (Poly Int) (PMul let35!p let29!p))
(define-fun let37!p () (Poly Int) (PAdd let36!p let19!p))
(define-fun let69!p () (Poly Int) (PMul let37!p let68!p))
(define-fun let53!p () (Poly Int) (PConst mul_n18))
(define-fun let64!p () (Poly Int) (PMul let63!p let62!p))
(define-fun let59!p () (Poly Int) (PConst mul_n19))
(define-fun let60!p () (Poly Int) (PMul let59!p let26!p))
(define-fun let56!p () (Poly Int) (PConst mul_n20))
(define-fun let54!p () (Poly Int) (PMul let53!p let29!p))
(define-fun let55!p () (Poly Int) (PAdd let54!p let19!p))
(define-fun let57!p () (Poly Int) (PMul let56!p let55!p))
(define-fun let48!p () (Poly Int) (PConst mul_n21))
(define-fun let49!p () (Poly Int) (PMul let48!p let29!p))
(define-fun let50!p () (Poly Int) (PAdd let49!p let19!p))
(define-fun let51!p () (Poly Int) (PMul let50!p let47!p))
(define-fun let44!p () (Poly Int) (PConst mul_n22))
(define-fun let42!p () (Poly Int) (PMul let41!p let29!p))
(define-fun let43!p () (Poly Int) (PAdd let42!p let19!p))
(define-fun let45!p () (Poly Int) (PMul let44!p let43!p))
(define-fun let38!p () (Poly Int) (PConst mul_n23))
(define-fun let39!p () (Poly Int) (PMul let38!p let37!p))
(define-fun let30!p () (Poly Int) (PConst mul_n24))
(define-fun let31!p () (Poly Int) (PMul let30!p let29!p))
(define-fun let32!p () (Poly Int) (PAdd let31!p let19!p))
(define-fun let28!p () (Poly Int) (PAdd let27!p let26!p))
(define-fun let33!p () (Poly Int) (PMul let32!p let28!p))
(define-fun let18!p () (Poly Int) (PConst return_n0))
; native part
(assert (>= return_n0 0)) ; native 0
(assert (< return_n0 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 1
(assert (>= e_n2 0)) ; native 2
(assert (< e_n2 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 3
(assert (>= mul_n14 0)) ; native 4
(assert (< mul_n14 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 5
(assert (>= mul_n24 0)) ; native 6
(assert (< mul_n24 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 7
(assert (>= a_n10 0)) ; native 8
(assert (< a_n10 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 9
(assert (>= mul_n23 0)) ; native 10
(assert (< mul_n23 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 11
(assert (>= c_n6 0)) ; native 12
(assert (< c_n6 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 13
(assert (>= mul_n22 0)) ; native 14
(assert (< mul_n22 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 15
(assert (>= mul_n17 0)) ; native 16
(assert (< mul_n17 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 17
(assert (>= mul_n21 0)) ; native 18
(assert (< mul_n21 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 19
(assert (>= mul_n18 0)) ; native 20
(assert (< mul_n18 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 21
(assert (>= mul_n20 0)) ; native 22
(assert (< mul_n20 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 23
(assert (>= mul_n19 0)) ; native 24
(assert (< mul_n19 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 25
(assert (>= g_n9 0)) ; native 26
(assert (< g_n9 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 27
(assert (>= j_n3 0)) ; native 28
(assert (< j_n3 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 29
(assert (>= b_n8 0)) ; native 30
(assert (< b_n8 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 31
(assert (>= h_n7 0)) ; native 32
(assert (< h_n7 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 33
(assert (>= mul_n16 0)) ; native 34
(assert (< mul_n16 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 35
(assert (>= mul_n15 0)) ; native 36
(assert (< mul_n15 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 37
(assert (>= f_n1 0)) ; native 38
(assert (< f_n1 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 39
(assert (>= d_n4 0)) ; native 40
(assert (< d_n4 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 41
(assert (>= i_n5 0)) ; native 42
(assert (< i_n5 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 43
(assert (>= mul_n13 0)) ; native 44
(assert (< mul_n13 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 45
(assert (>= mul_n12 0)) ; native 46
(assert (< mul_n12 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 47
(assert (>= mul_n11 0)) ; native 48
(assert (< mul_n11 52435875175126190479447740508185965837690552500527637822603658699938581184513)) ; native 49
(assert let130) ; native 50
(assert let128) ; native 51
(assert let126) ; native 52
(assert let124) ; native 53
(assert let122) ; native 54
(assert let120) ; native 55
(assert let118) ; native 56
(assert let116) ; native 57
(assert let114) ; native 58
(assert let112) ; native 59
(assert let109) ; native 60
(assert let103) ; native 61
(assert let100) ; native 62
(assert let95) ; native 63
(assert let87) ; native 64
(assert let79) ; native 65
(assert let76) ; native 66
(assert let70) ; native 67
(assert let65) ; native 68
(assert let61) ; native 69
(assert let58) ; native 70
(assert let52) ; native 71
(assert let46) ; native 72
(assert let40) ; native 73
(assert let34) ; native 74
(assert (not let25)) ; native 75
; selector definitions
(assert (= sel_1 (ite let2 1 0))) ; def sel_1
(assert (= sel_2 (ite let5 1 0))) ; def sel_2
(assert (= sel_3 (ite let0 1 0))) ; def sel_3
(assert (= sel_4 (ite let9 1 0))) ; def sel_4
(assert (= sel_5 (ite let12 1 0))) ; def sel_5
(assert (= sel_6 (ite let1 1 0))) ; def sel_6
(assert (= sel_7 (ite let11 1 0))) ; def sel_7
(assert (= sel_8 (ite let10 1 0))) ; def sel_8
(assert (= sel_9 (ite let8 1 0))) ; def sel_9
(assert (= sel_10 (ite let3 1 0))) ; def sel_10
; algebraic part
(assert (eqmodP1 let63!p let129!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 50
(assert (eqmodP1 let62!p let127!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 51
(assert (eqmodP1 let26!p let125!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 52
(assert (eqmodP1 let71!p let123!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 53
(assert (eqmodP1 let83!p let121!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 54
(assert (eqmodP1 let89!p let119!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 55
(assert (eqmodP1 let80!p let117!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 56
(assert (eqmodP1 let66!p let115!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 57
(assert (eqmodP1 let35!p let113!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 58
(assert (eqmodP1 let41!p let111!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 59
(assert (eqmodP1 let108!p let101!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 60
(assert (eqmodP1 let102!p let98!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 61
(assert (eqmodP1 let99!p let91!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 62
(assert (eqmodP1 let94!p let27!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 63
(assert (eqmodP1 let86!p let77!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 64
(assert (eqmodP1 let78!p let74!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 65
(assert (eqmodP1 let75!p let47!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 66
(assert (eqmodP1 let69!p let53!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 67
(assert (eqmodP1 let64!p let59!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 68
(assert (eqmodP1 let60!p let56!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 69
(assert (eqmodP1 let57!p let48!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 70
(assert (eqmodP1 let51!p let44!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 71
(assert (eqmodP1 let45!p let38!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 72
(assert (eqmodP1 let39!p let30!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 73
(assert (eqmodP1 let33!p let18!p (PConst 52435875175126190479447740508185965837690552500527637822603658699938581184513))) ; poly 74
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
(check-sat)
(exit)
