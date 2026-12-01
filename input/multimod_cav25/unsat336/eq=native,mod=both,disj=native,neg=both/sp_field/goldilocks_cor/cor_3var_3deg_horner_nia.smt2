; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/sp_field/goldilocks_cor/cor_3var_3deg_horner_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 44/0/44/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic ALL)
(set-info :status unsat)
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
(declare-fun q_0 () Int)
(declare-fun r_0 () Int)
(declare-fun x () Int)
(declare-fun q_1 () Int)
(declare-fun r_1 () Int)
(declare-fun y () Int)
(declare-fun q_2 () Int)
(declare-fun r_2 () Int)
(declare-fun q_3 () Int)
(declare-fun r_3 () Int)
(declare-fun z () Int)
; native part
(assert (<= 0 q_0)) ; native 0
(assert (< q_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 1
(assert (<= 0 q_0)) ; native 2
(assert (< q_0 3564220999)) ; native 3
(assert (<= 0 r_0)) ; native 4
(assert (< r_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 5
(assert (<= 0 r_0)) ; native 6
(assert (< r_0 3564220999)) ; native 7
(assert (<= 0 x)) ; native 8
(assert (< x 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 9
(assert (<= 0 x)) ; native 10
(assert (< x 3564220999)) ; native 11
(assert (<= 0 q_1)) ; native 12
(assert (< q_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 13
(assert (<= 0 q_1)) ; native 14
(assert (< q_1 3564220999)) ; native 15
(assert (<= 0 r_1)) ; native 16
(assert (< r_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 17
(assert (<= 0 r_1)) ; native 18
(assert (< r_1 3564220999)) ; native 19
(assert (<= 0 y)) ; native 20
(assert (< y 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 21
(assert (<= 0 y)) ; native 22
(assert (< y 3564220999)) ; native 23
(assert (<= 0 q_2)) ; native 24
(assert (< q_2 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 25
(assert (<= 0 q_2)) ; native 26
(assert (< q_2 3564220999)) ; native 27
(assert (<= 0 r_2)) ; native 28
(assert (< r_2 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 29
(assert (<= 0 r_2)) ; native 30
(assert (< r_2 3564220999)) ; native 31
(assert (<= 0 q_3)) ; native 32
(assert (< q_3 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 33
(assert (<= 0 q_3)) ; native 34
(assert (< q_3 3564220999)) ; native 35
(assert (<= 0 r_3)) ; native 36
(assert (< r_3 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 37
(assert (<= 0 r_3)) ; native 38
(assert (< r_3 3564220999)) ; native 39
(assert (<= 0 z)) ; native 40
(assert (< z 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 41
(assert (<= 0 z)) ; native 42
(assert (< z 3564220999)) ; native 43
(assert (let ((a!1 (mod (- (* z x) (+ (* q_3 3564220999) r_3)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 44
(assert (let ((a!1 (mod (- (+ x r_3) (+ (* q_2 3564220999) r_2)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 45
(assert (let ((a!1 (mod (- (* y r_2) (+ (* q_1 3564220999) r_1)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 46
(assert (let ((a!1 (mod (- (+ x r_1) (+ (* q_0 3564220999) r_0)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 47
(assert (let ((a!1 (+ x (* y (+ x (* z x)))))) (not (= (mod (- r_0 a!1) 3564220999) 0)))) ; native 48
; algebraic part
(assert (eqmodP1 (PMul (PConst z) (PConst x)) (PAdd (PMul (PConst q_3) (PConst 3564220999)) (PConst r_3)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 44
(assert (eqmodP1 (PAdd (PConst x) (PConst r_3)) (PAdd (PMul (PConst q_2) (PConst 3564220999)) (PConst r_2)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 45
(assert (eqmodP1 (PMul (PConst y) (PConst r_2)) (PAdd (PMul (PConst q_1) (PConst 3564220999)) (PConst r_1)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 46
(assert (eqmodP1 (PAdd (PConst x) (PConst r_1)) (PAdd (PMul (PConst q_0) (PConst 3564220999)) (PConst r_0)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 47
(assert (let ((a!1 (PMul (PConst y) (PAdd (PConst x) (PMul (PConst z) (PConst x)))))) (not (eqmodP1 (PConst r_0) (PAdd (PConst x) a!1) (PConst 3564220999))))) ; poly 48
(check-sat)
(exit)
