; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/sp_field/goldilocks_cor/cor_1var_3deg_3trm_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 36/0/36/0; selectors 0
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
(declare-fun q_1 () Int)
(declare-fun r_1 () Int)
(declare-fun x () Int)
(declare-fun q_2 () Int)
(declare-fun r_2 () Int)
(declare-fun q_3 () Int)
(declare-fun r_3 () Int)
; native part
(assert (<= 0 q_0)) ; native 0
(assert (< q_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 1
(assert (<= 0 q_0)) ; native 2
(assert (< q_0 3564220999)) ; native 3
(assert (<= 0 r_0)) ; native 4
(assert (< r_0 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 5
(assert (<= 0 r_0)) ; native 6
(assert (< r_0 3564220999)) ; native 7
(assert (<= 0 q_1)) ; native 8
(assert (< q_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 9
(assert (<= 0 q_1)) ; native 10
(assert (< q_1 3564220999)) ; native 11
(assert (<= 0 r_1)) ; native 12
(assert (< r_1 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 13
(assert (<= 0 r_1)) ; native 14
(assert (< r_1 3564220999)) ; native 15
(assert (<= 0 x)) ; native 16
(assert (< x 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 17
(assert (<= 0 x)) ; native 18
(assert (< x 3564220999)) ; native 19
(assert (<= 0 q_2)) ; native 20
(assert (< q_2 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 21
(assert (<= 0 q_2)) ; native 22
(assert (< q_2 3564220999)) ; native 23
(assert (<= 0 r_2)) ; native 24
(assert (< r_2 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 25
(assert (<= 0 r_2)) ; native 26
(assert (< r_2 3564220999)) ; native 27
(assert (let ((a!1 (mod (- (* x x) (+ (* q_2 3564220999) r_2)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 28
(assert (let ((a!1 (mod (- (+ x r_2) (+ (* q_1 3564220999) r_1)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 29
(assert (<= 0 q_3)) ; native 30
(assert (< q_3 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 31
(assert (<= 0 q_3)) ; native 32
(assert (< q_3 3564220999)) ; native 33
(assert (<= 0 r_3)) ; native 34
(assert (< r_3 43919445343830683577159856201368791907095106593946579252785688310981123143863)) ; native 35
(assert (<= 0 r_3)) ; native 36
(assert (< r_3 3564220999)) ; native 37
(assert (let ((a!1 (mod (- (* r_2 x) (+ (* q_3 3564220999) r_3)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 38
(assert (let ((a!1 (mod (- (+ r_1 r_3) (+ (* q_0 3564220999) r_0)) 43919445343830683577159856201368791907095106593946579252785688310981123143863))) (= a!1 0))) ; native 39
(assert (let ((a!1 (- r_0 (+ x (* x x) (* (* x x) x))))) (not (= (mod a!1 3564220999) 0)))) ; native 40
; algebraic part
(assert (eqmodP1 (PMul (PConst x) (PConst x)) (PAdd (PMul (PConst q_2) (PConst 3564220999)) (PConst r_2)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 28
(assert (eqmodP1 (PAdd (PConst x) (PConst r_2)) (PAdd (PMul (PConst q_1) (PConst 3564220999)) (PConst r_1)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 29
(assert (eqmodP1 (PMul (PConst r_2) (PConst x)) (PAdd (PMul (PConst q_3) (PConst 3564220999)) (PConst r_3)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 38
(assert (eqmodP1 (PAdd (PConst r_1) (PConst r_3)) (PAdd (PMul (PConst q_0) (PConst 3564220999)) (PConst r_0)) (PConst 43919445343830683577159856201368791907095106593946579252785688310981123143863))) ; poly 39
(assert (let ((a!1 (PAdd (PAdd (PConst x) (PMul (PConst x) (PConst x))) (PMul (PMul (PConst x) (PConst x)) (PConst x))))) (not (eqmodP1 (PConst r_0) a!1 (PConst 3564220999))))) ; poly 40
(check-sat)
(exit)
