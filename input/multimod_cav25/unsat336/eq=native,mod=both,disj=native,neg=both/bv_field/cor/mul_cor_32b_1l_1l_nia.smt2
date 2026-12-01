; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/cor/mul_cor_32b_1l_1l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 4/4/4/4 disj 0/0/0/0 neg 1/1/1/1 other 22/0/22/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic ALL)
(set-info :status unknown)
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
(declare-fun z_1 () Int)
(declare-fun mul_carry_s0_carry () Int)
(declare-fun z_0 () Int)
(declare-fun mul_carry_s0_out () Int)
(declare-fun mul_out0 () Int)
(declare-fun y_0 () Int)
(declare-fun x_0 () Int)
; native part
(assert (>= z_1 0)) ; native 0
(assert (< z_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= mul_carry_s0_carry 0)) ; native 2
(assert (< mul_carry_s0_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= z_0 0)) ; native 4
(assert (< z_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= mul_carry_s0_out 0)) ; native 6
(assert (< mul_carry_s0_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= mul_out0 0)) ; native 8
(assert (< mul_out0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= y_0 0)) ; native 10
(assert (< y_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= x_0 0)) ; native 12
(assert (< x_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (< x_0 4294967296)) ; native 14
(assert (>= x_0 0)) ; native 15
(assert (< y_0 4294967296)) ; native 16
(assert (>= y_0 0)) ; native 17
(assert (= (mod (- mul_out0 (* x_0 y_0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 18
(assert (< mul_carry_s0_out 4294967296)) ; native 19
(assert (>= mul_carry_s0_out 0)) ; native 20
(assert (< mul_carry_s0_carry 4294967296)) ; native 21
(assert (>= mul_carry_s0_carry 0)) ; native 22
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry 4294967296) mul_carry_s0_out) (+ mul_out0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 23
(assert (= (mod (- mul_carry_s0_out z_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 24
(assert (= (mod (- mul_carry_s0_carry z_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 25
(assert (not (= (* x_0 y_0) (+ (* z_0 1) (* z_1 4294967296))))) ; native 26
; algebraic part
(assert (eqmodP1 (PConst mul_out0) (PMul (PConst x_0) (PConst y_0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 18
(assert (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry) (PConst 4294967296)) (PConst mul_carry_s0_out)) (PAdd (PConst mul_out0) (PConst 0)) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 23
(assert (eqmodP1 (PConst mul_carry_s0_out) (PConst z_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 24
(assert (eqmodP1 (PConst mul_carry_s0_carry) (PConst z_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 25
(assert (let ((a!1 (eqP (PMul (PConst x_0) (PConst y_0)) (PAdd (PMul (PConst z_0) (PConst 1)) (PMul (PConst z_1) (PConst 4294967296)))))) (not a!1))) ; poly 26
(check-sat)
(exit)
