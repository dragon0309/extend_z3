; smt2-translate --mode eq=native,mod=both,disj=native,neg=both (eq=native,mod=both,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/bv_field/det/naivemul_det_32b_1l_1l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 8/8/8/8 disj 0/0/0/0 neg 1/1/1/1 other 40/0/40/0; selectors 0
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
(declare-fun z_0_1 () Int)
(declare-fun z_0_0 () Int)
(declare-fun y_0_1 () Int)
(declare-fun y_0_0 () Int)
(declare-fun x_0_1 () Int)
(declare-fun x_0_0 () Int)
(declare-fun z_1_1 () Int)
(declare-fun mul_carry_s0_carry_1 () Int)
(declare-fun mul_carry_s0_out_1 () Int)
(declare-fun z_1_0 () Int)
(declare-fun mul_carry_s0_carry_0 () Int)
(declare-fun mul_carry_s0_out_0 () Int)
; native part
(assert (>= z_0_1 0)) ; native 0
(assert (< z_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= z_0_0 0)) ; native 2
(assert (< z_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= y_0_1 0)) ; native 4
(assert (< y_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= y_0_0 0)) ; native 6
(assert (< y_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= x_0_1 0)) ; native 8
(assert (< x_0_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= x_0_0 0)) ; native 10
(assert (< x_0_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= z_1_1 0)) ; native 12
(assert (< z_1_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= mul_carry_s0_carry_1 0)) ; native 14
(assert (< mul_carry_s0_carry_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= mul_carry_s0_out_1 0)) ; native 16
(assert (< mul_carry_s0_out_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= z_1_0 0)) ; native 18
(assert (< z_1_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= mul_carry_s0_carry_0 0)) ; native 20
(assert (< mul_carry_s0_carry_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= mul_carry_s0_out_0 0)) ; native 22
(assert (< mul_carry_s0_out_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (< x_0_0 4294967296)) ; native 24
(assert (>= x_0_0 0)) ; native 25
(assert (< y_0_0 4294967296)) ; native 26
(assert (>= y_0_0 0)) ; native 27
(assert (< mul_carry_s0_out_0 4294967296)) ; native 28
(assert (>= mul_carry_s0_out_0 0)) ; native 29
(assert (< mul_carry_s0_carry_0 4294967296)) ; native 30
(assert (>= mul_carry_s0_carry_0 0)) ; native 31
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_0 4294967296) mul_carry_s0_out_0) (+ 0 (* x_0_0 y_0_0) 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 32
(assert (= (mod (- mul_carry_s0_out_0 z_0_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 33
(assert (= (mod (- mul_carry_s0_carry_0 z_1_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 34
(assert (< x_0_1 4294967296)) ; native 35
(assert (>= x_0_1 0)) ; native 36
(assert (< y_0_1 4294967296)) ; native 37
(assert (>= y_0_1 0)) ; native 38
(assert (< mul_carry_s0_out_1 4294967296)) ; native 39
(assert (>= mul_carry_s0_out_1 0)) ; native 40
(assert (< mul_carry_s0_carry_1 4294967296)) ; native 41
(assert (>= mul_carry_s0_carry_1 0)) ; native 42
(assert (let ((a!1 (mod (- (+ (* mul_carry_s0_carry_1 4294967296) mul_carry_s0_out_1) (+ 0 (* x_0_1 y_0_1) 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 43
(assert (= (mod (- mul_carry_s0_out_1 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 44
(assert (= (mod (- mul_carry_s0_carry_1 z_1_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 45
(assert (= (mod (- x_0_0 x_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 46
(assert (= (mod (- y_0_0 y_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 47
(assert (not (= (mod (- z_0_0 z_0_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0))) ; native 48
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_0) (PConst y_0_0))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_0) (PConst 4294967296)) (PConst mul_carry_s0_out_0)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 32
(assert (eqmodP1 (PConst mul_carry_s0_out_0) (PConst z_0_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 33
(assert (eqmodP1 (PConst mul_carry_s0_carry_0) (PConst z_1_0) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 34
(assert (let ((a!1 (PAdd (PAdd (PConst 0) (PMul (PConst x_0_1) (PConst y_0_1))) (PConst 0)))) (eqmodP1 (PAdd (PMul (PConst mul_carry_s0_carry_1) (PConst 4294967296)) (PConst mul_carry_s0_out_1)) a!1 (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 43
(assert (eqmodP1 (PConst mul_carry_s0_out_1) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 44
(assert (eqmodP1 (PConst mul_carry_s0_carry_1) (PConst z_1_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 45
(assert (eqmodP1 (PConst x_0_0) (PConst x_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 46
(assert (eqmodP1 (PConst y_0_0) (PConst y_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617))) ; poly 47
(assert (not (eqmodP1 (PConst z_0_0) (PConst z_0_1) (PConst 21888242871839275222246405745257275088548364400416034343698204186575808495617)))) ; poly 48
(check-sat)
(exit)
