; smt2-translate --mode eq=both,mod=native,disj=native,neg=native (eq=both,mod=native,disj=native,neg=native)
; source: work/multimod_cav25/qf_nia/bv_field/cor/add_cor_32b_1l_4l_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 6/6/6/0 disj 0/0/0/0 neg 1/1/1/0 other 38/0/38/0; selectors 0
(set-info :smt-lib-version 2.6)
(set-logic QF_NIA)
(set-info :status unknown)
(declare-fun z_4 () Int)
(declare-fun z_3 () Int)
(declare-fun y_3 () Int)
(declare-fun z_2 () Int)
(declare-fun y_2 () Int)
(declare-fun z_1 () Int)
(declare-fun add_carry_s0_carry () Int)
(declare-fun y_1 () Int)
(declare-fun z_0 () Int)
(declare-fun add_carry_s0_out () Int)
(declare-fun y_0 () Int)
(declare-fun x_0 () Int)
; native part
(assert (>= z_4 0)) ; native 0
(assert (< z_4 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 1
(assert (>= z_3 0)) ; native 2
(assert (< z_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 3
(assert (>= y_3 0)) ; native 4
(assert (< y_3 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 5
(assert (>= z_2 0)) ; native 6
(assert (< z_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 7
(assert (>= y_2 0)) ; native 8
(assert (< y_2 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 9
(assert (>= z_1 0)) ; native 10
(assert (< z_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 11
(assert (>= add_carry_s0_carry 0)) ; native 12
(assert (< add_carry_s0_carry 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 13
(assert (>= y_1 0)) ; native 14
(assert (< y_1 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 15
(assert (>= z_0 0)) ; native 16
(assert (< z_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 17
(assert (>= add_carry_s0_out 0)) ; native 18
(assert (< add_carry_s0_out 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 19
(assert (>= y_0 0)) ; native 20
(assert (< y_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 21
(assert (>= x_0 0)) ; native 22
(assert (< x_0 21888242871839275222246405745257275088548364400416034343698204186575808495617)) ; native 23
(assert (< x_0 4294967296)) ; native 24
(assert (>= x_0 0)) ; native 25
(assert (< y_0 4294967296)) ; native 26
(assert (>= y_0 0)) ; native 27
(assert (< y_1 4294967296)) ; native 28
(assert (>= y_1 0)) ; native 29
(assert (< y_2 4294967296)) ; native 30
(assert (>= y_2 0)) ; native 31
(assert (< y_3 4294967296)) ; native 32
(assert (>= y_3 0)) ; native 33
(assert (< add_carry_s0_out 4294967296)) ; native 34
(assert (>= add_carry_s0_out 0)) ; native 35
(assert (< add_carry_s0_carry 2)) ; native 36
(assert (>= add_carry_s0_carry 0)) ; native 37
(assert (let ((a!1 (mod (- (+ (* add_carry_s0_carry 4294967296) add_carry_s0_out) (+ x_0 y_0 0)) 21888242871839275222246405745257275088548364400416034343698204186575808495617))) (= a!1 0))) ; native 38
(assert (= (mod (- add_carry_s0_out z_0) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 39
(assert (= (mod (- (+ 0 y_1 add_carry_s0_carry) z_1) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 40
(assert (= (mod (- (+ 0 y_2 0) z_2) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 41
(assert (= (mod (- (+ 0 y_3 0) z_3) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 42
(assert (= (mod (- 0 z_4) 21888242871839275222246405745257275088548364400416034343698204186575808495617) 0)) ; native 43
(assert (not (= (+ x_0 (* y_0 1) (* y_1 4294967296) (* y_2 18446744073709551616) (* y_3 79228162514264337593543950336)) (+ (* z_0 1) (* z_1 4294967296) (* z_2 18446744073709551616) (* z_3 79228162514264337593543950336) (* z_4 340282366920938463463374607431768211456))))) ; native 44
(check-sat)
(exit)
