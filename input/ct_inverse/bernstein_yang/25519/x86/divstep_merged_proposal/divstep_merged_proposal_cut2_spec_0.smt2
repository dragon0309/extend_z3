(set-info :smt-lib-version 2.0)
(set-logic ALL)
; variable declaration
(declare-const f0_0 (_ BitVec 64))
(declare-const g0_0 (_ BitVec 64))
(declare-const rdx_2 (_ BitVec 64))
(declare-const r9_3 (_ BitVec 64))
(declare-const rbx_4 (_ BitVec 64))
(declare-const r12_6 (_ BitVec 64))
(declare-const rax_3 (_ BitVec 64))
(declare-const M_1 (_ BitVec 64))
(declare-const M_0 (_ BitVec 64))
(declare-const r15_5 (_ BitVec 64))
; range precondition and program 
(assert true)

; algebraic precondition and program
(assert (and (and (and (and (eqmodP1 (PAdd (PMul (PConst (sbv_to_int r9_3)) (PConst (sbv_to_int f0_0))) (PMul (PConst (sbv_to_int rax_3)) (PConst (sbv_to_int g0_0)))) (PConst 0) (PConst (sbv_to_int M_1))) (eqmodP1 (PAdd (PMul (PConst (sbv_to_int rbx_4)) (PConst (sbv_to_int f0_0))) (PMul (PConst (sbv_to_int r12_6)) (PConst (sbv_to_int g0_0)))) (PConst 0) (PConst (sbv_to_int M_1)))) (eqmodP1 (PAdd (PMul (PConst (sbv_to_int r9_3)) (PConst (sbv_to_int f0_0))) (PMul (PConst (sbv_to_int rax_3)) (PConst (sbv_to_int g0_0)))) (PMul (PConst (sbv_to_int rdx_2)) (PConst (sbv_to_int M_1))) (PPow (PConst 2) 64))) (eqmodP1 (PAdd (PMul (PConst (sbv_to_int rbx_4)) (PConst (sbv_to_int f0_0))) (PMul (PConst (sbv_to_int r12_6)) (PConst (sbv_to_int g0_0)))) (PMul (PConst (sbv_to_int r15_5)) (PConst (sbv_to_int M_1))) (PPow (PConst 2) 64))) (eqP (PConst (sbv_to_int M_1)) (PMul (PConst (sbv_to_int M_0)) (PConst 2)))))

; postcondition
(assert (not (and true true)))
; check
(check-sat)
(exit)
