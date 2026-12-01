; smt2-translate --mode eq=poly,mod=poly,disj=native,neg=both (eq=poly,mod=poly,disj=native,neg=both)
; source: work/multimod_cav25/qf_nia/montgomery/mp/mp_redc_256bitprime_32bitword_value_nia.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 235/235/0/235 mod 216/216/0/216 disj 0/0/0/0 neg 1/1/1/1 other 484/0/484/0; selectors 0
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
(declare-fun nia_r_0 () Int)
(declare-fun redc_t6_7 () Int)
(declare-fun redc_m7 () Int)
(declare-fun nia_q_0 () Int)
(declare-fun nia_r_1 () Int)
(declare-fun redc_t6_8 () Int)
(declare-fun nia_q_1 () Int)
(declare-fun nia_r_2 () Int)
(declare-fun redc_t6_9 () Int)
(declare-fun nia_q_2 () Int)
(declare-fun nia_r_3 () Int)
(declare-fun redc_t6_10 () Int)
(declare-fun nia_q_3 () Int)
(declare-fun nia_r_4 () Int)
(declare-fun redc_t6_11 () Int)
(declare-fun nia_q_4 () Int)
(declare-fun nia_r_5 () Int)
(declare-fun redc_t6_12 () Int)
(declare-fun nia_q_5 () Int)
(declare-fun nia_r_6 () Int)
(declare-fun redc_t6_13 () Int)
(declare-fun nia_q_6 () Int)
(declare-fun nia_r_7 () Int)
(declare-fun redc_t6_14 () Int)
(declare-fun nia_q_7 () Int)
(declare-fun nia_r_8 () Int)
(declare-fun redc_t6_15 () Int)
(declare-fun nia_q_8 () Int)
(declare-fun nia_r_9 () Int)
(declare-fun redc_t6_16 () Int)
(declare-fun nia_r_10 () Int)
(declare-fun nia_r_11 () Int)
(declare-fun nia_r_12 () Int)
(declare-fun nia_r_13 () Int)
(declare-fun nia_r_14 () Int)
(declare-fun nia_r_15 () Int)
(declare-fun nia_r_16 () Int)
(declare-fun nia_r_17 () Int)
(declare-fun nia_r_18 () Int)
(declare-fun nia_r_19 () Int)
(declare-fun nia_r_20 () Int)
(declare-fun redc_t5_6 () Int)
(declare-fun redc_m6 () Int)
(declare-fun nia_q_20 () Int)
(declare-fun nia_r_21 () Int)
(declare-fun redc_t5_7 () Int)
(declare-fun nia_q_21 () Int)
(declare-fun nia_r_22 () Int)
(declare-fun redc_t5_8 () Int)
(declare-fun nia_q_22 () Int)
(declare-fun nia_r_23 () Int)
(declare-fun redc_t5_9 () Int)
(declare-fun nia_q_23 () Int)
(declare-fun nia_r_24 () Int)
(declare-fun redc_t5_10 () Int)
(declare-fun nia_q_24 () Int)
(declare-fun nia_r_25 () Int)
(declare-fun redc_t5_11 () Int)
(declare-fun nia_q_25 () Int)
(declare-fun nia_r_26 () Int)
(declare-fun redc_t5_12 () Int)
(declare-fun nia_q_26 () Int)
(declare-fun nia_r_27 () Int)
(declare-fun redc_t5_13 () Int)
(declare-fun nia_q_27 () Int)
(declare-fun nia_r_28 () Int)
(declare-fun redc_t5_14 () Int)
(declare-fun nia_q_28 () Int)
(declare-fun nia_r_29 () Int)
(declare-fun redc_t5_15 () Int)
(declare-fun nia_q_29 () Int)
(declare-fun nia_r_30 () Int)
(declare-fun redc_t5_16 () Int)
(declare-fun nia_r_31 () Int)
(declare-fun nia_r_32 () Int)
(declare-fun nia_r_33 () Int)
(declare-fun nia_r_34 () Int)
(declare-fun nia_r_35 () Int)
(declare-fun nia_r_36 () Int)
(declare-fun nia_r_37 () Int)
(declare-fun nia_r_38 () Int)
(declare-fun nia_r_39 () Int)
(declare-fun nia_r_40 () Int)
(declare-fun nia_r_41 () Int)
(declare-fun nia_r_42 () Int)
(declare-fun redc_t4_5 () Int)
(declare-fun redc_m5 () Int)
(declare-fun nia_q_42 () Int)
(declare-fun nia_r_43 () Int)
(declare-fun redc_t4_6 () Int)
(declare-fun nia_q_43 () Int)
(declare-fun nia_r_44 () Int)
(declare-fun redc_t4_7 () Int)
(declare-fun nia_q_44 () Int)
(declare-fun nia_r_45 () Int)
(declare-fun redc_t4_8 () Int)
(declare-fun nia_q_45 () Int)
(declare-fun nia_r_46 () Int)
(declare-fun redc_t4_9 () Int)
(declare-fun nia_q_46 () Int)
(declare-fun nia_r_47 () Int)
(declare-fun redc_t4_10 () Int)
(declare-fun nia_q_47 () Int)
(declare-fun nia_r_48 () Int)
(declare-fun redc_t4_11 () Int)
(declare-fun nia_q_48 () Int)
(declare-fun nia_r_49 () Int)
(declare-fun redc_t4_12 () Int)
(declare-fun nia_q_49 () Int)
(declare-fun nia_r_50 () Int)
(declare-fun redc_t4_13 () Int)
(declare-fun nia_q_50 () Int)
(declare-fun nia_r_51 () Int)
(declare-fun redc_t4_14 () Int)
(declare-fun nia_q_51 () Int)
(declare-fun nia_r_52 () Int)
(declare-fun redc_t4_15 () Int)
(declare-fun nia_q_52 () Int)
(declare-fun nia_r_53 () Int)
(declare-fun redc_t4_16 () Int)
(declare-fun nia_r_54 () Int)
(declare-fun nia_r_55 () Int)
(declare-fun nia_r_56 () Int)
(declare-fun nia_r_57 () Int)
(declare-fun nia_r_58 () Int)
(declare-fun nia_r_59 () Int)
(declare-fun nia_r_60 () Int)
(declare-fun nia_r_61 () Int)
(declare-fun nia_r_62 () Int)
(declare-fun nia_r_63 () Int)
(declare-fun nia_r_64 () Int)
(declare-fun nia_r_65 () Int)
(declare-fun nia_r_66 () Int)
(declare-fun redc_t3_4 () Int)
(declare-fun redc_m4 () Int)
(declare-fun nia_q_66 () Int)
(declare-fun nia_r_67 () Int)
(declare-fun redc_t3_5 () Int)
(declare-fun nia_q_67 () Int)
(declare-fun nia_r_68 () Int)
(declare-fun redc_t3_6 () Int)
(declare-fun nia_q_68 () Int)
(declare-fun nia_r_69 () Int)
(declare-fun redc_t3_7 () Int)
(declare-fun nia_q_69 () Int)
(declare-fun nia_r_70 () Int)
(declare-fun redc_t3_8 () Int)
(declare-fun nia_q_70 () Int)
(declare-fun nia_r_71 () Int)
(declare-fun redc_t3_9 () Int)
(declare-fun nia_q_71 () Int)
(declare-fun nia_r_72 () Int)
(declare-fun redc_t3_10 () Int)
(declare-fun nia_q_72 () Int)
(declare-fun nia_r_73 () Int)
(declare-fun redc_t3_11 () Int)
(declare-fun nia_q_73 () Int)
(declare-fun nia_r_74 () Int)
(declare-fun redc_t3_12 () Int)
(declare-fun nia_q_74 () Int)
(declare-fun nia_r_75 () Int)
(declare-fun redc_t3_13 () Int)
(declare-fun nia_q_75 () Int)
(declare-fun nia_r_76 () Int)
(declare-fun redc_t3_14 () Int)
(declare-fun nia_q_76 () Int)
(declare-fun nia_r_77 () Int)
(declare-fun redc_t3_15 () Int)
(declare-fun nia_q_77 () Int)
(declare-fun nia_r_78 () Int)
(declare-fun redc_t3_16 () Int)
(declare-fun nia_r_79 () Int)
(declare-fun nia_r_80 () Int)
(declare-fun nia_r_81 () Int)
(declare-fun nia_r_82 () Int)
(declare-fun nia_r_83 () Int)
(declare-fun nia_r_84 () Int)
(declare-fun nia_r_85 () Int)
(declare-fun nia_r_86 () Int)
(declare-fun nia_r_87 () Int)
(declare-fun nia_r_88 () Int)
(declare-fun nia_r_89 () Int)
(declare-fun nia_r_90 () Int)
(declare-fun nia_r_91 () Int)
(declare-fun nia_r_92 () Int)
(declare-fun redc_t2_3 () Int)
(declare-fun redc_m3 () Int)
(declare-fun nia_q_92 () Int)
(declare-fun nia_r_93 () Int)
(declare-fun redc_t2_4 () Int)
(declare-fun nia_q_93 () Int)
(declare-fun nia_r_94 () Int)
(declare-fun redc_t2_5 () Int)
(declare-fun nia_q_94 () Int)
(declare-fun nia_r_95 () Int)
(declare-fun redc_t2_6 () Int)
(declare-fun nia_q_95 () Int)
(declare-fun nia_r_96 () Int)
(declare-fun redc_t2_7 () Int)
(declare-fun nia_q_96 () Int)
(declare-fun nia_r_97 () Int)
(declare-fun redc_t2_8 () Int)
(declare-fun nia_q_97 () Int)
(declare-fun nia_r_98 () Int)
(declare-fun redc_t2_9 () Int)
(declare-fun nia_q_98 () Int)
(declare-fun nia_r_99 () Int)
(declare-fun redc_t2_10 () Int)
(declare-fun nia_q_99 () Int)
(declare-fun nia_r_100 () Int)
(declare-fun redc_t2_11 () Int)
(declare-fun nia_q_100 () Int)
(declare-fun nia_r_101 () Int)
(declare-fun redc_t2_12 () Int)
(declare-fun nia_q_101 () Int)
(declare-fun nia_r_102 () Int)
(declare-fun redc_t2_13 () Int)
(declare-fun nia_q_102 () Int)
(declare-fun nia_r_103 () Int)
(declare-fun redc_t2_14 () Int)
(declare-fun nia_q_103 () Int)
(declare-fun nia_r_104 () Int)
(declare-fun redc_t2_15 () Int)
(declare-fun nia_q_104 () Int)
(declare-fun nia_r_105 () Int)
(declare-fun redc_t2_16 () Int)
(declare-fun nia_r_106 () Int)
(declare-fun nia_r_107 () Int)
(declare-fun nia_r_108 () Int)
(declare-fun nia_r_109 () Int)
(declare-fun nia_r_110 () Int)
(declare-fun nia_r_111 () Int)
(declare-fun nia_r_112 () Int)
(declare-fun nia_r_113 () Int)
(declare-fun nia_r_114 () Int)
(declare-fun nia_r_115 () Int)
(declare-fun nia_r_116 () Int)
(declare-fun nia_r_117 () Int)
(declare-fun nia_r_118 () Int)
(declare-fun nia_r_119 () Int)
(declare-fun nia_r_120 () Int)
(declare-fun redc_t1_2 () Int)
(declare-fun redc_m2 () Int)
(declare-fun nia_q_120 () Int)
(declare-fun nia_r_121 () Int)
(declare-fun redc_t1_3 () Int)
(declare-fun nia_q_121 () Int)
(declare-fun nia_r_122 () Int)
(declare-fun redc_t1_4 () Int)
(declare-fun nia_q_122 () Int)
(declare-fun nia_r_123 () Int)
(declare-fun redc_t1_5 () Int)
(declare-fun nia_q_123 () Int)
(declare-fun nia_r_124 () Int)
(declare-fun redc_t1_6 () Int)
(declare-fun nia_q_124 () Int)
(declare-fun nia_r_125 () Int)
(declare-fun redc_t1_7 () Int)
(declare-fun nia_q_125 () Int)
(declare-fun nia_r_126 () Int)
(declare-fun redc_t1_8 () Int)
(declare-fun nia_q_126 () Int)
(declare-fun nia_r_127 () Int)
(declare-fun redc_t1_9 () Int)
(declare-fun nia_q_127 () Int)
(declare-fun nia_r_128 () Int)
(declare-fun redc_t1_10 () Int)
(declare-fun nia_q_128 () Int)
(declare-fun nia_r_129 () Int)
(declare-fun redc_t1_11 () Int)
(declare-fun nia_q_129 () Int)
(declare-fun nia_r_130 () Int)
(declare-fun redc_t1_12 () Int)
(declare-fun nia_q_130 () Int)
(declare-fun nia_r_131 () Int)
(declare-fun redc_t1_13 () Int)
(declare-fun nia_q_131 () Int)
(declare-fun nia_r_132 () Int)
(declare-fun redc_t1_14 () Int)
(declare-fun nia_q_132 () Int)
(declare-fun nia_r_133 () Int)
(declare-fun redc_t1_15 () Int)
(declare-fun nia_q_133 () Int)
(declare-fun nia_r_134 () Int)
(declare-fun redc_t1_16 () Int)
(declare-fun nia_r_135 () Int)
(declare-fun nia_r_136 () Int)
(declare-fun nia_r_137 () Int)
(declare-fun nia_r_138 () Int)
(declare-fun nia_r_139 () Int)
(declare-fun nia_r_140 () Int)
(declare-fun nia_r_141 () Int)
(declare-fun nia_r_142 () Int)
(declare-fun nia_r_143 () Int)
(declare-fun nia_r_144 () Int)
(declare-fun nia_r_145 () Int)
(declare-fun nia_r_146 () Int)
(declare-fun nia_r_147 () Int)
(declare-fun nia_r_148 () Int)
(declare-fun nia_r_149 () Int)
(declare-fun nia_r_150 () Int)
(declare-fun redc_t0_1 () Int)
(declare-fun redc_m1 () Int)
(declare-fun nia_q_150 () Int)
(declare-fun nia_r_151 () Int)
(declare-fun redc_t0_2 () Int)
(declare-fun nia_q_151 () Int)
(declare-fun nia_r_152 () Int)
(declare-fun redc_t0_3 () Int)
(declare-fun nia_q_152 () Int)
(declare-fun nia_r_153 () Int)
(declare-fun redc_t0_4 () Int)
(declare-fun nia_q_153 () Int)
(declare-fun nia_r_154 () Int)
(declare-fun redc_t0_5 () Int)
(declare-fun nia_q_154 () Int)
(declare-fun nia_r_155 () Int)
(declare-fun redc_t0_6 () Int)
(declare-fun nia_q_155 () Int)
(declare-fun nia_r_156 () Int)
(declare-fun redc_t0_7 () Int)
(declare-fun nia_q_156 () Int)
(declare-fun nia_r_157 () Int)
(declare-fun redc_t0_8 () Int)
(declare-fun nia_q_157 () Int)
(declare-fun nia_r_158 () Int)
(declare-fun redc_t0_9 () Int)
(declare-fun nia_q_158 () Int)
(declare-fun nia_r_159 () Int)
(declare-fun redc_t0_10 () Int)
(declare-fun nia_q_159 () Int)
(declare-fun nia_r_160 () Int)
(declare-fun redc_t0_11 () Int)
(declare-fun nia_q_160 () Int)
(declare-fun nia_r_161 () Int)
(declare-fun redc_t0_12 () Int)
(declare-fun nia_q_161 () Int)
(declare-fun nia_r_162 () Int)
(declare-fun redc_t0_13 () Int)
(declare-fun nia_q_162 () Int)
(declare-fun nia_r_163 () Int)
(declare-fun redc_t0_14 () Int)
(declare-fun nia_q_163 () Int)
(declare-fun nia_r_164 () Int)
(declare-fun redc_t0_15 () Int)
(declare-fun nia_q_164 () Int)
(declare-fun nia_r_165 () Int)
(declare-fun redc_t0_16 () Int)
(declare-fun nia_r_166 () Int)
(declare-fun nia_r_167 () Int)
(declare-fun nia_r_168 () Int)
(declare-fun nia_r_169 () Int)
(declare-fun nia_r_170 () Int)
(declare-fun nia_r_171 () Int)
(declare-fun nia_r_172 () Int)
(declare-fun nia_r_173 () Int)
(declare-fun nia_r_174 () Int)
(declare-fun nia_r_175 () Int)
(declare-fun nia_r_176 () Int)
(declare-fun nia_r_177 () Int)
(declare-fun nia_r_178 () Int)
(declare-fun nia_r_179 () Int)
(declare-fun nia_r_180 () Int)
(declare-fun nia_r_181 () Int)
(declare-fun nia_r_182 () Int)
(declare-fun in0 () Int)
(declare-fun redc_m0 () Int)
(declare-fun nia_q_182 () Int)
(declare-fun nia_r_183 () Int)
(declare-fun in1 () Int)
(declare-fun nia_q_183 () Int)
(declare-fun nia_r_184 () Int)
(declare-fun in2 () Int)
(declare-fun nia_q_184 () Int)
(declare-fun nia_r_185 () Int)
(declare-fun in3 () Int)
(declare-fun nia_q_185 () Int)
(declare-fun nia_r_186 () Int)
(declare-fun in4 () Int)
(declare-fun nia_q_186 () Int)
(declare-fun nia_r_187 () Int)
(declare-fun in5 () Int)
(declare-fun nia_q_187 () Int)
(declare-fun nia_r_188 () Int)
(declare-fun in6 () Int)
(declare-fun nia_q_188 () Int)
(declare-fun nia_r_189 () Int)
(declare-fun in7 () Int)
(declare-fun nia_q_189 () Int)
(declare-fun nia_r_190 () Int)
(declare-fun in8 () Int)
(declare-fun nia_q_190 () Int)
(declare-fun nia_r_191 () Int)
(declare-fun in9 () Int)
(declare-fun nia_q_191 () Int)
(declare-fun nia_r_192 () Int)
(declare-fun in10 () Int)
(declare-fun nia_q_192 () Int)
(declare-fun nia_r_193 () Int)
(declare-fun in11 () Int)
(declare-fun nia_q_193 () Int)
(declare-fun nia_r_194 () Int)
(declare-fun in12 () Int)
(declare-fun nia_q_194 () Int)
(declare-fun nia_r_195 () Int)
(declare-fun in13 () Int)
(declare-fun nia_q_195 () Int)
(declare-fun nia_r_196 () Int)
(declare-fun in14 () Int)
(declare-fun nia_q_196 () Int)
(declare-fun nia_r_197 () Int)
(declare-fun in15 () Int)
(declare-fun nia_q_197 () Int)
(declare-fun nia_r_198 () Int)
(declare-fun nia_r_199 () Int)
(declare-fun nia_r_200 () Int)
(declare-fun nia_r_201 () Int)
(declare-fun nia_r_202 () Int)
(declare-fun nia_r_203 () Int)
(declare-fun nia_r_204 () Int)
(declare-fun nia_r_205 () Int)
(declare-fun nia_r_206 () Int)
(declare-fun nia_r_207 () Int)
(declare-fun nia_r_208 () Int)
(declare-fun nia_r_209 () Int)
(declare-fun nia_r_210 () Int)
(declare-fun nia_r_211 () Int)
(declare-fun nia_r_212 () Int)
(declare-fun nia_r_213 () Int)
(declare-fun nia_r_214 () Int)
(declare-fun nia_r_215 () Int)
(declare-fun redc_t0_0 () Int)
(declare-fun redc_t1_1 () Int)
(declare-fun redc_t2_2 () Int)
(declare-fun redc_t3_3 () Int)
(declare-fun redc_t4_4 () Int)
(declare-fun redc_t5_5 () Int)
(declare-fun redc_t6_6 () Int)
(declare-fun redc_t7_7 () Int)
(declare-fun redc_t7_8 () Int)
(declare-fun redc_t7_9 () Int)
(declare-fun redc_t7_10 () Int)
(declare-fun redc_t7_11 () Int)
(declare-fun redc_t7_12 () Int)
(declare-fun redc_t7_13 () Int)
(declare-fun redc_t7_14 () Int)
(declare-fun redc_t7_15 () Int)
(declare-fun redc_t7_16 () Int)
(declare-fun redc_s0 () Int)
(declare-fun redc_s1 () Int)
(declare-fun redc_s2 () Int)
(declare-fun redc_s3 () Int)
(declare-fun redc_s4 () Int)
(declare-fun redc_s5 () Int)
(declare-fun redc_s6 () Int)
(declare-fun redc_s7 () Int)
(declare-fun redc_s8 () Int)
(declare-fun redc_subn_subfull () Int)
(declare-fun redc_subn_intodigits_digit0 () Int)
(declare-fun redc_subn_intodigits_digit1 () Int)
(declare-fun redc_subn_intodigits_digit2 () Int)
(declare-fun redc_subn_intodigits_digit3 () Int)
(declare-fun redc_subn_intodigits_digit4 () Int)
(declare-fun redc_subn_intodigits_digit5 () Int)
(declare-fun redc_subn_intodigits_digit6 () Int)
(declare-fun redc_subn_intodigits_digit7 () Int)
(declare-fun redc_subn_intodigits_digit8 () Int)
(declare-fun out0 () Int)
(declare-fun out1 () Int)
(declare-fun out2 () Int)
(declare-fun out3 () Int)
(declare-fun out4 () Int)
(declare-fun out5 () Int)
(declare-fun out6 () Int)
(declare-fun out7 () Int)
; native part
(assert (>= nia_r_0 0)) ; native 0
(assert (< nia_r_0 4294967296)) ; native 1
(assert (>= nia_r_1 0)) ; native 4
(assert (< nia_r_1 4294967296)) ; native 5
(assert (>= nia_r_2 0)) ; native 8
(assert (< nia_r_2 4294967296)) ; native 9
(assert (>= nia_r_3 0)) ; native 12
(assert (< nia_r_3 4294967296)) ; native 13
(assert (>= nia_r_4 0)) ; native 16
(assert (< nia_r_4 4294967296)) ; native 17
(assert (>= nia_r_5 0)) ; native 20
(assert (< nia_r_5 4294967296)) ; native 21
(assert (>= nia_r_6 0)) ; native 24
(assert (< nia_r_6 4294967296)) ; native 25
(assert (>= nia_r_7 0)) ; native 28
(assert (< nia_r_7 4294967296)) ; native 29
(assert (>= nia_r_8 0)) ; native 32
(assert (< nia_r_8 4294967296)) ; native 33
(assert (>= nia_r_9 0)) ; native 36
(assert (< nia_r_9 4294967296)) ; native 37
(assert (>= nia_r_10 0)) ; native 39
(assert (< nia_r_10 4294967296)) ; native 40
(assert (>= nia_r_11 0)) ; native 42
(assert (< nia_r_11 4294967296)) ; native 43
(assert (>= nia_r_12 0)) ; native 45
(assert (< nia_r_12 4294967296)) ; native 46
(assert (>= nia_r_13 0)) ; native 48
(assert (< nia_r_13 4294967296)) ; native 49
(assert (>= nia_r_14 0)) ; native 51
(assert (< nia_r_14 4294967296)) ; native 52
(assert (>= nia_r_15 0)) ; native 54
(assert (< nia_r_15 4294967296)) ; native 55
(assert (>= nia_r_16 0)) ; native 57
(assert (< nia_r_16 4294967296)) ; native 58
(assert (>= nia_r_17 0)) ; native 60
(assert (< nia_r_17 4294967296)) ; native 61
(assert (>= nia_r_18 0)) ; native 63
(assert (< nia_r_18 4294967296)) ; native 64
(assert (>= nia_r_19 0)) ; native 66
(assert (< nia_r_19 4294967296)) ; native 67
(assert (>= nia_r_20 0)) ; native 69
(assert (< nia_r_20 4294967296)) ; native 70
(assert (>= nia_r_21 0)) ; native 73
(assert (< nia_r_21 4294967296)) ; native 74
(assert (>= nia_r_22 0)) ; native 77
(assert (< nia_r_22 4294967296)) ; native 78
(assert (>= nia_r_23 0)) ; native 81
(assert (< nia_r_23 4294967296)) ; native 82
(assert (>= nia_r_24 0)) ; native 85
(assert (< nia_r_24 4294967296)) ; native 86
(assert (>= nia_r_25 0)) ; native 89
(assert (< nia_r_25 4294967296)) ; native 90
(assert (>= nia_r_26 0)) ; native 93
(assert (< nia_r_26 4294967296)) ; native 94
(assert (>= nia_r_27 0)) ; native 97
(assert (< nia_r_27 4294967296)) ; native 98
(assert (>= nia_r_28 0)) ; native 101
(assert (< nia_r_28 4294967296)) ; native 102
(assert (>= nia_r_29 0)) ; native 105
(assert (< nia_r_29 4294967296)) ; native 106
(assert (>= nia_r_30 0)) ; native 109
(assert (< nia_r_30 4294967296)) ; native 110
(assert (>= nia_r_31 0)) ; native 112
(assert (< nia_r_31 4294967296)) ; native 113
(assert (>= nia_r_32 0)) ; native 115
(assert (< nia_r_32 4294967296)) ; native 116
(assert (>= nia_r_33 0)) ; native 118
(assert (< nia_r_33 4294967296)) ; native 119
(assert (>= nia_r_34 0)) ; native 121
(assert (< nia_r_34 4294967296)) ; native 122
(assert (>= nia_r_35 0)) ; native 124
(assert (< nia_r_35 4294967296)) ; native 125
(assert (>= nia_r_36 0)) ; native 127
(assert (< nia_r_36 4294967296)) ; native 128
(assert (>= nia_r_37 0)) ; native 130
(assert (< nia_r_37 4294967296)) ; native 131
(assert (>= nia_r_38 0)) ; native 133
(assert (< nia_r_38 4294967296)) ; native 134
(assert (>= nia_r_39 0)) ; native 136
(assert (< nia_r_39 4294967296)) ; native 137
(assert (>= nia_r_40 0)) ; native 139
(assert (< nia_r_40 4294967296)) ; native 140
(assert (>= nia_r_41 0)) ; native 142
(assert (< nia_r_41 4294967296)) ; native 143
(assert (>= nia_r_42 0)) ; native 145
(assert (< nia_r_42 4294967296)) ; native 146
(assert (>= nia_r_43 0)) ; native 149
(assert (< nia_r_43 4294967296)) ; native 150
(assert (>= nia_r_44 0)) ; native 153
(assert (< nia_r_44 4294967296)) ; native 154
(assert (>= nia_r_45 0)) ; native 157
(assert (< nia_r_45 4294967296)) ; native 158
(assert (>= nia_r_46 0)) ; native 161
(assert (< nia_r_46 4294967296)) ; native 162
(assert (>= nia_r_47 0)) ; native 165
(assert (< nia_r_47 4294967296)) ; native 166
(assert (>= nia_r_48 0)) ; native 169
(assert (< nia_r_48 4294967296)) ; native 170
(assert (>= nia_r_49 0)) ; native 173
(assert (< nia_r_49 4294967296)) ; native 174
(assert (>= nia_r_50 0)) ; native 177
(assert (< nia_r_50 4294967296)) ; native 178
(assert (>= nia_r_51 0)) ; native 181
(assert (< nia_r_51 4294967296)) ; native 182
(assert (>= nia_r_52 0)) ; native 185
(assert (< nia_r_52 4294967296)) ; native 186
(assert (>= nia_r_53 0)) ; native 189
(assert (< nia_r_53 4294967296)) ; native 190
(assert (>= nia_r_54 0)) ; native 192
(assert (< nia_r_54 4294967296)) ; native 193
(assert (>= nia_r_55 0)) ; native 195
(assert (< nia_r_55 4294967296)) ; native 196
(assert (>= nia_r_56 0)) ; native 198
(assert (< nia_r_56 4294967296)) ; native 199
(assert (>= nia_r_57 0)) ; native 201
(assert (< nia_r_57 4294967296)) ; native 202
(assert (>= nia_r_58 0)) ; native 204
(assert (< nia_r_58 4294967296)) ; native 205
(assert (>= nia_r_59 0)) ; native 207
(assert (< nia_r_59 4294967296)) ; native 208
(assert (>= nia_r_60 0)) ; native 210
(assert (< nia_r_60 4294967296)) ; native 211
(assert (>= nia_r_61 0)) ; native 213
(assert (< nia_r_61 4294967296)) ; native 214
(assert (>= nia_r_62 0)) ; native 216
(assert (< nia_r_62 4294967296)) ; native 217
(assert (>= nia_r_63 0)) ; native 219
(assert (< nia_r_63 4294967296)) ; native 220
(assert (>= nia_r_64 0)) ; native 222
(assert (< nia_r_64 4294967296)) ; native 223
(assert (>= nia_r_65 0)) ; native 225
(assert (< nia_r_65 4294967296)) ; native 226
(assert (>= nia_r_66 0)) ; native 228
(assert (< nia_r_66 4294967296)) ; native 229
(assert (>= nia_r_67 0)) ; native 232
(assert (< nia_r_67 4294967296)) ; native 233
(assert (>= nia_r_68 0)) ; native 236
(assert (< nia_r_68 4294967296)) ; native 237
(assert (>= nia_r_69 0)) ; native 240
(assert (< nia_r_69 4294967296)) ; native 241
(assert (>= nia_r_70 0)) ; native 244
(assert (< nia_r_70 4294967296)) ; native 245
(assert (>= nia_r_71 0)) ; native 248
(assert (< nia_r_71 4294967296)) ; native 249
(assert (>= nia_r_72 0)) ; native 252
(assert (< nia_r_72 4294967296)) ; native 253
(assert (>= nia_r_73 0)) ; native 256
(assert (< nia_r_73 4294967296)) ; native 257
(assert (>= nia_r_74 0)) ; native 260
(assert (< nia_r_74 4294967296)) ; native 261
(assert (>= nia_r_75 0)) ; native 264
(assert (< nia_r_75 4294967296)) ; native 265
(assert (>= nia_r_76 0)) ; native 268
(assert (< nia_r_76 4294967296)) ; native 269
(assert (>= nia_r_77 0)) ; native 272
(assert (< nia_r_77 4294967296)) ; native 273
(assert (>= nia_r_78 0)) ; native 276
(assert (< nia_r_78 4294967296)) ; native 277
(assert (>= nia_r_79 0)) ; native 279
(assert (< nia_r_79 4294967296)) ; native 280
(assert (>= nia_r_80 0)) ; native 282
(assert (< nia_r_80 4294967296)) ; native 283
(assert (>= nia_r_81 0)) ; native 285
(assert (< nia_r_81 4294967296)) ; native 286
(assert (>= nia_r_82 0)) ; native 288
(assert (< nia_r_82 4294967296)) ; native 289
(assert (>= nia_r_83 0)) ; native 291
(assert (< nia_r_83 4294967296)) ; native 292
(assert (>= nia_r_84 0)) ; native 294
(assert (< nia_r_84 4294967296)) ; native 295
(assert (>= nia_r_85 0)) ; native 297
(assert (< nia_r_85 4294967296)) ; native 298
(assert (>= nia_r_86 0)) ; native 300
(assert (< nia_r_86 4294967296)) ; native 301
(assert (>= nia_r_87 0)) ; native 303
(assert (< nia_r_87 4294967296)) ; native 304
(assert (>= nia_r_88 0)) ; native 306
(assert (< nia_r_88 4294967296)) ; native 307
(assert (>= nia_r_89 0)) ; native 309
(assert (< nia_r_89 4294967296)) ; native 310
(assert (>= nia_r_90 0)) ; native 312
(assert (< nia_r_90 4294967296)) ; native 313
(assert (>= nia_r_91 0)) ; native 315
(assert (< nia_r_91 4294967296)) ; native 316
(assert (>= nia_r_92 0)) ; native 318
(assert (< nia_r_92 4294967296)) ; native 319
(assert (>= nia_r_93 0)) ; native 322
(assert (< nia_r_93 4294967296)) ; native 323
(assert (>= nia_r_94 0)) ; native 326
(assert (< nia_r_94 4294967296)) ; native 327
(assert (>= nia_r_95 0)) ; native 330
(assert (< nia_r_95 4294967296)) ; native 331
(assert (>= nia_r_96 0)) ; native 334
(assert (< nia_r_96 4294967296)) ; native 335
(assert (>= nia_r_97 0)) ; native 338
(assert (< nia_r_97 4294967296)) ; native 339
(assert (>= nia_r_98 0)) ; native 342
(assert (< nia_r_98 4294967296)) ; native 343
(assert (>= nia_r_99 0)) ; native 346
(assert (< nia_r_99 4294967296)) ; native 347
(assert (>= nia_r_100 0)) ; native 350
(assert (< nia_r_100 4294967296)) ; native 351
(assert (>= nia_r_101 0)) ; native 354
(assert (< nia_r_101 4294967296)) ; native 355
(assert (>= nia_r_102 0)) ; native 358
(assert (< nia_r_102 4294967296)) ; native 359
(assert (>= nia_r_103 0)) ; native 362
(assert (< nia_r_103 4294967296)) ; native 363
(assert (>= nia_r_104 0)) ; native 366
(assert (< nia_r_104 4294967296)) ; native 367
(assert (>= nia_r_105 0)) ; native 370
(assert (< nia_r_105 4294967296)) ; native 371
(assert (>= nia_r_106 0)) ; native 373
(assert (< nia_r_106 4294967296)) ; native 374
(assert (>= nia_r_107 0)) ; native 376
(assert (< nia_r_107 4294967296)) ; native 377
(assert (>= nia_r_108 0)) ; native 379
(assert (< nia_r_108 4294967296)) ; native 380
(assert (>= nia_r_109 0)) ; native 382
(assert (< nia_r_109 4294967296)) ; native 383
(assert (>= nia_r_110 0)) ; native 385
(assert (< nia_r_110 4294967296)) ; native 386
(assert (>= nia_r_111 0)) ; native 388
(assert (< nia_r_111 4294967296)) ; native 389
(assert (>= nia_r_112 0)) ; native 391
(assert (< nia_r_112 4294967296)) ; native 392
(assert (>= nia_r_113 0)) ; native 394
(assert (< nia_r_113 4294967296)) ; native 395
(assert (>= nia_r_114 0)) ; native 397
(assert (< nia_r_114 4294967296)) ; native 398
(assert (>= nia_r_115 0)) ; native 400
(assert (< nia_r_115 4294967296)) ; native 401
(assert (>= nia_r_116 0)) ; native 403
(assert (< nia_r_116 4294967296)) ; native 404
(assert (>= nia_r_117 0)) ; native 406
(assert (< nia_r_117 4294967296)) ; native 407
(assert (>= nia_r_118 0)) ; native 409
(assert (< nia_r_118 4294967296)) ; native 410
(assert (>= nia_r_119 0)) ; native 412
(assert (< nia_r_119 4294967296)) ; native 413
(assert (>= nia_r_120 0)) ; native 415
(assert (< nia_r_120 4294967296)) ; native 416
(assert (>= nia_r_121 0)) ; native 419
(assert (< nia_r_121 4294967296)) ; native 420
(assert (>= nia_r_122 0)) ; native 423
(assert (< nia_r_122 4294967296)) ; native 424
(assert (>= nia_r_123 0)) ; native 427
(assert (< nia_r_123 4294967296)) ; native 428
(assert (>= nia_r_124 0)) ; native 431
(assert (< nia_r_124 4294967296)) ; native 432
(assert (>= nia_r_125 0)) ; native 435
(assert (< nia_r_125 4294967296)) ; native 436
(assert (>= nia_r_126 0)) ; native 439
(assert (< nia_r_126 4294967296)) ; native 440
(assert (>= nia_r_127 0)) ; native 443
(assert (< nia_r_127 4294967296)) ; native 444
(assert (>= nia_r_128 0)) ; native 447
(assert (< nia_r_128 4294967296)) ; native 448
(assert (>= nia_r_129 0)) ; native 451
(assert (< nia_r_129 4294967296)) ; native 452
(assert (>= nia_r_130 0)) ; native 455
(assert (< nia_r_130 4294967296)) ; native 456
(assert (>= nia_r_131 0)) ; native 459
(assert (< nia_r_131 4294967296)) ; native 460
(assert (>= nia_r_132 0)) ; native 463
(assert (< nia_r_132 4294967296)) ; native 464
(assert (>= nia_r_133 0)) ; native 467
(assert (< nia_r_133 4294967296)) ; native 468
(assert (>= nia_r_134 0)) ; native 471
(assert (< nia_r_134 4294967296)) ; native 472
(assert (>= nia_r_135 0)) ; native 474
(assert (< nia_r_135 4294967296)) ; native 475
(assert (>= nia_r_136 0)) ; native 477
(assert (< nia_r_136 4294967296)) ; native 478
(assert (>= nia_r_137 0)) ; native 480
(assert (< nia_r_137 4294967296)) ; native 481
(assert (>= nia_r_138 0)) ; native 483
(assert (< nia_r_138 4294967296)) ; native 484
(assert (>= nia_r_139 0)) ; native 486
(assert (< nia_r_139 4294967296)) ; native 487
(assert (>= nia_r_140 0)) ; native 489
(assert (< nia_r_140 4294967296)) ; native 490
(assert (>= nia_r_141 0)) ; native 492
(assert (< nia_r_141 4294967296)) ; native 493
(assert (>= nia_r_142 0)) ; native 495
(assert (< nia_r_142 4294967296)) ; native 496
(assert (>= nia_r_143 0)) ; native 498
(assert (< nia_r_143 4294967296)) ; native 499
(assert (>= nia_r_144 0)) ; native 501
(assert (< nia_r_144 4294967296)) ; native 502
(assert (>= nia_r_145 0)) ; native 504
(assert (< nia_r_145 4294967296)) ; native 505
(assert (>= nia_r_146 0)) ; native 507
(assert (< nia_r_146 4294967296)) ; native 508
(assert (>= nia_r_147 0)) ; native 510
(assert (< nia_r_147 4294967296)) ; native 511
(assert (>= nia_r_148 0)) ; native 513
(assert (< nia_r_148 4294967296)) ; native 514
(assert (>= nia_r_149 0)) ; native 516
(assert (< nia_r_149 4294967296)) ; native 517
(assert (>= nia_r_150 0)) ; native 519
(assert (< nia_r_150 4294967296)) ; native 520
(assert (>= nia_r_151 0)) ; native 523
(assert (< nia_r_151 4294967296)) ; native 524
(assert (>= nia_r_152 0)) ; native 527
(assert (< nia_r_152 4294967296)) ; native 528
(assert (>= nia_r_153 0)) ; native 531
(assert (< nia_r_153 4294967296)) ; native 532
(assert (>= nia_r_154 0)) ; native 535
(assert (< nia_r_154 4294967296)) ; native 536
(assert (>= nia_r_155 0)) ; native 539
(assert (< nia_r_155 4294967296)) ; native 540
(assert (>= nia_r_156 0)) ; native 543
(assert (< nia_r_156 4294967296)) ; native 544
(assert (>= nia_r_157 0)) ; native 547
(assert (< nia_r_157 4294967296)) ; native 548
(assert (>= nia_r_158 0)) ; native 551
(assert (< nia_r_158 4294967296)) ; native 552
(assert (>= nia_r_159 0)) ; native 555
(assert (< nia_r_159 4294967296)) ; native 556
(assert (>= nia_r_160 0)) ; native 559
(assert (< nia_r_160 4294967296)) ; native 560
(assert (>= nia_r_161 0)) ; native 563
(assert (< nia_r_161 4294967296)) ; native 564
(assert (>= nia_r_162 0)) ; native 567
(assert (< nia_r_162 4294967296)) ; native 568
(assert (>= nia_r_163 0)) ; native 571
(assert (< nia_r_163 4294967296)) ; native 572
(assert (>= nia_r_164 0)) ; native 575
(assert (< nia_r_164 4294967296)) ; native 576
(assert (>= nia_r_165 0)) ; native 579
(assert (< nia_r_165 4294967296)) ; native 580
(assert (>= nia_r_166 0)) ; native 582
(assert (< nia_r_166 4294967296)) ; native 583
(assert (>= nia_r_167 0)) ; native 585
(assert (< nia_r_167 4294967296)) ; native 586
(assert (>= nia_r_168 0)) ; native 588
(assert (< nia_r_168 4294967296)) ; native 589
(assert (>= nia_r_169 0)) ; native 591
(assert (< nia_r_169 4294967296)) ; native 592
(assert (>= nia_r_170 0)) ; native 594
(assert (< nia_r_170 4294967296)) ; native 595
(assert (>= nia_r_171 0)) ; native 597
(assert (< nia_r_171 4294967296)) ; native 598
(assert (>= nia_r_172 0)) ; native 600
(assert (< nia_r_172 4294967296)) ; native 601
(assert (>= nia_r_173 0)) ; native 603
(assert (< nia_r_173 4294967296)) ; native 604
(assert (>= nia_r_174 0)) ; native 606
(assert (< nia_r_174 4294967296)) ; native 607
(assert (>= nia_r_175 0)) ; native 609
(assert (< nia_r_175 4294967296)) ; native 610
(assert (>= nia_r_176 0)) ; native 612
(assert (< nia_r_176 4294967296)) ; native 613
(assert (>= nia_r_177 0)) ; native 615
(assert (< nia_r_177 4294967296)) ; native 616
(assert (>= nia_r_178 0)) ; native 618
(assert (< nia_r_178 4294967296)) ; native 619
(assert (>= nia_r_179 0)) ; native 621
(assert (< nia_r_179 4294967296)) ; native 622
(assert (>= nia_r_180 0)) ; native 624
(assert (< nia_r_180 4294967296)) ; native 625
(assert (>= nia_r_181 0)) ; native 627
(assert (< nia_r_181 4294967296)) ; native 628
(assert (>= nia_r_182 0)) ; native 630
(assert (< nia_r_182 4294967296)) ; native 631
(assert (>= nia_r_183 0)) ; native 634
(assert (< nia_r_183 4294967296)) ; native 635
(assert (>= nia_r_184 0)) ; native 638
(assert (< nia_r_184 4294967296)) ; native 639
(assert (>= nia_r_185 0)) ; native 642
(assert (< nia_r_185 4294967296)) ; native 643
(assert (>= nia_r_186 0)) ; native 646
(assert (< nia_r_186 4294967296)) ; native 647
(assert (>= nia_r_187 0)) ; native 650
(assert (< nia_r_187 4294967296)) ; native 651
(assert (>= nia_r_188 0)) ; native 654
(assert (< nia_r_188 4294967296)) ; native 655
(assert (>= nia_r_189 0)) ; native 658
(assert (< nia_r_189 4294967296)) ; native 659
(assert (>= nia_r_190 0)) ; native 662
(assert (< nia_r_190 4294967296)) ; native 663
(assert (>= nia_r_191 0)) ; native 666
(assert (< nia_r_191 4294967296)) ; native 667
(assert (>= nia_r_192 0)) ; native 670
(assert (< nia_r_192 4294967296)) ; native 671
(assert (>= nia_r_193 0)) ; native 674
(assert (< nia_r_193 4294967296)) ; native 675
(assert (>= nia_r_194 0)) ; native 678
(assert (< nia_r_194 4294967296)) ; native 679
(assert (>= nia_r_195 0)) ; native 682
(assert (< nia_r_195 4294967296)) ; native 683
(assert (>= nia_r_196 0)) ; native 686
(assert (< nia_r_196 4294967296)) ; native 687
(assert (>= nia_r_197 0)) ; native 690
(assert (< nia_r_197 4294967296)) ; native 691
(assert (>= nia_r_198 0)) ; native 694
(assert (< nia_r_198 4294967296)) ; native 695
(assert (>= nia_r_199 0)) ; native 697
(assert (< nia_r_199 4294967296)) ; native 698
(assert (>= nia_r_200 0)) ; native 700
(assert (< nia_r_200 4294967296)) ; native 701
(assert (>= nia_r_201 0)) ; native 703
(assert (< nia_r_201 4294967296)) ; native 704
(assert (>= nia_r_202 0)) ; native 706
(assert (< nia_r_202 4294967296)) ; native 707
(assert (>= nia_r_203 0)) ; native 709
(assert (< nia_r_203 4294967296)) ; native 710
(assert (>= nia_r_204 0)) ; native 712
(assert (< nia_r_204 4294967296)) ; native 713
(assert (>= nia_r_205 0)) ; native 715
(assert (< nia_r_205 4294967296)) ; native 716
(assert (>= nia_r_206 0)) ; native 718
(assert (< nia_r_206 4294967296)) ; native 719
(assert (>= nia_r_207 0)) ; native 721
(assert (< nia_r_207 4294967296)) ; native 722
(assert (>= nia_r_208 0)) ; native 724
(assert (< nia_r_208 4294967296)) ; native 725
(assert (>= nia_r_209 0)) ; native 727
(assert (< nia_r_209 4294967296)) ; native 728
(assert (>= nia_r_210 0)) ; native 730
(assert (< nia_r_210 4294967296)) ; native 731
(assert (>= nia_r_211 0)) ; native 733
(assert (< nia_r_211 4294967296)) ; native 734
(assert (>= nia_r_212 0)) ; native 736
(assert (< nia_r_212 4294967296)) ; native 737
(assert (>= nia_r_213 0)) ; native 739
(assert (< nia_r_213 4294967296)) ; native 740
(assert (>= nia_r_214 0)) ; native 742
(assert (< nia_r_214 4294967296)) ; native 743
(assert (>= nia_r_215 0)) ; native 745
(assert (< nia_r_215 4294967296)) ; native 746
(assert (let ((a!1 (* 4294967296 (+ in14 (* 4294967296 (+ in15 0)))))) (let ((a!2 (* 4294967296 (+ in12 (* 4294967296 (+ in13 a!1)))))) (let ((a!3 (* 4294967296 (+ in10 (* 4294967296 (+ in11 a!2)))))) (let ((a!4 (* 4294967296 (+ in8 (* 4294967296 (+ in9 a!3)))))) (let ((a!5 (* 4294967296 (+ in6 (* 4294967296 (+ in7 a!4)))))) (let ((a!6 (* 4294967296 (+ in4 (* 4294967296 (+ in5 a!5)))))) (let ((a!7 (* 4294967296 (+ in2 (* 4294967296 (+ in3 a!6)))))) (>= (+ in0 (* 4294967296 (+ in1 a!7))) 0))))))))) ; native 748
(assert (let ((a!1 (* 4294967296 (+ in14 (* 4294967296 (+ in15 0)))))) (let ((a!2 (* 4294967296 (+ in12 (* 4294967296 (+ in13 a!1)))))) (let ((a!3 (* 4294967296 (+ in10 (* 4294967296 (+ in11 a!2)))))) (let ((a!4 (* 4294967296 (+ in8 (* 4294967296 (+ in9 a!3)))))) (let ((a!5 (* 4294967296 (+ in6 (* 4294967296 (+ in7 a!4)))))) (let ((a!6 (* 4294967296 (+ in4 (* 4294967296 (+ in5 a!5)))))) (let ((a!7 (* 4294967296 (+ in2 (* 4294967296 (+ in3 a!6)))))) (< (+ in0 (* 4294967296 (+ in1 a!7))) 12132475713943181063005460615046154684474821533903389709813681932889231199713399347579407329848054318174751340082023192467410455093574730132941466339639296))))))))) ; native 749
(assert (>= in0 0)) ; native 750
(assert (< in0 4294967296)) ; native 751
(assert (>= in1 0)) ; native 752
(assert (< in1 4294967296)) ; native 753
(assert (>= in2 0)) ; native 754
(assert (< in2 4294967296)) ; native 755
(assert (>= in3 0)) ; native 756
(assert (< in3 4294967296)) ; native 757
(assert (>= in4 0)) ; native 758
(assert (< in4 4294967296)) ; native 759
(assert (>= in5 0)) ; native 760
(assert (< in5 4294967296)) ; native 761
(assert (>= in6 0)) ; native 762
(assert (< in6 4294967296)) ; native 763
(assert (>= in7 0)) ; native 764
(assert (< in7 4294967296)) ; native 765
(assert (>= in8 0)) ; native 766
(assert (< in8 4294967296)) ; native 767
(assert (>= in9 0)) ; native 768
(assert (< in9 4294967296)) ; native 769
(assert (>= in10 0)) ; native 770
(assert (< in10 4294967296)) ; native 771
(assert (>= in11 0)) ; native 772
(assert (< in11 4294967296)) ; native 773
(assert (>= in12 0)) ; native 774
(assert (< in12 4294967296)) ; native 775
(assert (>= in13 0)) ; native 776
(assert (< in13 4294967296)) ; native 777
(assert (>= in14 0)) ; native 778
(assert (< in14 4294967296)) ; native 779
(assert (>= in15 0)) ; native 780
(assert (< in15 4294967296)) ; native 781
(assert (>= redc_subn_intodigits_digit0 0)) ; native 908
(assert (< redc_subn_intodigits_digit0 4294967296)) ; native 909
(assert (>= redc_subn_intodigits_digit1 0)) ; native 910
(assert (< redc_subn_intodigits_digit1 4294967296)) ; native 911
(assert (>= redc_subn_intodigits_digit2 0)) ; native 912
(assert (< redc_subn_intodigits_digit2 4294967296)) ; native 913
(assert (>= redc_subn_intodigits_digit3 0)) ; native 914
(assert (< redc_subn_intodigits_digit3 4294967296)) ; native 915
(assert (>= redc_subn_intodigits_digit4 0)) ; native 916
(assert (< redc_subn_intodigits_digit4 4294967296)) ; native 917
(assert (>= redc_subn_intodigits_digit5 0)) ; native 918
(assert (< redc_subn_intodigits_digit5 4294967296)) ; native 919
(assert (>= redc_subn_intodigits_digit6 0)) ; native 920
(assert (< redc_subn_intodigits_digit6 4294967296)) ; native 921
(assert (>= redc_subn_intodigits_digit7 0)) ; native 922
(assert (< redc_subn_intodigits_digit7 4294967296)) ; native 923
(assert (>= redc_subn_intodigits_digit8 0)) ; native 924
(assert (< redc_subn_intodigits_digit8 4294967296)) ; native 925
(assert (let ((a!1 (* 4294967296 (+ out6 (* 4294967296 (+ out7 0))))) (a!4 (* 4294967296 (+ in14 (* 4294967296 (+ in15 0)))))) (let ((a!2 (* 4294967296 (+ out4 (* 4294967296 (+ out5 a!1))))) (a!5 (* 4294967296 (+ in12 (* 4294967296 (+ in13 a!4)))))) (let ((a!3 (* 4294967296 (+ out2 (* 4294967296 (+ out3 a!2))))) (a!6 (* 4294967296 (+ in10 (* 4294967296 (+ in11 a!5)))))) (let ((a!7 (* 4294967296 (+ in8 (* 4294967296 (+ in9 a!6)))))) (let ((a!8 (* 4294967296 (+ in6 (* 4294967296 (+ in7 a!7)))))) (let ((a!9 (* 4294967296 (+ in4 (* 4294967296 (+ in5 a!8)))))) (let ((a!10 (* 4294967296 (+ in2 (* 4294967296 (+ in3 a!9)))))) (let ((a!11 (* (+ in0 (* 4294967296 (+ in1 a!10))) 83234269598773950106014588724403805476263708192231729699013207990468273687512))) (let ((a!12 (- (+ out0 (* 4294967296 (+ out1 a!3))) a!11))) (not (= (mod a!12 104778105256203122476811608356217768784378415327527922373614250378319798225011) 0)))))))))))) ; native 935
; algebraic part
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_7) (PMul (PConst redc_m7) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_0) (PConst 4294967296)))) ; poly 2
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_7) (PMul (PConst redc_m7) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_0)) (PMul (PConst nia_q_0) (PConst 4294967296))))) ; poly 3
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_8) (PMul (PConst redc_m7) (PConst 3108624439))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_1) (PConst 4294967296)))) ; poly 6
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_8) (PMul (PConst redc_m7) (PConst 3108624439))) (PConst nia_q_0)))) (eqP (PSub a!1 (PConst nia_r_1)) (PMul (PConst nia_q_1) (PConst 4294967296))))) ; poly 7
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_9) (PMul (PConst redc_m7) (PConst 475034255))) (PConst nia_q_1)))) (eqmodP1 a!1 (PConst nia_r_2) (PConst 4294967296)))) ; poly 10
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_9) (PMul (PConst redc_m7) (PConst 475034255))) (PConst nia_q_1)))) (eqP (PSub a!1 (PConst nia_r_2)) (PMul (PConst nia_q_2) (PConst 4294967296))))) ; poly 11
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_10) (PMul (PConst redc_m7) (PConst 3560099295))) (PConst nia_q_2)))) (eqmodP1 a!1 (PConst nia_r_3) (PConst 4294967296)))) ; poly 14
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_10) (PMul (PConst redc_m7) (PConst 3560099295))) (PConst nia_q_2)))) (eqP (PSub a!1 (PConst nia_r_3)) (PMul (PConst nia_q_3) (PConst 4294967296))))) ; poly 15
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_11) (PMul (PConst redc_m7) (PConst 2881686544))) (PConst nia_q_3)))) (eqmodP1 a!1 (PConst nia_r_4) (PConst 4294967296)))) ; poly 18
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_11) (PMul (PConst redc_m7) (PConst 2881686544))) (PConst nia_q_3)))) (eqP (PSub a!1 (PConst nia_r_4)) (PMul (PConst nia_q_4) (PConst 4294967296))))) ; poly 19
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_12) (PMul (PConst redc_m7) (PConst 2021496643))) (PConst nia_q_4)))) (eqmodP1 a!1 (PConst nia_r_5) (PConst 4294967296)))) ; poly 22
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_12) (PMul (PConst redc_m7) (PConst 2021496643))) (PConst nia_q_4)))) (eqP (PSub a!1 (PConst nia_r_5)) (PMul (PConst nia_q_5) (PConst 4294967296))))) ; poly 23
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_13) (PMul (PConst redc_m7) (PConst 3164646057))) (PConst nia_q_5)))) (eqmodP1 a!1 (PConst nia_r_6) (PConst 4294967296)))) ; poly 26
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_13) (PMul (PConst redc_m7) (PConst 3164646057))) (PConst nia_q_5)))) (eqP (PSub a!1 (PConst nia_r_6)) (PMul (PConst nia_q_6) (PConst 4294967296))))) ; poly 27
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_14) (PMul (PConst redc_m7) (PConst 3886435924))) (PConst nia_q_6)))) (eqmodP1 a!1 (PConst nia_r_7) (PConst 4294967296)))) ; poly 30
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_14) (PMul (PConst redc_m7) (PConst 3886435924))) (PConst nia_q_6)))) (eqP (PSub a!1 (PConst nia_r_7)) (PMul (PConst nia_q_7) (PConst 4294967296))))) ; poly 31
(assert (eqmodP1 (PAdd (PConst redc_t6_15) (PConst nia_q_7)) (PConst nia_r_8) (PConst 4294967296))) ; poly 34
(assert (eqP (PSub (PAdd (PConst redc_t6_15) (PConst nia_q_7)) (PConst nia_r_8)) (PMul (PConst nia_q_8) (PConst 4294967296)))) ; poly 35
(assert (eqmodP1 (PAdd (PConst redc_t6_16) (PConst nia_q_8)) (PConst nia_r_9) (PConst 4294967296))) ; poly 38
(assert (eqmodP1 (PAdd (PConst redc_t6_15) (PConst nia_q_7)) (PConst nia_r_10) (PConst 4294967296))) ; poly 41
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_14) (PMul (PConst redc_m7) (PConst 3886435924))) (PConst nia_q_6)))) (eqmodP1 a!1 (PConst nia_r_11) (PConst 4294967296)))) ; poly 44
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_13) (PMul (PConst redc_m7) (PConst 3164646057))) (PConst nia_q_5)))) (eqmodP1 a!1 (PConst nia_r_12) (PConst 4294967296)))) ; poly 47
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_12) (PMul (PConst redc_m7) (PConst 2021496643))) (PConst nia_q_4)))) (eqmodP1 a!1 (PConst nia_r_13) (PConst 4294967296)))) ; poly 50
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_11) (PMul (PConst redc_m7) (PConst 2881686544))) (PConst nia_q_3)))) (eqmodP1 a!1 (PConst nia_r_14) (PConst 4294967296)))) ; poly 53
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_10) (PMul (PConst redc_m7) (PConst 3560099295))) (PConst nia_q_2)))) (eqmodP1 a!1 (PConst nia_r_15) (PConst 4294967296)))) ; poly 56
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_9) (PMul (PConst redc_m7) (PConst 475034255))) (PConst nia_q_1)))) (eqmodP1 a!1 (PConst nia_r_16) (PConst 4294967296)))) ; poly 59
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_8) (PMul (PConst redc_m7) (PConst 3108624439))) (PConst nia_q_0)))) (eqmodP1 a!1 (PConst nia_r_17) (PConst 4294967296)))) ; poly 62
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t6_7) (PMul (PConst redc_m7) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_18) (PConst 4294967296)))) ; poly 65
(assert (eqmodP1 (PMul (PConst redc_t6_7) (PConst 3497550661)) (PConst nia_r_19) (PConst 4294967296))) ; poly 68
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_6) (PMul (PConst redc_m6) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_20) (PConst 4294967296)))) ; poly 71
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_6) (PMul (PConst redc_m6) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_20)) (PMul (PConst nia_q_20) (PConst 4294967296))))) ; poly 72
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_7) (PMul (PConst redc_m6) (PConst 3108624439))) (PConst nia_q_20)))) (eqmodP1 a!1 (PConst nia_r_21) (PConst 4294967296)))) ; poly 75
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_7) (PMul (PConst redc_m6) (PConst 3108624439))) (PConst nia_q_20)))) (eqP (PSub a!1 (PConst nia_r_21)) (PMul (PConst nia_q_21) (PConst 4294967296))))) ; poly 76
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_8) (PMul (PConst redc_m6) (PConst 475034255))) (PConst nia_q_21)))) (eqmodP1 a!1 (PConst nia_r_22) (PConst 4294967296)))) ; poly 79
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_8) (PMul (PConst redc_m6) (PConst 475034255))) (PConst nia_q_21)))) (eqP (PSub a!1 (PConst nia_r_22)) (PMul (PConst nia_q_22) (PConst 4294967296))))) ; poly 80
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_9) (PMul (PConst redc_m6) (PConst 3560099295))) (PConst nia_q_22)))) (eqmodP1 a!1 (PConst nia_r_23) (PConst 4294967296)))) ; poly 83
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_9) (PMul (PConst redc_m6) (PConst 3560099295))) (PConst nia_q_22)))) (eqP (PSub a!1 (PConst nia_r_23)) (PMul (PConst nia_q_23) (PConst 4294967296))))) ; poly 84
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_10) (PMul (PConst redc_m6) (PConst 2881686544))) (PConst nia_q_23)))) (eqmodP1 a!1 (PConst nia_r_24) (PConst 4294967296)))) ; poly 87
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_10) (PMul (PConst redc_m6) (PConst 2881686544))) (PConst nia_q_23)))) (eqP (PSub a!1 (PConst nia_r_24)) (PMul (PConst nia_q_24) (PConst 4294967296))))) ; poly 88
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_11) (PMul (PConst redc_m6) (PConst 2021496643))) (PConst nia_q_24)))) (eqmodP1 a!1 (PConst nia_r_25) (PConst 4294967296)))) ; poly 91
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_11) (PMul (PConst redc_m6) (PConst 2021496643))) (PConst nia_q_24)))) (eqP (PSub a!1 (PConst nia_r_25)) (PMul (PConst nia_q_25) (PConst 4294967296))))) ; poly 92
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_12) (PMul (PConst redc_m6) (PConst 3164646057))) (PConst nia_q_25)))) (eqmodP1 a!1 (PConst nia_r_26) (PConst 4294967296)))) ; poly 95
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_12) (PMul (PConst redc_m6) (PConst 3164646057))) (PConst nia_q_25)))) (eqP (PSub a!1 (PConst nia_r_26)) (PMul (PConst nia_q_26) (PConst 4294967296))))) ; poly 96
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_13) (PMul (PConst redc_m6) (PConst 3886435924))) (PConst nia_q_26)))) (eqmodP1 a!1 (PConst nia_r_27) (PConst 4294967296)))) ; poly 99
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_13) (PMul (PConst redc_m6) (PConst 3886435924))) (PConst nia_q_26)))) (eqP (PSub a!1 (PConst nia_r_27)) (PMul (PConst nia_q_27) (PConst 4294967296))))) ; poly 100
(assert (eqmodP1 (PAdd (PConst redc_t5_14) (PConst nia_q_27)) (PConst nia_r_28) (PConst 4294967296))) ; poly 103
(assert (eqP (PSub (PAdd (PConst redc_t5_14) (PConst nia_q_27)) (PConst nia_r_28)) (PMul (PConst nia_q_28) (PConst 4294967296)))) ; poly 104
(assert (eqmodP1 (PAdd (PConst redc_t5_15) (PConst nia_q_28)) (PConst nia_r_29) (PConst 4294967296))) ; poly 107
(assert (eqP (PSub (PAdd (PConst redc_t5_15) (PConst nia_q_28)) (PConst nia_r_29)) (PMul (PConst nia_q_29) (PConst 4294967296)))) ; poly 108
(assert (eqmodP1 (PAdd (PConst redc_t5_16) (PConst nia_q_29)) (PConst nia_r_30) (PConst 4294967296))) ; poly 111
(assert (eqmodP1 (PAdd (PConst redc_t5_15) (PConst nia_q_28)) (PConst nia_r_31) (PConst 4294967296))) ; poly 114
(assert (eqmodP1 (PAdd (PConst redc_t5_14) (PConst nia_q_27)) (PConst nia_r_32) (PConst 4294967296))) ; poly 117
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_13) (PMul (PConst redc_m6) (PConst 3886435924))) (PConst nia_q_26)))) (eqmodP1 a!1 (PConst nia_r_33) (PConst 4294967296)))) ; poly 120
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_12) (PMul (PConst redc_m6) (PConst 3164646057))) (PConst nia_q_25)))) (eqmodP1 a!1 (PConst nia_r_34) (PConst 4294967296)))) ; poly 123
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_11) (PMul (PConst redc_m6) (PConst 2021496643))) (PConst nia_q_24)))) (eqmodP1 a!1 (PConst nia_r_35) (PConst 4294967296)))) ; poly 126
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_10) (PMul (PConst redc_m6) (PConst 2881686544))) (PConst nia_q_23)))) (eqmodP1 a!1 (PConst nia_r_36) (PConst 4294967296)))) ; poly 129
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_9) (PMul (PConst redc_m6) (PConst 3560099295))) (PConst nia_q_22)))) (eqmodP1 a!1 (PConst nia_r_37) (PConst 4294967296)))) ; poly 132
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_8) (PMul (PConst redc_m6) (PConst 475034255))) (PConst nia_q_21)))) (eqmodP1 a!1 (PConst nia_r_38) (PConst 4294967296)))) ; poly 135
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_7) (PMul (PConst redc_m6) (PConst 3108624439))) (PConst nia_q_20)))) (eqmodP1 a!1 (PConst nia_r_39) (PConst 4294967296)))) ; poly 138
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t5_6) (PMul (PConst redc_m6) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_40) (PConst 4294967296)))) ; poly 141
(assert (eqmodP1 (PMul (PConst redc_t5_6) (PConst 3497550661)) (PConst nia_r_41) (PConst 4294967296))) ; poly 144
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_5) (PMul (PConst redc_m5) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_42) (PConst 4294967296)))) ; poly 147
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_5) (PMul (PConst redc_m5) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_42)) (PMul (PConst nia_q_42) (PConst 4294967296))))) ; poly 148
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_6) (PMul (PConst redc_m5) (PConst 3108624439))) (PConst nia_q_42)))) (eqmodP1 a!1 (PConst nia_r_43) (PConst 4294967296)))) ; poly 151
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_6) (PMul (PConst redc_m5) (PConst 3108624439))) (PConst nia_q_42)))) (eqP (PSub a!1 (PConst nia_r_43)) (PMul (PConst nia_q_43) (PConst 4294967296))))) ; poly 152
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_7) (PMul (PConst redc_m5) (PConst 475034255))) (PConst nia_q_43)))) (eqmodP1 a!1 (PConst nia_r_44) (PConst 4294967296)))) ; poly 155
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_7) (PMul (PConst redc_m5) (PConst 475034255))) (PConst nia_q_43)))) (eqP (PSub a!1 (PConst nia_r_44)) (PMul (PConst nia_q_44) (PConst 4294967296))))) ; poly 156
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_8) (PMul (PConst redc_m5) (PConst 3560099295))) (PConst nia_q_44)))) (eqmodP1 a!1 (PConst nia_r_45) (PConst 4294967296)))) ; poly 159
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_8) (PMul (PConst redc_m5) (PConst 3560099295))) (PConst nia_q_44)))) (eqP (PSub a!1 (PConst nia_r_45)) (PMul (PConst nia_q_45) (PConst 4294967296))))) ; poly 160
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_9) (PMul (PConst redc_m5) (PConst 2881686544))) (PConst nia_q_45)))) (eqmodP1 a!1 (PConst nia_r_46) (PConst 4294967296)))) ; poly 163
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_9) (PMul (PConst redc_m5) (PConst 2881686544))) (PConst nia_q_45)))) (eqP (PSub a!1 (PConst nia_r_46)) (PMul (PConst nia_q_46) (PConst 4294967296))))) ; poly 164
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_10) (PMul (PConst redc_m5) (PConst 2021496643))) (PConst nia_q_46)))) (eqmodP1 a!1 (PConst nia_r_47) (PConst 4294967296)))) ; poly 167
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_10) (PMul (PConst redc_m5) (PConst 2021496643))) (PConst nia_q_46)))) (eqP (PSub a!1 (PConst nia_r_47)) (PMul (PConst nia_q_47) (PConst 4294967296))))) ; poly 168
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_11) (PMul (PConst redc_m5) (PConst 3164646057))) (PConst nia_q_47)))) (eqmodP1 a!1 (PConst nia_r_48) (PConst 4294967296)))) ; poly 171
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_11) (PMul (PConst redc_m5) (PConst 3164646057))) (PConst nia_q_47)))) (eqP (PSub a!1 (PConst nia_r_48)) (PMul (PConst nia_q_48) (PConst 4294967296))))) ; poly 172
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_12) (PMul (PConst redc_m5) (PConst 3886435924))) (PConst nia_q_48)))) (eqmodP1 a!1 (PConst nia_r_49) (PConst 4294967296)))) ; poly 175
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_12) (PMul (PConst redc_m5) (PConst 3886435924))) (PConst nia_q_48)))) (eqP (PSub a!1 (PConst nia_r_49)) (PMul (PConst nia_q_49) (PConst 4294967296))))) ; poly 176
(assert (eqmodP1 (PAdd (PConst redc_t4_13) (PConst nia_q_49)) (PConst nia_r_50) (PConst 4294967296))) ; poly 179
(assert (eqP (PSub (PAdd (PConst redc_t4_13) (PConst nia_q_49)) (PConst nia_r_50)) (PMul (PConst nia_q_50) (PConst 4294967296)))) ; poly 180
(assert (eqmodP1 (PAdd (PConst redc_t4_14) (PConst nia_q_50)) (PConst nia_r_51) (PConst 4294967296))) ; poly 183
(assert (eqP (PSub (PAdd (PConst redc_t4_14) (PConst nia_q_50)) (PConst nia_r_51)) (PMul (PConst nia_q_51) (PConst 4294967296)))) ; poly 184
(assert (eqmodP1 (PAdd (PConst redc_t4_15) (PConst nia_q_51)) (PConst nia_r_52) (PConst 4294967296))) ; poly 187
(assert (eqP (PSub (PAdd (PConst redc_t4_15) (PConst nia_q_51)) (PConst nia_r_52)) (PMul (PConst nia_q_52) (PConst 4294967296)))) ; poly 188
(assert (eqmodP1 (PAdd (PConst redc_t4_16) (PConst nia_q_52)) (PConst nia_r_53) (PConst 4294967296))) ; poly 191
(assert (eqmodP1 (PAdd (PConst redc_t4_15) (PConst nia_q_51)) (PConst nia_r_54) (PConst 4294967296))) ; poly 194
(assert (eqmodP1 (PAdd (PConst redc_t4_14) (PConst nia_q_50)) (PConst nia_r_55) (PConst 4294967296))) ; poly 197
(assert (eqmodP1 (PAdd (PConst redc_t4_13) (PConst nia_q_49)) (PConst nia_r_56) (PConst 4294967296))) ; poly 200
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_12) (PMul (PConst redc_m5) (PConst 3886435924))) (PConst nia_q_48)))) (eqmodP1 a!1 (PConst nia_r_57) (PConst 4294967296)))) ; poly 203
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_11) (PMul (PConst redc_m5) (PConst 3164646057))) (PConst nia_q_47)))) (eqmodP1 a!1 (PConst nia_r_58) (PConst 4294967296)))) ; poly 206
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_10) (PMul (PConst redc_m5) (PConst 2021496643))) (PConst nia_q_46)))) (eqmodP1 a!1 (PConst nia_r_59) (PConst 4294967296)))) ; poly 209
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_9) (PMul (PConst redc_m5) (PConst 2881686544))) (PConst nia_q_45)))) (eqmodP1 a!1 (PConst nia_r_60) (PConst 4294967296)))) ; poly 212
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_8) (PMul (PConst redc_m5) (PConst 3560099295))) (PConst nia_q_44)))) (eqmodP1 a!1 (PConst nia_r_61) (PConst 4294967296)))) ; poly 215
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_7) (PMul (PConst redc_m5) (PConst 475034255))) (PConst nia_q_43)))) (eqmodP1 a!1 (PConst nia_r_62) (PConst 4294967296)))) ; poly 218
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_6) (PMul (PConst redc_m5) (PConst 3108624439))) (PConst nia_q_42)))) (eqmodP1 a!1 (PConst nia_r_63) (PConst 4294967296)))) ; poly 221
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t4_5) (PMul (PConst redc_m5) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_64) (PConst 4294967296)))) ; poly 224
(assert (eqmodP1 (PMul (PConst redc_t4_5) (PConst 3497550661)) (PConst nia_r_65) (PConst 4294967296))) ; poly 227
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_4) (PMul (PConst redc_m4) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_66) (PConst 4294967296)))) ; poly 230
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_4) (PMul (PConst redc_m4) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_66)) (PMul (PConst nia_q_66) (PConst 4294967296))))) ; poly 231
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_5) (PMul (PConst redc_m4) (PConst 3108624439))) (PConst nia_q_66)))) (eqmodP1 a!1 (PConst nia_r_67) (PConst 4294967296)))) ; poly 234
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_5) (PMul (PConst redc_m4) (PConst 3108624439))) (PConst nia_q_66)))) (eqP (PSub a!1 (PConst nia_r_67)) (PMul (PConst nia_q_67) (PConst 4294967296))))) ; poly 235
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_6) (PMul (PConst redc_m4) (PConst 475034255))) (PConst nia_q_67)))) (eqmodP1 a!1 (PConst nia_r_68) (PConst 4294967296)))) ; poly 238
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_6) (PMul (PConst redc_m4) (PConst 475034255))) (PConst nia_q_67)))) (eqP (PSub a!1 (PConst nia_r_68)) (PMul (PConst nia_q_68) (PConst 4294967296))))) ; poly 239
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_7) (PMul (PConst redc_m4) (PConst 3560099295))) (PConst nia_q_68)))) (eqmodP1 a!1 (PConst nia_r_69) (PConst 4294967296)))) ; poly 242
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_7) (PMul (PConst redc_m4) (PConst 3560099295))) (PConst nia_q_68)))) (eqP (PSub a!1 (PConst nia_r_69)) (PMul (PConst nia_q_69) (PConst 4294967296))))) ; poly 243
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_8) (PMul (PConst redc_m4) (PConst 2881686544))) (PConst nia_q_69)))) (eqmodP1 a!1 (PConst nia_r_70) (PConst 4294967296)))) ; poly 246
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_8) (PMul (PConst redc_m4) (PConst 2881686544))) (PConst nia_q_69)))) (eqP (PSub a!1 (PConst nia_r_70)) (PMul (PConst nia_q_70) (PConst 4294967296))))) ; poly 247
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_9) (PMul (PConst redc_m4) (PConst 2021496643))) (PConst nia_q_70)))) (eqmodP1 a!1 (PConst nia_r_71) (PConst 4294967296)))) ; poly 250
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_9) (PMul (PConst redc_m4) (PConst 2021496643))) (PConst nia_q_70)))) (eqP (PSub a!1 (PConst nia_r_71)) (PMul (PConst nia_q_71) (PConst 4294967296))))) ; poly 251
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_10) (PMul (PConst redc_m4) (PConst 3164646057))) (PConst nia_q_71)))) (eqmodP1 a!1 (PConst nia_r_72) (PConst 4294967296)))) ; poly 254
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_10) (PMul (PConst redc_m4) (PConst 3164646057))) (PConst nia_q_71)))) (eqP (PSub a!1 (PConst nia_r_72)) (PMul (PConst nia_q_72) (PConst 4294967296))))) ; poly 255
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_11) (PMul (PConst redc_m4) (PConst 3886435924))) (PConst nia_q_72)))) (eqmodP1 a!1 (PConst nia_r_73) (PConst 4294967296)))) ; poly 258
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_11) (PMul (PConst redc_m4) (PConst 3886435924))) (PConst nia_q_72)))) (eqP (PSub a!1 (PConst nia_r_73)) (PMul (PConst nia_q_73) (PConst 4294967296))))) ; poly 259
(assert (eqmodP1 (PAdd (PConst redc_t3_12) (PConst nia_q_73)) (PConst nia_r_74) (PConst 4294967296))) ; poly 262
(assert (eqP (PSub (PAdd (PConst redc_t3_12) (PConst nia_q_73)) (PConst nia_r_74)) (PMul (PConst nia_q_74) (PConst 4294967296)))) ; poly 263
(assert (eqmodP1 (PAdd (PConst redc_t3_13) (PConst nia_q_74)) (PConst nia_r_75) (PConst 4294967296))) ; poly 266
(assert (eqP (PSub (PAdd (PConst redc_t3_13) (PConst nia_q_74)) (PConst nia_r_75)) (PMul (PConst nia_q_75) (PConst 4294967296)))) ; poly 267
(assert (eqmodP1 (PAdd (PConst redc_t3_14) (PConst nia_q_75)) (PConst nia_r_76) (PConst 4294967296))) ; poly 270
(assert (eqP (PSub (PAdd (PConst redc_t3_14) (PConst nia_q_75)) (PConst nia_r_76)) (PMul (PConst nia_q_76) (PConst 4294967296)))) ; poly 271
(assert (eqmodP1 (PAdd (PConst redc_t3_15) (PConst nia_q_76)) (PConst nia_r_77) (PConst 4294967296))) ; poly 274
(assert (eqP (PSub (PAdd (PConst redc_t3_15) (PConst nia_q_76)) (PConst nia_r_77)) (PMul (PConst nia_q_77) (PConst 4294967296)))) ; poly 275
(assert (eqmodP1 (PAdd (PConst redc_t3_16) (PConst nia_q_77)) (PConst nia_r_78) (PConst 4294967296))) ; poly 278
(assert (eqmodP1 (PAdd (PConst redc_t3_15) (PConst nia_q_76)) (PConst nia_r_79) (PConst 4294967296))) ; poly 281
(assert (eqmodP1 (PAdd (PConst redc_t3_14) (PConst nia_q_75)) (PConst nia_r_80) (PConst 4294967296))) ; poly 284
(assert (eqmodP1 (PAdd (PConst redc_t3_13) (PConst nia_q_74)) (PConst nia_r_81) (PConst 4294967296))) ; poly 287
(assert (eqmodP1 (PAdd (PConst redc_t3_12) (PConst nia_q_73)) (PConst nia_r_82) (PConst 4294967296))) ; poly 290
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_11) (PMul (PConst redc_m4) (PConst 3886435924))) (PConst nia_q_72)))) (eqmodP1 a!1 (PConst nia_r_83) (PConst 4294967296)))) ; poly 293
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_10) (PMul (PConst redc_m4) (PConst 3164646057))) (PConst nia_q_71)))) (eqmodP1 a!1 (PConst nia_r_84) (PConst 4294967296)))) ; poly 296
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_9) (PMul (PConst redc_m4) (PConst 2021496643))) (PConst nia_q_70)))) (eqmodP1 a!1 (PConst nia_r_85) (PConst 4294967296)))) ; poly 299
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_8) (PMul (PConst redc_m4) (PConst 2881686544))) (PConst nia_q_69)))) (eqmodP1 a!1 (PConst nia_r_86) (PConst 4294967296)))) ; poly 302
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_7) (PMul (PConst redc_m4) (PConst 3560099295))) (PConst nia_q_68)))) (eqmodP1 a!1 (PConst nia_r_87) (PConst 4294967296)))) ; poly 305
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_6) (PMul (PConst redc_m4) (PConst 475034255))) (PConst nia_q_67)))) (eqmodP1 a!1 (PConst nia_r_88) (PConst 4294967296)))) ; poly 308
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_5) (PMul (PConst redc_m4) (PConst 3108624439))) (PConst nia_q_66)))) (eqmodP1 a!1 (PConst nia_r_89) (PConst 4294967296)))) ; poly 311
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t3_4) (PMul (PConst redc_m4) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_90) (PConst 4294967296)))) ; poly 314
(assert (eqmodP1 (PMul (PConst redc_t3_4) (PConst 3497550661)) (PConst nia_r_91) (PConst 4294967296))) ; poly 317
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_92) (PConst 4294967296)))) ; poly 320
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_92)) (PMul (PConst nia_q_92) (PConst 4294967296))))) ; poly 321
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 3108624439))) (PConst nia_q_92)))) (eqmodP1 a!1 (PConst nia_r_93) (PConst 4294967296)))) ; poly 324
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 3108624439))) (PConst nia_q_92)))) (eqP (PSub a!1 (PConst nia_r_93)) (PMul (PConst nia_q_93) (PConst 4294967296))))) ; poly 325
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 475034255))) (PConst nia_q_93)))) (eqmodP1 a!1 (PConst nia_r_94) (PConst 4294967296)))) ; poly 328
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 475034255))) (PConst nia_q_93)))) (eqP (PSub a!1 (PConst nia_r_94)) (PMul (PConst nia_q_94) (PConst 4294967296))))) ; poly 329
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 3560099295))) (PConst nia_q_94)))) (eqmodP1 a!1 (PConst nia_r_95) (PConst 4294967296)))) ; poly 332
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 3560099295))) (PConst nia_q_94)))) (eqP (PSub a!1 (PConst nia_r_95)) (PMul (PConst nia_q_95) (PConst 4294967296))))) ; poly 333
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_7) (PMul (PConst redc_m3) (PConst 2881686544))) (PConst nia_q_95)))) (eqmodP1 a!1 (PConst nia_r_96) (PConst 4294967296)))) ; poly 336
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_7) (PMul (PConst redc_m3) (PConst 2881686544))) (PConst nia_q_95)))) (eqP (PSub a!1 (PConst nia_r_96)) (PMul (PConst nia_q_96) (PConst 4294967296))))) ; poly 337
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_8) (PMul (PConst redc_m3) (PConst 2021496643))) (PConst nia_q_96)))) (eqmodP1 a!1 (PConst nia_r_97) (PConst 4294967296)))) ; poly 340
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_8) (PMul (PConst redc_m3) (PConst 2021496643))) (PConst nia_q_96)))) (eqP (PSub a!1 (PConst nia_r_97)) (PMul (PConst nia_q_97) (PConst 4294967296))))) ; poly 341
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_9) (PMul (PConst redc_m3) (PConst 3164646057))) (PConst nia_q_97)))) (eqmodP1 a!1 (PConst nia_r_98) (PConst 4294967296)))) ; poly 344
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_9) (PMul (PConst redc_m3) (PConst 3164646057))) (PConst nia_q_97)))) (eqP (PSub a!1 (PConst nia_r_98)) (PMul (PConst nia_q_98) (PConst 4294967296))))) ; poly 345
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_10) (PMul (PConst redc_m3) (PConst 3886435924))) (PConst nia_q_98)))) (eqmodP1 a!1 (PConst nia_r_99) (PConst 4294967296)))) ; poly 348
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_10) (PMul (PConst redc_m3) (PConst 3886435924))) (PConst nia_q_98)))) (eqP (PSub a!1 (PConst nia_r_99)) (PMul (PConst nia_q_99) (PConst 4294967296))))) ; poly 349
(assert (eqmodP1 (PAdd (PConst redc_t2_11) (PConst nia_q_99)) (PConst nia_r_100) (PConst 4294967296))) ; poly 352
(assert (eqP (PSub (PAdd (PConst redc_t2_11) (PConst nia_q_99)) (PConst nia_r_100)) (PMul (PConst nia_q_100) (PConst 4294967296)))) ; poly 353
(assert (eqmodP1 (PAdd (PConst redc_t2_12) (PConst nia_q_100)) (PConst nia_r_101) (PConst 4294967296))) ; poly 356
(assert (eqP (PSub (PAdd (PConst redc_t2_12) (PConst nia_q_100)) (PConst nia_r_101)) (PMul (PConst nia_q_101) (PConst 4294967296)))) ; poly 357
(assert (eqmodP1 (PAdd (PConst redc_t2_13) (PConst nia_q_101)) (PConst nia_r_102) (PConst 4294967296))) ; poly 360
(assert (eqP (PSub (PAdd (PConst redc_t2_13) (PConst nia_q_101)) (PConst nia_r_102)) (PMul (PConst nia_q_102) (PConst 4294967296)))) ; poly 361
(assert (eqmodP1 (PAdd (PConst redc_t2_14) (PConst nia_q_102)) (PConst nia_r_103) (PConst 4294967296))) ; poly 364
(assert (eqP (PSub (PAdd (PConst redc_t2_14) (PConst nia_q_102)) (PConst nia_r_103)) (PMul (PConst nia_q_103) (PConst 4294967296)))) ; poly 365
(assert (eqmodP1 (PAdd (PConst redc_t2_15) (PConst nia_q_103)) (PConst nia_r_104) (PConst 4294967296))) ; poly 368
(assert (eqP (PSub (PAdd (PConst redc_t2_15) (PConst nia_q_103)) (PConst nia_r_104)) (PMul (PConst nia_q_104) (PConst 4294967296)))) ; poly 369
(assert (eqmodP1 (PAdd (PConst redc_t2_16) (PConst nia_q_104)) (PConst nia_r_105) (PConst 4294967296))) ; poly 372
(assert (eqmodP1 (PAdd (PConst redc_t2_15) (PConst nia_q_103)) (PConst nia_r_106) (PConst 4294967296))) ; poly 375
(assert (eqmodP1 (PAdd (PConst redc_t2_14) (PConst nia_q_102)) (PConst nia_r_107) (PConst 4294967296))) ; poly 378
(assert (eqmodP1 (PAdd (PConst redc_t2_13) (PConst nia_q_101)) (PConst nia_r_108) (PConst 4294967296))) ; poly 381
(assert (eqmodP1 (PAdd (PConst redc_t2_12) (PConst nia_q_100)) (PConst nia_r_109) (PConst 4294967296))) ; poly 384
(assert (eqmodP1 (PAdd (PConst redc_t2_11) (PConst nia_q_99)) (PConst nia_r_110) (PConst 4294967296))) ; poly 387
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_10) (PMul (PConst redc_m3) (PConst 3886435924))) (PConst nia_q_98)))) (eqmodP1 a!1 (PConst nia_r_111) (PConst 4294967296)))) ; poly 390
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_9) (PMul (PConst redc_m3) (PConst 3164646057))) (PConst nia_q_97)))) (eqmodP1 a!1 (PConst nia_r_112) (PConst 4294967296)))) ; poly 393
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_8) (PMul (PConst redc_m3) (PConst 2021496643))) (PConst nia_q_96)))) (eqmodP1 a!1 (PConst nia_r_113) (PConst 4294967296)))) ; poly 396
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_7) (PMul (PConst redc_m3) (PConst 2881686544))) (PConst nia_q_95)))) (eqmodP1 a!1 (PConst nia_r_114) (PConst 4294967296)))) ; poly 399
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_6) (PMul (PConst redc_m3) (PConst 3560099295))) (PConst nia_q_94)))) (eqmodP1 a!1 (PConst nia_r_115) (PConst 4294967296)))) ; poly 402
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_5) (PMul (PConst redc_m3) (PConst 475034255))) (PConst nia_q_93)))) (eqmodP1 a!1 (PConst nia_r_116) (PConst 4294967296)))) ; poly 405
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_4) (PMul (PConst redc_m3) (PConst 3108624439))) (PConst nia_q_92)))) (eqmodP1 a!1 (PConst nia_r_117) (PConst 4294967296)))) ; poly 408
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t2_3) (PMul (PConst redc_m3) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_118) (PConst 4294967296)))) ; poly 411
(assert (eqmodP1 (PMul (PConst redc_t2_3) (PConst 3497550661)) (PConst nia_r_119) (PConst 4294967296))) ; poly 414
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_120) (PConst 4294967296)))) ; poly 417
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_120)) (PMul (PConst nia_q_120) (PConst 4294967296))))) ; poly 418
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 3108624439))) (PConst nia_q_120)))) (eqmodP1 a!1 (PConst nia_r_121) (PConst 4294967296)))) ; poly 421
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 3108624439))) (PConst nia_q_120)))) (eqP (PSub a!1 (PConst nia_r_121)) (PMul (PConst nia_q_121) (PConst 4294967296))))) ; poly 422
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 475034255))) (PConst nia_q_121)))) (eqmodP1 a!1 (PConst nia_r_122) (PConst 4294967296)))) ; poly 425
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 475034255))) (PConst nia_q_121)))) (eqP (PSub a!1 (PConst nia_r_122)) (PMul (PConst nia_q_122) (PConst 4294967296))))) ; poly 426
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 3560099295))) (PConst nia_q_122)))) (eqmodP1 a!1 (PConst nia_r_123) (PConst 4294967296)))) ; poly 429
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 3560099295))) (PConst nia_q_122)))) (eqP (PSub a!1 (PConst nia_r_123)) (PMul (PConst nia_q_123) (PConst 4294967296))))) ; poly 430
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_6) (PMul (PConst redc_m2) (PConst 2881686544))) (PConst nia_q_123)))) (eqmodP1 a!1 (PConst nia_r_124) (PConst 4294967296)))) ; poly 433
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_6) (PMul (PConst redc_m2) (PConst 2881686544))) (PConst nia_q_123)))) (eqP (PSub a!1 (PConst nia_r_124)) (PMul (PConst nia_q_124) (PConst 4294967296))))) ; poly 434
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_7) (PMul (PConst redc_m2) (PConst 2021496643))) (PConst nia_q_124)))) (eqmodP1 a!1 (PConst nia_r_125) (PConst 4294967296)))) ; poly 437
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_7) (PMul (PConst redc_m2) (PConst 2021496643))) (PConst nia_q_124)))) (eqP (PSub a!1 (PConst nia_r_125)) (PMul (PConst nia_q_125) (PConst 4294967296))))) ; poly 438
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_8) (PMul (PConst redc_m2) (PConst 3164646057))) (PConst nia_q_125)))) (eqmodP1 a!1 (PConst nia_r_126) (PConst 4294967296)))) ; poly 441
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_8) (PMul (PConst redc_m2) (PConst 3164646057))) (PConst nia_q_125)))) (eqP (PSub a!1 (PConst nia_r_126)) (PMul (PConst nia_q_126) (PConst 4294967296))))) ; poly 442
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_9) (PMul (PConst redc_m2) (PConst 3886435924))) (PConst nia_q_126)))) (eqmodP1 a!1 (PConst nia_r_127) (PConst 4294967296)))) ; poly 445
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_9) (PMul (PConst redc_m2) (PConst 3886435924))) (PConst nia_q_126)))) (eqP (PSub a!1 (PConst nia_r_127)) (PMul (PConst nia_q_127) (PConst 4294967296))))) ; poly 446
(assert (eqmodP1 (PAdd (PConst redc_t1_10) (PConst nia_q_127)) (PConst nia_r_128) (PConst 4294967296))) ; poly 449
(assert (eqP (PSub (PAdd (PConst redc_t1_10) (PConst nia_q_127)) (PConst nia_r_128)) (PMul (PConst nia_q_128) (PConst 4294967296)))) ; poly 450
(assert (eqmodP1 (PAdd (PConst redc_t1_11) (PConst nia_q_128)) (PConst nia_r_129) (PConst 4294967296))) ; poly 453
(assert (eqP (PSub (PAdd (PConst redc_t1_11) (PConst nia_q_128)) (PConst nia_r_129)) (PMul (PConst nia_q_129) (PConst 4294967296)))) ; poly 454
(assert (eqmodP1 (PAdd (PConst redc_t1_12) (PConst nia_q_129)) (PConst nia_r_130) (PConst 4294967296))) ; poly 457
(assert (eqP (PSub (PAdd (PConst redc_t1_12) (PConst nia_q_129)) (PConst nia_r_130)) (PMul (PConst nia_q_130) (PConst 4294967296)))) ; poly 458
(assert (eqmodP1 (PAdd (PConst redc_t1_13) (PConst nia_q_130)) (PConst nia_r_131) (PConst 4294967296))) ; poly 461
(assert (eqP (PSub (PAdd (PConst redc_t1_13) (PConst nia_q_130)) (PConst nia_r_131)) (PMul (PConst nia_q_131) (PConst 4294967296)))) ; poly 462
(assert (eqmodP1 (PAdd (PConst redc_t1_14) (PConst nia_q_131)) (PConst nia_r_132) (PConst 4294967296))) ; poly 465
(assert (eqP (PSub (PAdd (PConst redc_t1_14) (PConst nia_q_131)) (PConst nia_r_132)) (PMul (PConst nia_q_132) (PConst 4294967296)))) ; poly 466
(assert (eqmodP1 (PAdd (PConst redc_t1_15) (PConst nia_q_132)) (PConst nia_r_133) (PConst 4294967296))) ; poly 469
(assert (eqP (PSub (PAdd (PConst redc_t1_15) (PConst nia_q_132)) (PConst nia_r_133)) (PMul (PConst nia_q_133) (PConst 4294967296)))) ; poly 470
(assert (eqmodP1 (PAdd (PConst redc_t1_16) (PConst nia_q_133)) (PConst nia_r_134) (PConst 4294967296))) ; poly 473
(assert (eqmodP1 (PAdd (PConst redc_t1_15) (PConst nia_q_132)) (PConst nia_r_135) (PConst 4294967296))) ; poly 476
(assert (eqmodP1 (PAdd (PConst redc_t1_14) (PConst nia_q_131)) (PConst nia_r_136) (PConst 4294967296))) ; poly 479
(assert (eqmodP1 (PAdd (PConst redc_t1_13) (PConst nia_q_130)) (PConst nia_r_137) (PConst 4294967296))) ; poly 482
(assert (eqmodP1 (PAdd (PConst redc_t1_12) (PConst nia_q_129)) (PConst nia_r_138) (PConst 4294967296))) ; poly 485
(assert (eqmodP1 (PAdd (PConst redc_t1_11) (PConst nia_q_128)) (PConst nia_r_139) (PConst 4294967296))) ; poly 488
(assert (eqmodP1 (PAdd (PConst redc_t1_10) (PConst nia_q_127)) (PConst nia_r_140) (PConst 4294967296))) ; poly 491
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_9) (PMul (PConst redc_m2) (PConst 3886435924))) (PConst nia_q_126)))) (eqmodP1 a!1 (PConst nia_r_141) (PConst 4294967296)))) ; poly 494
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_8) (PMul (PConst redc_m2) (PConst 3164646057))) (PConst nia_q_125)))) (eqmodP1 a!1 (PConst nia_r_142) (PConst 4294967296)))) ; poly 497
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_7) (PMul (PConst redc_m2) (PConst 2021496643))) (PConst nia_q_124)))) (eqmodP1 a!1 (PConst nia_r_143) (PConst 4294967296)))) ; poly 500
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_6) (PMul (PConst redc_m2) (PConst 2881686544))) (PConst nia_q_123)))) (eqmodP1 a!1 (PConst nia_r_144) (PConst 4294967296)))) ; poly 503
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_5) (PMul (PConst redc_m2) (PConst 3560099295))) (PConst nia_q_122)))) (eqmodP1 a!1 (PConst nia_r_145) (PConst 4294967296)))) ; poly 506
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_4) (PMul (PConst redc_m2) (PConst 475034255))) (PConst nia_q_121)))) (eqmodP1 a!1 (PConst nia_r_146) (PConst 4294967296)))) ; poly 509
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_3) (PMul (PConst redc_m2) (PConst 3108624439))) (PConst nia_q_120)))) (eqmodP1 a!1 (PConst nia_r_147) (PConst 4294967296)))) ; poly 512
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t1_2) (PMul (PConst redc_m2) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_148) (PConst 4294967296)))) ; poly 515
(assert (eqmodP1 (PMul (PConst redc_t1_2) (PConst 3497550661)) (PConst nia_r_149) (PConst 4294967296))) ; poly 518
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_150) (PConst 4294967296)))) ; poly 521
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_150)) (PMul (PConst nia_q_150) (PConst 4294967296))))) ; poly 522
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 3108624439))) (PConst nia_q_150)))) (eqmodP1 a!1 (PConst nia_r_151) (PConst 4294967296)))) ; poly 525
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 3108624439))) (PConst nia_q_150)))) (eqP (PSub a!1 (PConst nia_r_151)) (PMul (PConst nia_q_151) (PConst 4294967296))))) ; poly 526
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 475034255))) (PConst nia_q_151)))) (eqmodP1 a!1 (PConst nia_r_152) (PConst 4294967296)))) ; poly 529
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 475034255))) (PConst nia_q_151)))) (eqP (PSub a!1 (PConst nia_r_152)) (PMul (PConst nia_q_152) (PConst 4294967296))))) ; poly 530
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 3560099295))) (PConst nia_q_152)))) (eqmodP1 a!1 (PConst nia_r_153) (PConst 4294967296)))) ; poly 533
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 3560099295))) (PConst nia_q_152)))) (eqP (PSub a!1 (PConst nia_r_153)) (PMul (PConst nia_q_153) (PConst 4294967296))))) ; poly 534
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_5) (PMul (PConst redc_m1) (PConst 2881686544))) (PConst nia_q_153)))) (eqmodP1 a!1 (PConst nia_r_154) (PConst 4294967296)))) ; poly 537
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_5) (PMul (PConst redc_m1) (PConst 2881686544))) (PConst nia_q_153)))) (eqP (PSub a!1 (PConst nia_r_154)) (PMul (PConst nia_q_154) (PConst 4294967296))))) ; poly 538
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_6) (PMul (PConst redc_m1) (PConst 2021496643))) (PConst nia_q_154)))) (eqmodP1 a!1 (PConst nia_r_155) (PConst 4294967296)))) ; poly 541
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_6) (PMul (PConst redc_m1) (PConst 2021496643))) (PConst nia_q_154)))) (eqP (PSub a!1 (PConst nia_r_155)) (PMul (PConst nia_q_155) (PConst 4294967296))))) ; poly 542
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_7) (PMul (PConst redc_m1) (PConst 3164646057))) (PConst nia_q_155)))) (eqmodP1 a!1 (PConst nia_r_156) (PConst 4294967296)))) ; poly 545
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_7) (PMul (PConst redc_m1) (PConst 3164646057))) (PConst nia_q_155)))) (eqP (PSub a!1 (PConst nia_r_156)) (PMul (PConst nia_q_156) (PConst 4294967296))))) ; poly 546
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_8) (PMul (PConst redc_m1) (PConst 3886435924))) (PConst nia_q_156)))) (eqmodP1 a!1 (PConst nia_r_157) (PConst 4294967296)))) ; poly 549
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_8) (PMul (PConst redc_m1) (PConst 3886435924))) (PConst nia_q_156)))) (eqP (PSub a!1 (PConst nia_r_157)) (PMul (PConst nia_q_157) (PConst 4294967296))))) ; poly 550
(assert (eqmodP1 (PAdd (PConst redc_t0_9) (PConst nia_q_157)) (PConst nia_r_158) (PConst 4294967296))) ; poly 553
(assert (eqP (PSub (PAdd (PConst redc_t0_9) (PConst nia_q_157)) (PConst nia_r_158)) (PMul (PConst nia_q_158) (PConst 4294967296)))) ; poly 554
(assert (eqmodP1 (PAdd (PConst redc_t0_10) (PConst nia_q_158)) (PConst nia_r_159) (PConst 4294967296))) ; poly 557
(assert (eqP (PSub (PAdd (PConst redc_t0_10) (PConst nia_q_158)) (PConst nia_r_159)) (PMul (PConst nia_q_159) (PConst 4294967296)))) ; poly 558
(assert (eqmodP1 (PAdd (PConst redc_t0_11) (PConst nia_q_159)) (PConst nia_r_160) (PConst 4294967296))) ; poly 561
(assert (eqP (PSub (PAdd (PConst redc_t0_11) (PConst nia_q_159)) (PConst nia_r_160)) (PMul (PConst nia_q_160) (PConst 4294967296)))) ; poly 562
(assert (eqmodP1 (PAdd (PConst redc_t0_12) (PConst nia_q_160)) (PConst nia_r_161) (PConst 4294967296))) ; poly 565
(assert (eqP (PSub (PAdd (PConst redc_t0_12) (PConst nia_q_160)) (PConst nia_r_161)) (PMul (PConst nia_q_161) (PConst 4294967296)))) ; poly 566
(assert (eqmodP1 (PAdd (PConst redc_t0_13) (PConst nia_q_161)) (PConst nia_r_162) (PConst 4294967296))) ; poly 569
(assert (eqP (PSub (PAdd (PConst redc_t0_13) (PConst nia_q_161)) (PConst nia_r_162)) (PMul (PConst nia_q_162) (PConst 4294967296)))) ; poly 570
(assert (eqmodP1 (PAdd (PConst redc_t0_14) (PConst nia_q_162)) (PConst nia_r_163) (PConst 4294967296))) ; poly 573
(assert (eqP (PSub (PAdd (PConst redc_t0_14) (PConst nia_q_162)) (PConst nia_r_163)) (PMul (PConst nia_q_163) (PConst 4294967296)))) ; poly 574
(assert (eqmodP1 (PAdd (PConst redc_t0_15) (PConst nia_q_163)) (PConst nia_r_164) (PConst 4294967296))) ; poly 577
(assert (eqP (PSub (PAdd (PConst redc_t0_15) (PConst nia_q_163)) (PConst nia_r_164)) (PMul (PConst nia_q_164) (PConst 4294967296)))) ; poly 578
(assert (eqmodP1 (PAdd (PConst redc_t0_16) (PConst nia_q_164)) (PConst nia_r_165) (PConst 4294967296))) ; poly 581
(assert (eqmodP1 (PAdd (PConst redc_t0_15) (PConst nia_q_163)) (PConst nia_r_166) (PConst 4294967296))) ; poly 584
(assert (eqmodP1 (PAdd (PConst redc_t0_14) (PConst nia_q_162)) (PConst nia_r_167) (PConst 4294967296))) ; poly 587
(assert (eqmodP1 (PAdd (PConst redc_t0_13) (PConst nia_q_161)) (PConst nia_r_168) (PConst 4294967296))) ; poly 590
(assert (eqmodP1 (PAdd (PConst redc_t0_12) (PConst nia_q_160)) (PConst nia_r_169) (PConst 4294967296))) ; poly 593
(assert (eqmodP1 (PAdd (PConst redc_t0_11) (PConst nia_q_159)) (PConst nia_r_170) (PConst 4294967296))) ; poly 596
(assert (eqmodP1 (PAdd (PConst redc_t0_10) (PConst nia_q_158)) (PConst nia_r_171) (PConst 4294967296))) ; poly 599
(assert (eqmodP1 (PAdd (PConst redc_t0_9) (PConst nia_q_157)) (PConst nia_r_172) (PConst 4294967296))) ; poly 602
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_8) (PMul (PConst redc_m1) (PConst 3886435924))) (PConst nia_q_156)))) (eqmodP1 a!1 (PConst nia_r_173) (PConst 4294967296)))) ; poly 605
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_7) (PMul (PConst redc_m1) (PConst 3164646057))) (PConst nia_q_155)))) (eqmodP1 a!1 (PConst nia_r_174) (PConst 4294967296)))) ; poly 608
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_6) (PMul (PConst redc_m1) (PConst 2021496643))) (PConst nia_q_154)))) (eqmodP1 a!1 (PConst nia_r_175) (PConst 4294967296)))) ; poly 611
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_5) (PMul (PConst redc_m1) (PConst 2881686544))) (PConst nia_q_153)))) (eqmodP1 a!1 (PConst nia_r_176) (PConst 4294967296)))) ; poly 614
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_4) (PMul (PConst redc_m1) (PConst 3560099295))) (PConst nia_q_152)))) (eqmodP1 a!1 (PConst nia_r_177) (PConst 4294967296)))) ; poly 617
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_3) (PMul (PConst redc_m1) (PConst 475034255))) (PConst nia_q_151)))) (eqmodP1 a!1 (PConst nia_r_178) (PConst 4294967296)))) ; poly 620
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_2) (PMul (PConst redc_m1) (PConst 3108624439))) (PConst nia_q_150)))) (eqmodP1 a!1 (PConst nia_r_179) (PConst 4294967296)))) ; poly 623
(assert (let ((a!1 (PAdd (PAdd (PConst redc_t0_1) (PMul (PConst redc_m1) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_180) (PConst 4294967296)))) ; poly 626
(assert (eqmodP1 (PMul (PConst redc_t0_1) (PConst 3497550661)) (PConst nia_r_181) (PConst 4294967296))) ; poly 629
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_182) (PConst 4294967296)))) ; poly 632
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 1711294579))) (PConst 0)))) (eqP (PSub a!1 (PConst nia_r_182)) (PMul (PConst nia_q_182) (PConst 4294967296))))) ; poly 633
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 3108624439))) (PConst nia_q_182)))) (eqmodP1 a!1 (PConst nia_r_183) (PConst 4294967296)))) ; poly 636
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 3108624439))) (PConst nia_q_182)))) (eqP (PSub a!1 (PConst nia_r_183)) (PMul (PConst nia_q_183) (PConst 4294967296))))) ; poly 637
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 475034255))) (PConst nia_q_183)))) (eqmodP1 a!1 (PConst nia_r_184) (PConst 4294967296)))) ; poly 640
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 475034255))) (PConst nia_q_183)))) (eqP (PSub a!1 (PConst nia_r_184)) (PMul (PConst nia_q_184) (PConst 4294967296))))) ; poly 641
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 3560099295))) (PConst nia_q_184)))) (eqmodP1 a!1 (PConst nia_r_185) (PConst 4294967296)))) ; poly 644
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 3560099295))) (PConst nia_q_184)))) (eqP (PSub a!1 (PConst nia_r_185)) (PMul (PConst nia_q_185) (PConst 4294967296))))) ; poly 645
(assert (let ((a!1 (PAdd (PAdd (PConst in4) (PMul (PConst redc_m0) (PConst 2881686544))) (PConst nia_q_185)))) (eqmodP1 a!1 (PConst nia_r_186) (PConst 4294967296)))) ; poly 648
(assert (let ((a!1 (PAdd (PAdd (PConst in4) (PMul (PConst redc_m0) (PConst 2881686544))) (PConst nia_q_185)))) (eqP (PSub a!1 (PConst nia_r_186)) (PMul (PConst nia_q_186) (PConst 4294967296))))) ; poly 649
(assert (let ((a!1 (PAdd (PAdd (PConst in5) (PMul (PConst redc_m0) (PConst 2021496643))) (PConst nia_q_186)))) (eqmodP1 a!1 (PConst nia_r_187) (PConst 4294967296)))) ; poly 652
(assert (let ((a!1 (PAdd (PAdd (PConst in5) (PMul (PConst redc_m0) (PConst 2021496643))) (PConst nia_q_186)))) (eqP (PSub a!1 (PConst nia_r_187)) (PMul (PConst nia_q_187) (PConst 4294967296))))) ; poly 653
(assert (let ((a!1 (PAdd (PAdd (PConst in6) (PMul (PConst redc_m0) (PConst 3164646057))) (PConst nia_q_187)))) (eqmodP1 a!1 (PConst nia_r_188) (PConst 4294967296)))) ; poly 656
(assert (let ((a!1 (PAdd (PAdd (PConst in6) (PMul (PConst redc_m0) (PConst 3164646057))) (PConst nia_q_187)))) (eqP (PSub a!1 (PConst nia_r_188)) (PMul (PConst nia_q_188) (PConst 4294967296))))) ; poly 657
(assert (let ((a!1 (PAdd (PAdd (PConst in7) (PMul (PConst redc_m0) (PConst 3886435924))) (PConst nia_q_188)))) (eqmodP1 a!1 (PConst nia_r_189) (PConst 4294967296)))) ; poly 660
(assert (let ((a!1 (PAdd (PAdd (PConst in7) (PMul (PConst redc_m0) (PConst 3886435924))) (PConst nia_q_188)))) (eqP (PSub a!1 (PConst nia_r_189)) (PMul (PConst nia_q_189) (PConst 4294967296))))) ; poly 661
(assert (eqmodP1 (PAdd (PConst in8) (PConst nia_q_189)) (PConst nia_r_190) (PConst 4294967296))) ; poly 664
(assert (eqP (PSub (PAdd (PConst in8) (PConst nia_q_189)) (PConst nia_r_190)) (PMul (PConst nia_q_190) (PConst 4294967296)))) ; poly 665
(assert (eqmodP1 (PAdd (PConst in9) (PConst nia_q_190)) (PConst nia_r_191) (PConst 4294967296))) ; poly 668
(assert (eqP (PSub (PAdd (PConst in9) (PConst nia_q_190)) (PConst nia_r_191)) (PMul (PConst nia_q_191) (PConst 4294967296)))) ; poly 669
(assert (eqmodP1 (PAdd (PConst in10) (PConst nia_q_191)) (PConst nia_r_192) (PConst 4294967296))) ; poly 672
(assert (eqP (PSub (PAdd (PConst in10) (PConst nia_q_191)) (PConst nia_r_192)) (PMul (PConst nia_q_192) (PConst 4294967296)))) ; poly 673
(assert (eqmodP1 (PAdd (PConst in11) (PConst nia_q_192)) (PConst nia_r_193) (PConst 4294967296))) ; poly 676
(assert (eqP (PSub (PAdd (PConst in11) (PConst nia_q_192)) (PConst nia_r_193)) (PMul (PConst nia_q_193) (PConst 4294967296)))) ; poly 677
(assert (eqmodP1 (PAdd (PConst in12) (PConst nia_q_193)) (PConst nia_r_194) (PConst 4294967296))) ; poly 680
(assert (eqP (PSub (PAdd (PConst in12) (PConst nia_q_193)) (PConst nia_r_194)) (PMul (PConst nia_q_194) (PConst 4294967296)))) ; poly 681
(assert (eqmodP1 (PAdd (PConst in13) (PConst nia_q_194)) (PConst nia_r_195) (PConst 4294967296))) ; poly 684
(assert (eqP (PSub (PAdd (PConst in13) (PConst nia_q_194)) (PConst nia_r_195)) (PMul (PConst nia_q_195) (PConst 4294967296)))) ; poly 685
(assert (eqmodP1 (PAdd (PConst in14) (PConst nia_q_195)) (PConst nia_r_196) (PConst 4294967296))) ; poly 688
(assert (eqP (PSub (PAdd (PConst in14) (PConst nia_q_195)) (PConst nia_r_196)) (PMul (PConst nia_q_196) (PConst 4294967296)))) ; poly 689
(assert (eqmodP1 (PAdd (PConst in15) (PConst nia_q_196)) (PConst nia_r_197) (PConst 4294967296))) ; poly 692
(assert (eqP (PSub (PAdd (PConst in15) (PConst nia_q_196)) (PConst nia_r_197)) (PMul (PConst nia_q_197) (PConst 4294967296)))) ; poly 693
(assert (eqmodP1 (PAdd (PConst 0) (PConst nia_q_197)) (PConst nia_r_198) (PConst 4294967296))) ; poly 696
(assert (eqmodP1 (PAdd (PConst in15) (PConst nia_q_196)) (PConst nia_r_199) (PConst 4294967296))) ; poly 699
(assert (eqmodP1 (PAdd (PConst in14) (PConst nia_q_195)) (PConst nia_r_200) (PConst 4294967296))) ; poly 702
(assert (eqmodP1 (PAdd (PConst in13) (PConst nia_q_194)) (PConst nia_r_201) (PConst 4294967296))) ; poly 705
(assert (eqmodP1 (PAdd (PConst in12) (PConst nia_q_193)) (PConst nia_r_202) (PConst 4294967296))) ; poly 708
(assert (eqmodP1 (PAdd (PConst in11) (PConst nia_q_192)) (PConst nia_r_203) (PConst 4294967296))) ; poly 711
(assert (eqmodP1 (PAdd (PConst in10) (PConst nia_q_191)) (PConst nia_r_204) (PConst 4294967296))) ; poly 714
(assert (eqmodP1 (PAdd (PConst in9) (PConst nia_q_190)) (PConst nia_r_205) (PConst 4294967296))) ; poly 717
(assert (eqmodP1 (PAdd (PConst in8) (PConst nia_q_189)) (PConst nia_r_206) (PConst 4294967296))) ; poly 720
(assert (let ((a!1 (PAdd (PAdd (PConst in7) (PMul (PConst redc_m0) (PConst 3886435924))) (PConst nia_q_188)))) (eqmodP1 a!1 (PConst nia_r_207) (PConst 4294967296)))) ; poly 723
(assert (let ((a!1 (PAdd (PAdd (PConst in6) (PMul (PConst redc_m0) (PConst 3164646057))) (PConst nia_q_187)))) (eqmodP1 a!1 (PConst nia_r_208) (PConst 4294967296)))) ; poly 726
(assert (let ((a!1 (PAdd (PAdd (PConst in5) (PMul (PConst redc_m0) (PConst 2021496643))) (PConst nia_q_186)))) (eqmodP1 a!1 (PConst nia_r_209) (PConst 4294967296)))) ; poly 729
(assert (let ((a!1 (PAdd (PAdd (PConst in4) (PMul (PConst redc_m0) (PConst 2881686544))) (PConst nia_q_185)))) (eqmodP1 a!1 (PConst nia_r_210) (PConst 4294967296)))) ; poly 732
(assert (let ((a!1 (PAdd (PAdd (PConst in3) (PMul (PConst redc_m0) (PConst 3560099295))) (PConst nia_q_184)))) (eqmodP1 a!1 (PConst nia_r_211) (PConst 4294967296)))) ; poly 735
(assert (let ((a!1 (PAdd (PAdd (PConst in2) (PMul (PConst redc_m0) (PConst 475034255))) (PConst nia_q_183)))) (eqmodP1 a!1 (PConst nia_r_212) (PConst 4294967296)))) ; poly 738
(assert (let ((a!1 (PAdd (PAdd (PConst in1) (PMul (PConst redc_m0) (PConst 3108624439))) (PConst nia_q_182)))) (eqmodP1 a!1 (PConst nia_r_213) (PConst 4294967296)))) ; poly 741
(assert (let ((a!1 (PAdd (PAdd (PConst in0) (PMul (PConst redc_m0) (PConst 1711294579))) (PConst 0)))) (eqmodP1 a!1 (PConst nia_r_214) (PConst 4294967296)))) ; poly 744
(assert (eqmodP1 (PMul (PConst in0) (PConst 3497550661)) (PConst nia_r_215) (PConst 4294967296))) ; poly 747
(assert (eqP (PConst redc_m0) (PConst nia_r_215))) ; poly 782
(assert (eqP (PConst redc_t0_0) (PConst nia_r_214))) ; poly 783
(assert (eqP (PConst redc_t0_1) (PConst nia_r_213))) ; poly 784
(assert (eqP (PConst redc_t0_2) (PConst nia_r_212))) ; poly 785
(assert (eqP (PConst redc_t0_3) (PConst nia_r_211))) ; poly 786
(assert (eqP (PConst redc_t0_4) (PConst nia_r_210))) ; poly 787
(assert (eqP (PConst redc_t0_5) (PConst nia_r_209))) ; poly 788
(assert (eqP (PConst redc_t0_6) (PConst nia_r_208))) ; poly 789
(assert (eqP (PConst redc_t0_7) (PConst nia_r_207))) ; poly 790
(assert (eqP (PConst redc_t0_8) (PConst nia_r_206))) ; poly 791
(assert (eqP (PConst redc_t0_9) (PConst nia_r_205))) ; poly 792
(assert (eqP (PConst redc_t0_10) (PConst nia_r_204))) ; poly 793
(assert (eqP (PConst redc_t0_11) (PConst nia_r_203))) ; poly 794
(assert (eqP (PConst redc_t0_12) (PConst nia_r_202))) ; poly 795
(assert (eqP (PConst redc_t0_13) (PConst nia_r_201))) ; poly 796
(assert (eqP (PConst redc_t0_14) (PConst nia_r_200))) ; poly 797
(assert (eqP (PConst redc_t0_15) (PConst nia_r_199))) ; poly 798
(assert (eqP (PConst redc_t0_16) (PConst nia_r_198))) ; poly 799
(assert (eqP (PConst redc_m1) (PConst nia_r_181))) ; poly 800
(assert (eqP (PConst redc_t1_1) (PConst nia_r_180))) ; poly 801
(assert (eqP (PConst redc_t1_2) (PConst nia_r_179))) ; poly 802
(assert (eqP (PConst redc_t1_3) (PConst nia_r_178))) ; poly 803
(assert (eqP (PConst redc_t1_4) (PConst nia_r_177))) ; poly 804
(assert (eqP (PConst redc_t1_5) (PConst nia_r_176))) ; poly 805
(assert (eqP (PConst redc_t1_6) (PConst nia_r_175))) ; poly 806
(assert (eqP (PConst redc_t1_7) (PConst nia_r_174))) ; poly 807
(assert (eqP (PConst redc_t1_8) (PConst nia_r_173))) ; poly 808
(assert (eqP (PConst redc_t1_9) (PConst nia_r_172))) ; poly 809
(assert (eqP (PConst redc_t1_10) (PConst nia_r_171))) ; poly 810
(assert (eqP (PConst redc_t1_11) (PConst nia_r_170))) ; poly 811
(assert (eqP (PConst redc_t1_12) (PConst nia_r_169))) ; poly 812
(assert (eqP (PConst redc_t1_13) (PConst nia_r_168))) ; poly 813
(assert (eqP (PConst redc_t1_14) (PConst nia_r_167))) ; poly 814
(assert (eqP (PConst redc_t1_15) (PConst nia_r_166))) ; poly 815
(assert (eqP (PConst redc_t1_16) (PConst nia_r_165))) ; poly 816
(assert (eqP (PConst redc_m2) (PConst nia_r_149))) ; poly 817
(assert (eqP (PConst redc_t2_2) (PConst nia_r_148))) ; poly 818
(assert (eqP (PConst redc_t2_3) (PConst nia_r_147))) ; poly 819
(assert (eqP (PConst redc_t2_4) (PConst nia_r_146))) ; poly 820
(assert (eqP (PConst redc_t2_5) (PConst nia_r_145))) ; poly 821
(assert (eqP (PConst redc_t2_6) (PConst nia_r_144))) ; poly 822
(assert (eqP (PConst redc_t2_7) (PConst nia_r_143))) ; poly 823
(assert (eqP (PConst redc_t2_8) (PConst nia_r_142))) ; poly 824
(assert (eqP (PConst redc_t2_9) (PConst nia_r_141))) ; poly 825
(assert (eqP (PConst redc_t2_10) (PConst nia_r_140))) ; poly 826
(assert (eqP (PConst redc_t2_11) (PConst nia_r_139))) ; poly 827
(assert (eqP (PConst redc_t2_12) (PConst nia_r_138))) ; poly 828
(assert (eqP (PConst redc_t2_13) (PConst nia_r_137))) ; poly 829
(assert (eqP (PConst redc_t2_14) (PConst nia_r_136))) ; poly 830
(assert (eqP (PConst redc_t2_15) (PConst nia_r_135))) ; poly 831
(assert (eqP (PConst redc_t2_16) (PConst nia_r_134))) ; poly 832
(assert (eqP (PConst redc_m3) (PConst nia_r_119))) ; poly 833
(assert (eqP (PConst redc_t3_3) (PConst nia_r_118))) ; poly 834
(assert (eqP (PConst redc_t3_4) (PConst nia_r_117))) ; poly 835
(assert (eqP (PConst redc_t3_5) (PConst nia_r_116))) ; poly 836
(assert (eqP (PConst redc_t3_6) (PConst nia_r_115))) ; poly 837
(assert (eqP (PConst redc_t3_7) (PConst nia_r_114))) ; poly 838
(assert (eqP (PConst redc_t3_8) (PConst nia_r_113))) ; poly 839
(assert (eqP (PConst redc_t3_9) (PConst nia_r_112))) ; poly 840
(assert (eqP (PConst redc_t3_10) (PConst nia_r_111))) ; poly 841
(assert (eqP (PConst redc_t3_11) (PConst nia_r_110))) ; poly 842
(assert (eqP (PConst redc_t3_12) (PConst nia_r_109))) ; poly 843
(assert (eqP (PConst redc_t3_13) (PConst nia_r_108))) ; poly 844
(assert (eqP (PConst redc_t3_14) (PConst nia_r_107))) ; poly 845
(assert (eqP (PConst redc_t3_15) (PConst nia_r_106))) ; poly 846
(assert (eqP (PConst redc_t3_16) (PConst nia_r_105))) ; poly 847
(assert (eqP (PConst redc_m4) (PConst nia_r_91))) ; poly 848
(assert (eqP (PConst redc_t4_4) (PConst nia_r_90))) ; poly 849
(assert (eqP (PConst redc_t4_5) (PConst nia_r_89))) ; poly 850
(assert (eqP (PConst redc_t4_6) (PConst nia_r_88))) ; poly 851
(assert (eqP (PConst redc_t4_7) (PConst nia_r_87))) ; poly 852
(assert (eqP (PConst redc_t4_8) (PConst nia_r_86))) ; poly 853
(assert (eqP (PConst redc_t4_9) (PConst nia_r_85))) ; poly 854
(assert (eqP (PConst redc_t4_10) (PConst nia_r_84))) ; poly 855
(assert (eqP (PConst redc_t4_11) (PConst nia_r_83))) ; poly 856
(assert (eqP (PConst redc_t4_12) (PConst nia_r_82))) ; poly 857
(assert (eqP (PConst redc_t4_13) (PConst nia_r_81))) ; poly 858
(assert (eqP (PConst redc_t4_14) (PConst nia_r_80))) ; poly 859
(assert (eqP (PConst redc_t4_15) (PConst nia_r_79))) ; poly 860
(assert (eqP (PConst redc_t4_16) (PConst nia_r_78))) ; poly 861
(assert (eqP (PConst redc_m5) (PConst nia_r_65))) ; poly 862
(assert (eqP (PConst redc_t5_5) (PConst nia_r_64))) ; poly 863
(assert (eqP (PConst redc_t5_6) (PConst nia_r_63))) ; poly 864
(assert (eqP (PConst redc_t5_7) (PConst nia_r_62))) ; poly 865
(assert (eqP (PConst redc_t5_8) (PConst nia_r_61))) ; poly 866
(assert (eqP (PConst redc_t5_9) (PConst nia_r_60))) ; poly 867
(assert (eqP (PConst redc_t5_10) (PConst nia_r_59))) ; poly 868
(assert (eqP (PConst redc_t5_11) (PConst nia_r_58))) ; poly 869
(assert (eqP (PConst redc_t5_12) (PConst nia_r_57))) ; poly 870
(assert (eqP (PConst redc_t5_13) (PConst nia_r_56))) ; poly 871
(assert (eqP (PConst redc_t5_14) (PConst nia_r_55))) ; poly 872
(assert (eqP (PConst redc_t5_15) (PConst nia_r_54))) ; poly 873
(assert (eqP (PConst redc_t5_16) (PConst nia_r_53))) ; poly 874
(assert (eqP (PConst redc_m6) (PConst nia_r_41))) ; poly 875
(assert (eqP (PConst redc_t6_6) (PConst nia_r_40))) ; poly 876
(assert (eqP (PConst redc_t6_7) (PConst nia_r_39))) ; poly 877
(assert (eqP (PConst redc_t6_8) (PConst nia_r_38))) ; poly 878
(assert (eqP (PConst redc_t6_9) (PConst nia_r_37))) ; poly 879
(assert (eqP (PConst redc_t6_10) (PConst nia_r_36))) ; poly 880
(assert (eqP (PConst redc_t6_11) (PConst nia_r_35))) ; poly 881
(assert (eqP (PConst redc_t6_12) (PConst nia_r_34))) ; poly 882
(assert (eqP (PConst redc_t6_13) (PConst nia_r_33))) ; poly 883
(assert (eqP (PConst redc_t6_14) (PConst nia_r_32))) ; poly 884
(assert (eqP (PConst redc_t6_15) (PConst nia_r_31))) ; poly 885
(assert (eqP (PConst redc_t6_16) (PConst nia_r_30))) ; poly 886
(assert (eqP (PConst redc_m7) (PConst nia_r_19))) ; poly 887
(assert (eqP (PConst redc_t7_7) (PConst nia_r_18))) ; poly 888
(assert (eqP (PConst redc_t7_8) (PConst nia_r_17))) ; poly 889
(assert (eqP (PConst redc_t7_9) (PConst nia_r_16))) ; poly 890
(assert (eqP (PConst redc_t7_10) (PConst nia_r_15))) ; poly 891
(assert (eqP (PConst redc_t7_11) (PConst nia_r_14))) ; poly 892
(assert (eqP (PConst redc_t7_12) (PConst nia_r_13))) ; poly 893
(assert (eqP (PConst redc_t7_13) (PConst nia_r_12))) ; poly 894
(assert (eqP (PConst redc_t7_14) (PConst nia_r_11))) ; poly 895
(assert (eqP (PConst redc_t7_15) (PConst nia_r_10))) ; poly 896
(assert (eqP (PConst redc_t7_16) (PConst nia_r_9))) ; poly 897
(assert (eqP (PConst redc_s0) (PConst redc_t7_8))) ; poly 898
(assert (eqP (PConst redc_s1) (PConst redc_t7_9))) ; poly 899
(assert (eqP (PConst redc_s2) (PConst redc_t7_10))) ; poly 900
(assert (eqP (PConst redc_s3) (PConst redc_t7_11))) ; poly 901
(assert (eqP (PConst redc_s4) (PConst redc_t7_12))) ; poly 902
(assert (eqP (PConst redc_s5) (PConst redc_t7_13))) ; poly 903
(assert (eqP (PConst redc_s6) (PConst redc_t7_14))) ; poly 904
(assert (eqP (PConst redc_s7) (PConst redc_t7_15))) ; poly 905
(assert (eqP (PConst redc_s8) (PConst redc_t7_16))) ; poly 906
(assert (let ((a!1 (PAdd (PConst redc_s7) (PMul (PConst 4294967296) (PAdd (PConst redc_s8) (PConst 0)))))) (let ((a!2 (PMul (PConst 4294967296) (PAdd (PConst redc_s6) (PMul (PConst 4294967296) a!1))))) (let ((a!3 (PAdd (PConst redc_s4) (PMul (PConst 4294967296) (PAdd (PConst redc_s5) a!2))))) (let ((a!4 (PMul (PConst 4294967296) (PAdd (PConst redc_s3) (PMul (PConst 4294967296) a!3))))) (let ((a!5 (PAdd (PConst redc_s1) (PMul (PConst 4294967296) (PAdd (PConst redc_s2) a!4))))) (let ((a!6 (PSub (PAdd (PConst redc_s0) (PMul (PConst 4294967296) a!5)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) (eqP (PConst redc_subn_subfull) a!6)))))))) ; poly 907
(assert (let ((a!1 (PAdd (PConst redc_subn_intodigits_digit7) (PMul (PConst 4294967296) (PAdd (PConst redc_subn_intodigits_digit8) (PConst 0)))))) (let ((a!2 (PMul (PConst 4294967296) (PAdd (PConst redc_subn_intodigits_digit6) (PMul (PConst 4294967296) a!1))))) (let ((a!3 (PAdd (PConst redc_subn_intodigits_digit4) (PMul (PConst 4294967296) (PAdd (PConst redc_subn_intodigits_digit5) a!2))))) (let ((a!4 (PMul (PConst 4294967296) (PAdd (PConst redc_subn_intodigits_digit3) (PMul (PConst 4294967296) a!3))))) (let ((a!5 (PAdd (PConst redc_subn_intodigits_digit1) (PMul (PConst 4294967296) (PAdd (PConst redc_subn_intodigits_digit2) a!4))))) (eqP (PAdd (PConst redc_subn_intodigits_digit0) (PMul (PConst 4294967296) a!5)) (PConst redc_subn_subfull)))))))) ; poly 926
(assert (eqP (PConst out0) (PConst redc_subn_intodigits_digit0))) ; poly 927
(assert (eqP (PConst out1) (PConst redc_subn_intodigits_digit1))) ; poly 928
(assert (eqP (PConst out2) (PConst redc_subn_intodigits_digit2))) ; poly 929
(assert (eqP (PConst out3) (PConst redc_subn_intodigits_digit3))) ; poly 930
(assert (eqP (PConst out4) (PConst redc_subn_intodigits_digit4))) ; poly 931
(assert (eqP (PConst out5) (PConst redc_subn_intodigits_digit5))) ; poly 932
(assert (eqP (PConst out6) (PConst redc_subn_intodigits_digit6))) ; poly 933
(assert (eqP (PConst out7) (PConst redc_subn_intodigits_digit7))) ; poly 934
(assert (let ((a!1 (PAdd (PConst out6) (PMul (PConst 4294967296) (PAdd (PConst out7) (PConst 0))))) (a!6 (PAdd (PConst in14) (PMul (PConst 4294967296) (PAdd (PConst in15) (PConst 0)))))) (let ((a!2 (PMul (PConst 4294967296) (PAdd (PConst out5) (PMul (PConst 4294967296) a!1)))) (a!7 (PMul (PConst 4294967296) (PAdd (PConst in13) (PMul (PConst 4294967296) a!6))))) (let ((a!3 (PAdd (PConst out3) (PMul (PConst 4294967296) (PAdd (PConst out4) a!2)))) (a!8 (PAdd (PConst in11) (PMul (PConst 4294967296) (PAdd (PConst in12) a!7))))) (let ((a!4 (PMul (PConst 4294967296) (PAdd (PConst out2) (PMul (PConst 4294967296) a!3)))) (a!9 (PMul (PConst 4294967296) (PAdd (PConst in10) (PMul (PConst 4294967296) a!8))))) (let ((a!5 (PAdd (PConst out0) (PMul (PConst 4294967296) (PAdd (PConst out1) a!4)))) (a!10 (PAdd (PConst in8) (PMul (PConst 4294967296) (PAdd (PConst in9) a!9))))) (let ((a!11 (PMul (PConst 4294967296) (PAdd (PConst in7) (PMul (PConst 4294967296) a!10))))) (let ((a!12 (PAdd (PConst in5) (PMul (PConst 4294967296) (PAdd (PConst in6) a!11))))) (let ((a!13 (PMul (PConst 4294967296) (PAdd (PConst in4) (PMul (PConst 4294967296) a!12))))) (let ((a!14 (PAdd (PConst in2) (PMul (PConst 4294967296) (PAdd (PConst in3) a!13))))) (let ((a!15 (PMul (PConst 4294967296) (PAdd (PConst in1) (PMul (PConst 4294967296) a!14))))) (let ((a!16 (eqmodP1 a!5 (PMul (PAdd (PConst in0) a!15) (PConst 83234269598773950106014588724403805476263708192231729699013207990468273687512)) (PConst 104778105256203122476811608356217768784378415327527922373614250378319798225011)))) (not a!16))))))))))))) ; poly 935
(check-sat)
(exit)
