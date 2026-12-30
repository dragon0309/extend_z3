; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_3_64_64_system12.smt2
; conjuncts per class (total / with a copy / kept native / kept as copy): eq 0/0/0/0 mod 64/64/64/64 disj 0/0/0/0 neg 0/0/0/0 other 128/0/128/0; selectors 0
; field elements are Int constants in [0, p) with p = 3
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
(declare-fun x0 () Int)
(declare-fun x1 () Int)
(declare-fun x2 () Int)
(declare-fun x3 () Int)
(declare-fun x4 () Int)
(declare-fun x5 () Int)
(declare-fun x6 () Int)
(declare-fun x7 () Int)
(declare-fun x8 () Int)
(declare-fun x9 () Int)
(declare-fun x10 () Int)
(declare-fun x11 () Int)
(declare-fun x12 () Int)
(declare-fun x13 () Int)
(declare-fun x14 () Int)
(declare-fun x15 () Int)
(declare-fun x16 () Int)
(declare-fun x17 () Int)
(declare-fun x18 () Int)
(declare-fun x19 () Int)
(declare-fun x20 () Int)
(declare-fun x21 () Int)
(declare-fun x22 () Int)
(declare-fun x23 () Int)
(declare-fun x24 () Int)
(declare-fun x25 () Int)
(declare-fun x26 () Int)
(declare-fun x27 () Int)
(declare-fun x28 () Int)
(declare-fun x29 () Int)
(declare-fun x30 () Int)
(declare-fun x31 () Int)
(declare-fun x32 () Int)
(declare-fun x33 () Int)
(declare-fun x34 () Int)
(declare-fun x35 () Int)
(declare-fun x36 () Int)
(declare-fun x37 () Int)
(declare-fun x38 () Int)
(declare-fun x39 () Int)
(declare-fun x40 () Int)
(declare-fun x41 () Int)
(declare-fun x42 () Int)
(declare-fun x43 () Int)
(declare-fun x44 () Int)
(declare-fun x45 () Int)
(declare-fun x46 () Int)
(declare-fun x47 () Int)
(declare-fun x48 () Int)
(declare-fun x49 () Int)
(declare-fun x50 () Int)
(declare-fun x51 () Int)
(declare-fun x52 () Int)
(declare-fun x53 () Int)
(declare-fun x54 () Int)
(declare-fun x55 () Int)
(declare-fun x56 () Int)
(declare-fun x57 () Int)
(declare-fun x58 () Int)
(declare-fun x59 () Int)
(declare-fun x60 () Int)
(declare-fun x61 () Int)
(declare-fun x62 () Int)
(declare-fun x63 () Int)
; native part
(assert (>= x0 0)) ; native 0
(assert (< x0 3)) ; native 1
(assert (>= x1 0)) ; native 2
(assert (< x1 3)) ; native 3
(assert (>= x2 0)) ; native 4
(assert (< x2 3)) ; native 5
(assert (>= x3 0)) ; native 6
(assert (< x3 3)) ; native 7
(assert (>= x4 0)) ; native 8
(assert (< x4 3)) ; native 9
(assert (>= x5 0)) ; native 10
(assert (< x5 3)) ; native 11
(assert (>= x6 0)) ; native 12
(assert (< x6 3)) ; native 13
(assert (>= x7 0)) ; native 14
(assert (< x7 3)) ; native 15
(assert (>= x8 0)) ; native 16
(assert (< x8 3)) ; native 17
(assert (>= x9 0)) ; native 18
(assert (< x9 3)) ; native 19
(assert (>= x10 0)) ; native 20
(assert (< x10 3)) ; native 21
(assert (>= x11 0)) ; native 22
(assert (< x11 3)) ; native 23
(assert (>= x12 0)) ; native 24
(assert (< x12 3)) ; native 25
(assert (>= x13 0)) ; native 26
(assert (< x13 3)) ; native 27
(assert (>= x14 0)) ; native 28
(assert (< x14 3)) ; native 29
(assert (>= x15 0)) ; native 30
(assert (< x15 3)) ; native 31
(assert (>= x16 0)) ; native 32
(assert (< x16 3)) ; native 33
(assert (>= x17 0)) ; native 34
(assert (< x17 3)) ; native 35
(assert (>= x18 0)) ; native 36
(assert (< x18 3)) ; native 37
(assert (>= x19 0)) ; native 38
(assert (< x19 3)) ; native 39
(assert (>= x20 0)) ; native 40
(assert (< x20 3)) ; native 41
(assert (>= x21 0)) ; native 42
(assert (< x21 3)) ; native 43
(assert (>= x22 0)) ; native 44
(assert (< x22 3)) ; native 45
(assert (>= x23 0)) ; native 46
(assert (< x23 3)) ; native 47
(assert (>= x24 0)) ; native 48
(assert (< x24 3)) ; native 49
(assert (>= x25 0)) ; native 50
(assert (< x25 3)) ; native 51
(assert (>= x26 0)) ; native 52
(assert (< x26 3)) ; native 53
(assert (>= x27 0)) ; native 54
(assert (< x27 3)) ; native 55
(assert (>= x28 0)) ; native 56
(assert (< x28 3)) ; native 57
(assert (>= x29 0)) ; native 58
(assert (< x29 3)) ; native 59
(assert (>= x30 0)) ; native 60
(assert (< x30 3)) ; native 61
(assert (>= x31 0)) ; native 62
(assert (< x31 3)) ; native 63
(assert (>= x32 0)) ; native 64
(assert (< x32 3)) ; native 65
(assert (>= x33 0)) ; native 66
(assert (< x33 3)) ; native 67
(assert (>= x34 0)) ; native 68
(assert (< x34 3)) ; native 69
(assert (>= x35 0)) ; native 70
(assert (< x35 3)) ; native 71
(assert (>= x36 0)) ; native 72
(assert (< x36 3)) ; native 73
(assert (>= x37 0)) ; native 74
(assert (< x37 3)) ; native 75
(assert (>= x38 0)) ; native 76
(assert (< x38 3)) ; native 77
(assert (>= x39 0)) ; native 78
(assert (< x39 3)) ; native 79
(assert (>= x40 0)) ; native 80
(assert (< x40 3)) ; native 81
(assert (>= x41 0)) ; native 82
(assert (< x41 3)) ; native 83
(assert (>= x42 0)) ; native 84
(assert (< x42 3)) ; native 85
(assert (>= x43 0)) ; native 86
(assert (< x43 3)) ; native 87
(assert (>= x44 0)) ; native 88
(assert (< x44 3)) ; native 89
(assert (>= x45 0)) ; native 90
(assert (< x45 3)) ; native 91
(assert (>= x46 0)) ; native 92
(assert (< x46 3)) ; native 93
(assert (>= x47 0)) ; native 94
(assert (< x47 3)) ; native 95
(assert (>= x48 0)) ; native 96
(assert (< x48 3)) ; native 97
(assert (>= x49 0)) ; native 98
(assert (< x49 3)) ; native 99
(assert (>= x50 0)) ; native 100
(assert (< x50 3)) ; native 101
(assert (>= x51 0)) ; native 102
(assert (< x51 3)) ; native 103
(assert (>= x52 0)) ; native 104
(assert (< x52 3)) ; native 105
(assert (>= x53 0)) ; native 106
(assert (< x53 3)) ; native 107
(assert (>= x54 0)) ; native 108
(assert (< x54 3)) ; native 109
(assert (>= x55 0)) ; native 110
(assert (< x55 3)) ; native 111
(assert (>= x56 0)) ; native 112
(assert (< x56 3)) ; native 113
(assert (>= x57 0)) ; native 114
(assert (< x57 3)) ; native 115
(assert (>= x58 0)) ; native 116
(assert (< x58 3)) ; native 117
(assert (>= x59 0)) ; native 118
(assert (< x59 3)) ; native 119
(assert (>= x60 0)) ; native 120
(assert (< x60 3)) ; native 121
(assert (>= x61 0)) ; native 122
(assert (< x61 3)) ; native 123
(assert (>= x62 0)) ; native 124
(assert (< x62 3)) ; native 125
(assert (>= x63 0)) ; native 126
(assert (< x63 3)) ; native 127
(assert (= (mod (- (+ (* x0 x0 x9 x35 x35) (* x0 x0 x35 x35) (* x0 x9 x35 x35) (* 2 x0 x0 x9) (* x0 x35 x35) (* 2 x0 x0) (* 2 x0 x9) (* 2 x0)) 0) 3) 0)) ; native 128
(assert (= (mod (- (+ (* x0 x5 x14) (* x0 x14) (* 2 x5 x14) (* 2 x14)) 0) 3) 0)) ; native 129
(assert (= (mod (- x48 0) 3) 0)) ; native 130
(assert (= (mod (- (+ (* x18 x41) x18) 0) 3) 0)) ; native 131
(assert (= (mod (- (+ (* x10 x15 x15 x17 x17) (* 2 x10 x15 x15 x17) (* 2 x10 x15 x17 x17) (* x10 x15 x17)) 0) 3) 0)) ; native 132
(assert (= (mod (- (+ (* x19 x33 x33 x53) (* 2 x19 x33 x33) (* x19 x33 x53) (* x33 x33 x53) (* 2 x19 x33) (* 2 x33 x33) (* x33 x53) (* 2 x33)) 0) 3) 0)) ; native 133
(assert (= (mod (- (+ (* x8 x8 x30) (* 2 x8 x30)) 0) 3) 0)) ; native 134
(assert (= (mod (- (+ (* x12 x17 x35 x38 x38) (* 2 x12 x17 x35 x38) (* 2 x12 x17 x38 x38) (* 2 x17 x35 x38 x38) (* x12 x17 x38) (* x17 x35 x38) (* x17 x38 x38) (* 2 x17 x38)) 0) 3) 0)) ; native 135
(assert (= (mod (- (+ x50 1) 0) 3) 0)) ; native 136
(assert (= (mod (- (+ x3 2) 0) 3) 0)) ; native 137
(assert (= (mod (- (+ (* x21 x58 x58 x60 x60) (* 2 x21 x58 x58 x60) (* 2 x21 x58 x60 x60) (* x21 x58 x60)) 0) 3) 0)) ; native 138
(assert (= (mod (- x61 0) 3) 0)) ; native 139
(assert (= (mod (- (+ (* x5 x16 x16 x27 x27 x57) (* x5 x16 x16 x27 x27) (* 2 x5 x16 x16 x27 x57) (* 2 x16 x16 x27 x27 x57) (* 2 x5 x16 x16 x27) (* 2 x16 x16 x27 x27) (* x16 x16 x27 x57) (* 2 x5 x27 x27 x57) (* x16 x16 x27) (* 2 x5 x27 x27) (* x5 x27 x57) (* x27 x27 x57) (* x5 x27) (* x27 x27) (* 2 x27 x57) (* 2 x27)) 0) 3) 0)) ; native 140
(assert (= (mod (- (+ (* x18 x18 x32 x32 x42 x42) (* 2 x18 x18 x32 x32 x42) (* 2 x18 x18 x32 x42 x42) (* 2 x18 x32 x32 x42 x42) (* x18 x18 x32 x42) (* x18 x32 x32 x42) (* x18 x32 x42 x42) (* 2 x18 x32 x42)) 0) 3) 0)) ; native 141
(assert (= (mod (- (+ (* x16 x16) 2) 0) 3) 0)) ; native 142
(assert (= (mod (- (+ (* x15 x38 x38 x46) (* x15 x38 x38) (* x15 x38 x46) (* x15 x38)) 0) 3) 0)) ; native 143
(assert (= (mod (- (+ (* x42 x42 x62) (* 2 x42 x42) (* x42 x62) (* 2 x42)) 0) 3) 0)) ; native 144
(assert (= (mod (- (+ (* x13 x13) 2) 0) 3) 0)) ; native 145
(assert (= (mod (- (+ x48 1) 0) 3) 0)) ; native 146
(assert (= (mod (- (+ (* x0 x0 x30 x44 x44) (* x0 x0 x30 x44) (* 2 x0 x0 x44 x44) (* 2 x0 x30 x44 x44) (* 2 x0 x0 x44) (* 2 x0 x30 x44) (* x0 x44 x44) (* x0 x44)) 0) 3) 0)) ; native 147
(assert (= (mod (- (+ (* x22 x22 x60 x60) (* x22 x60 x60) (* 2 x22 x22) (* 2 x22)) 0) 3) 0)) ; native 148
(assert (= (mod (- (+ (* x10 x21 x50 x50) (* x10 x50 x50) (* x21 x50 x50) (* 2 x10 x21) (* x50 x50) (* 2 x10) (* 2 x21) 2) 0) 3) 0)) ; native 149
(assert (= (mod (- (+ (* x7 x35 x35) (* 2 x7 x35)) 0) 3) 0)) ; native 150
(assert (= (mod (- (+ (* x6 x6 x26 x26 x54 x54) (* x6 x6 x26 x26 x54) (* x6 x26 x26 x54 x54) (* x6 x26 x26 x54) (* 2 x6 x6 x54 x54) (* 2 x6 x6 x54) (* 2 x6 x54 x54) (* 2 x6 x54)) 0) 3) 0)) ; native 151
(assert (= (mod (- (+ (* x2 x2) 2) 0) 3) 0)) ; native 152
(assert (= (mod (- (+ (* x18 x18 x44 x44 x53 x53) (* 2 x18 x18 x44 x44) (* 2 x18 x18 x53 x53) (* 2 x44 x44 x53 x53) (* x18 x18) (* x44 x44) (* x53 x53) 2) 0) 3) 0)) ; native 153
(assert (= (mod (- (+ (* x32 x32 x36 x36 x54) (* x32 x32 x36 x36) (* x32 x32 x36 x54) (* x32 x36 x36 x54) (* x32 x32 x36) (* x32 x36 x36) (* x32 x36 x54) (* x32 x36)) 0) 3) 0)) ; native 154
(assert (= (mod (- (+ (* x11 x11 x26 x29 x30) (* x11 x11 x26 x29) (* 2 x11 x11 x26 x30) (* 2 x11 x11 x29 x30) (* 2 x11 x11 x26) (* 2 x11 x11 x29) (* x11 x11 x30) (* 2 x26 x29 x30) (* x11 x11) (* 2 x26 x29) (* x26 x30) (* x29 x30) x26 x29 (* 2 x30) 2) 0) 3) 0)) ; native 155
(assert (= (mod (- (+ (* x50 x50) (* 2 x50)) 0) 3) 0)) ; native 156
(assert (= (mod (- (+ (* x5 x5 x35 x35 x39 x39 x45) (* x5 x5 x35 x35 x39 x39) (* x5 x5 x35 x35 x39 x45) (* x5 x5 x35 x35 x39) (* 2 x5 x5 x39 x39 x45) (* 2 x35 x35 x39 x39 x45) (* 2 x5 x5 x39 x39) (* 2 x35 x35 x39 x39) (* 2 x5 x5 x39 x45) (* 2 x35 x35 x39 x45) (* 2 x5 x5 x39) (* 2 x35 x35 x39) (* x39 x39 x45) (* x39 x39) (* x39 x45) x39) 0) 3) 0)) ; native 157
(assert (= (mod (- (+ (* x30 x30 x58) (* 2 x30 x30) (* 2 x58) 1) 0) 3) 0)) ; native 158
(assert (= (mod (- (+ x53 1) 0) 3) 0)) ; native 159
(assert (= (mod (- (+ (* x4 x23 x40 x40 x41 x41) (* x4 x23 x40 x40 x41) (* 2 x4 x23 x40 x41 x41) (* x4 x40 x40 x41 x41) (* x23 x40 x40 x41 x41) (* 2 x4 x23 x40 x41) (* x4 x40 x40 x41) (* x23 x40 x40 x41) (* 2 x4 x40 x41 x41) (* 2 x23 x40 x41 x41) (* x40 x40 x41 x41) (* 2 x4 x40 x41) (* 2 x23 x40 x41) (* x40 x40 x41) (* 2 x40 x41 x41) (* 2 x40 x41)) 0) 3) 0)) ; native 160
(assert (= (mod (- (+ (* x28 x28 x39 x39 x40 x40 x57 x57) (* 2 x28 x28 x39 x39 x40 x40 x57) (* 2 x28 x28 x39 x40 x40 x57 x57) (* x28 x28 x39 x40 x40 x57) (* 2 x28 x28 x39 x39 x57 x57) (* 2 x39 x39 x40 x40 x57 x57) (* x28 x28 x39 x39 x57) (* x39 x39 x40 x40 x57) (* x28 x28 x39 x57 x57) (* x39 x40 x40 x57 x57) (* 2 x28 x28 x39 x57) (* 2 x39 x40 x40 x57) (* x39 x39 x57 x57) (* 2 x39 x39 x57) (* 2 x39 x57 x57) (* x39 x57)) 0) 3) 0)) ; native 161
(assert (= (mod (- (+ (* x11 x11 x21 x25 x25 x27) (* 2 x11 x11 x21 x25 x25) (* x11 x11 x21 x25 x27) (* x11 x21 x25 x25 x27) (* 2 x11 x11 x21 x25) (* 2 x11 x21 x25 x25) (* x11 x21 x25 x27) (* 2 x11 x21 x25)) 0) 3) 0)) ; native 162
(assert (= (mod (- (+ (* x43 x43 x54 x54) (* 2 x43 x43 x54) (* 2 x54 x54) x54) 0) 3) 0)) ; native 163
(assert (= (mod (- (+ (* x0 x5 x5 x20 x20 x47 x47) (* x0 x5 x5 x20 x20 x47) (* 2 x0 x5 x20 x20 x47 x47) (* 2 x0 x5 x20 x20 x47) (* 2 x0 x5 x5 x47 x47) (* 2 x0 x5 x5 x47) (* x0 x5 x47 x47) (* x0 x5 x47)) 0) 3) 0)) ; native 164
(assert (= (mod (- (+ (* x25 x25 x57) (* 2 x25 x25) (* 2 x25 x57) x25) 0) 3) 0)) ; native 165
(assert (= (mod (- (+ (* x30 x30 x46 x46 x47 x47 x50 x50) (* 2 x30 x30 x46 x47 x47 x50 x50) (* 2 x30 x46 x46 x47 x47 x50 x50) (* 2 x30 x30 x46 x46 x47 x47) (* 2 x30 x30 x46 x46 x50 x50) (* x30 x46 x47 x47 x50 x50) (* x30 x30 x46 x47 x47) (* x30 x46 x46 x47 x47) (* x30 x30 x46 x50 x50) (* x30 x46 x46 x50 x50) (* x30 x30 x46 x46) (* 2 x30 x46 x47 x47) (* 2 x30 x46 x50 x50) (* 2 x30 x30 x46) (* 2 x30 x46 x46) (* x30 x46)) 0) 3) 0)) ; native 166
(assert (= (mod (- (+ (* x2 x2 x24 x24 x61 x61) (* x2 x24 x24 x61 x61) (* 2 x2 x2 x24 x24) (* 2 x2 x2 x61 x61) (* 2 x2 x24 x24) (* 2 x2 x61 x61) (* x2 x2) x2) 0) 3) 0)) ; native 167
(assert (= (mod (- (+ (* x14 x14 x33 x34 x34 x53 x53) (* 2 x14 x14 x33 x34 x34 x53) (* 2 x14 x14 x33 x34 x53 x53) (* 2 x14 x14 x34 x34 x53 x53) (* x14 x14 x33 x34 x53) (* x14 x14 x34 x34 x53) (* x14 x14 x34 x53 x53) (* 2 x33 x34 x34 x53 x53) (* 2 x14 x14 x34 x53) (* x33 x34 x34 x53) (* x33 x34 x53 x53) (* x34 x34 x53 x53) (* 2 x33 x34 x53) (* 2 x34 x34 x53) (* 2 x34 x53 x53) (* x34 x53)) 0) 3) 0)) ; native 168
(assert (= (mod (- (+ x21 1) 0) 3) 0)) ; native 169
(assert (= (mod (- (+ (* x20 x20 x39 x45 x45) (* 2 x20 x20 x39 x45) (* x20 x39 x45 x45) (* 2 x20 x39 x45)) 0) 3) 0)) ; native 170
(assert (= (mod (- (+ (* x23 x23) x23) 0) 3) 0)) ; native 171
(assert (= (mod (- (+ (* x16 x16 x51 x52 x52 x60) (* x16 x16 x51 x52 x52) (* 2 x16 x16 x51 x52 x60) (* x16 x16 x52 x52 x60) (* 2 x16 x16 x51 x52) (* x16 x16 x52 x52) (* 2 x16 x16 x52 x60) (* 2 x51 x52 x52 x60) (* 2 x16 x16 x52) (* 2 x51 x52 x52) (* x51 x52 x60) (* 2 x52 x52 x60) (* x51 x52) (* 2 x52 x52) (* x52 x60) x52) 0) 3) 0)) ; native 172
(assert (= (mod (- (* x32 x35) 0) 3) 0)) ; native 173
(assert (= (mod (- (+ (* x43 x43) (* 2 x43)) 0) 3) 0)) ; native 174
(assert (= (mod (- (+ (* x16 x16 x56 x56) (* 2 x16 x16 x56) (* 2 x56 x56) x56) 0) 3) 0)) ; native 175
(assert (= (mod (- (+ (* x16 x16 x39 x39) (* x16 x39 x39) (* 2 x16 x16) (* 2 x16)) 0) 3) 0)) ; native 176
(assert (= (mod (- (+ (* x46 x46) x46) 0) 3) 0)) ; native 177
(assert (= (mod (- (+ (* x57 x63 x63) (* 2 x57 x63) (* 2 x63 x63) x63) 0) 3) 0)) ; native 178
(assert (= (mod (- (+ (* x12 x17 x34 x34) (* x12 x17 x34) (* x12 x34 x34) (* x12 x34)) 0) 3) 0)) ; native 179
(assert (= (mod (- (+ (* x8 x8 x26 x31 x35 x35) (* x8 x8 x26 x31 x35) (* x8 x8 x26 x35 x35) (* 2 x8 x26 x31 x35 x35) (* x8 x8 x26 x35) (* 2 x8 x26 x31 x35) (* 2 x8 x26 x35 x35) (* 2 x8 x26 x35)) 0) 3) 0)) ; native 180
(assert (= (mod (- (+ (* x40 x40 x50) (* x40 x40) (* 2 x50) 2) 0) 3) 0)) ; native 181
(assert (= (mod (- (+ (* x26 x46) (* 2 x26)) 0) 3) 0)) ; native 182
(assert (= (mod (- x57 0) 3) 0)) ; native 183
(assert (= (mod (- (+ (* x15 x25 x25 x37 x40 x40) (* 2 x15 x25 x25 x40 x40) (* 2 x15 x25 x37 x40 x40) (* x25 x25 x37 x40 x40) (* 2 x15 x25 x25 x37) (* x15 x25 x40 x40) (* 2 x25 x25 x40 x40) (* 2 x25 x37 x40 x40) (* x15 x25 x25) (* x15 x25 x37) (* 2 x25 x25 x37) (* x25 x40 x40) (* 2 x15 x25) (* x25 x25) (* x25 x37) (* 2 x25)) 0) 3) 0)) ; native 184
(assert (= (mod (- (+ (* x41 x45 x45) (* 2 x41)) 0) 3) 0)) ; native 185
(assert (= (mod (- (+ (* x0 x0 x33 x33 x47 x47 x54 x54) (* 2 x0 x0 x33 x33 x47 x47 x54) (* 2 x0 x0 x33 x33 x47 x54 x54) (* x0 x0 x33 x47 x47 x54 x54) (* x0 x33 x33 x47 x47 x54 x54) (* x0 x0 x33 x33 x47 x54) (* 2 x0 x0 x33 x47 x47 x54) (* 2 x0 x33 x33 x47 x47 x54) (* 2 x0 x0 x33 x47 x54 x54) (* 2 x0 x33 x33 x47 x54 x54) (* x0 x33 x47 x47 x54 x54) (* x0 x0 x33 x47 x54) (* x0 x33 x33 x47 x54) (* 2 x0 x33 x47 x47 x54) (* 2 x0 x33 x47 x54 x54) (* x0 x33 x47 x54)) 0) 3) 0)) ; native 186
(assert (= (mod (- (+ (* x1 x9 x38) (* 2 x1 x38) (* x9 x38) (* 2 x38)) 0) 3) 0)) ; native 187
(assert (= (mod (- (+ x12 2) 0) 3) 0)) ; native 188
(assert (= (mod (- (+ (* x21 x38 x45 x45 x49) (* x21 x38 x45 x45) (* x21 x38 x45 x49) (* 2 x21 x45 x45 x49) (* x38 x45 x45 x49) (* x21 x38 x45) (* 2 x21 x45 x45) (* x38 x45 x45) (* 2 x21 x45 x49) (* x38 x45 x49) (* 2 x45 x45 x49) (* 2 x21 x45) (* x38 x45) (* 2 x45 x45) (* 2 x45 x49) (* 2 x45)) 0) 3) 0)) ; native 189
(assert (= (mod (- (+ (* x49 x55 x56 x56) (* 2 x49 x55)) 0) 3) 0)) ; native 190
(assert (= (mod (- (+ (* x0 x42 x42 x49) (* 2 x0 x42 x49)) 0) 3) 0)) ; native 191
; algebraic part
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x9)) (PConst x35)) (PConst x35)) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x35)) (PConst x35))) (PMul (PMul (PMul (PConst x0) (PConst x9)) (PConst x35)) (PConst x35))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x9))) (PMul (PMul (PConst x0) (PConst x35)) (PConst x35))) (PMul (PMul (PConst 2) (PConst x0)) (PConst x0))) (PMul (PMul (PConst 2) (PConst x0)) (PConst x9))) (PMul (PConst 2) (PConst x0))) (PConst 0) (PConst 3))) ; poly 128
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x0) (PConst x5)) (PConst x14)) (PMul (PConst x0) (PConst x14))) (PMul (PMul (PConst 2) (PConst x5)) (PConst x14))) (PMul (PConst 2) (PConst x14))) (PConst 0) (PConst 3))) ; poly 129
(assert (eqmodP1 (PConst x48) (PConst 0) (PConst 3))) ; poly 130
(assert (eqmodP1 (PAdd (PMul (PConst x18) (PConst x41)) (PConst x18)) (PConst 0) (PConst 3))) ; poly 131
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x10) (PConst x15)) (PConst x15)) (PConst x17)) (PConst x17)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x15)) (PConst x15)) (PConst x17))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x15)) (PConst x17)) (PConst x17))) (PMul (PMul (PConst x10) (PConst x15)) (PConst x17))) (PConst 0) (PConst 3))) ; poly 132
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x19) (PConst x33)) (PConst x33)) (PConst x53)) (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x33)) (PConst x33))) (PMul (PMul (PConst x19) (PConst x33)) (PConst x53))) (PMul (PMul (PConst x33) (PConst x33)) (PConst x53))) (PMul (PMul (PConst 2) (PConst x19)) (PConst x33))) (PMul (PMul (PConst 2) (PConst x33)) (PConst x33))) (PMul (PConst x33) (PConst x53))) (PMul (PConst 2) (PConst x33))) (PConst 0) (PConst 3))) ; poly 133
(assert (eqmodP1 (PAdd (PMul (PMul (PConst x8) (PConst x8)) (PConst x30)) (PMul (PMul (PConst 2) (PConst x8)) (PConst x30))) (PConst 0) (PConst 3))) ; poly 134
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x12) (PConst x17)) (PConst x35)) (PConst x38)) (PConst x38)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x17)) (PConst x35)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x17)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x35)) (PConst x38)) (PConst x38))) (PMul (PMul (PConst x12) (PConst x17)) (PConst x38))) (PMul (PMul (PConst x17) (PConst x35)) (PConst x38))) (PMul (PMul (PConst x17) (PConst x38)) (PConst x38))) (PMul (PMul (PConst 2) (PConst x17)) (PConst x38))) (PConst 0) (PConst 3))) ; poly 135
(assert (eqmodP1 (PAdd (PConst x50) (PConst 1)) (PConst 0) (PConst 3))) ; poly 136
(assert (eqmodP1 (PAdd (PConst x3) (PConst 2)) (PConst 0) (PConst 3))) ; poly 137
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x21) (PConst x58)) (PConst x58)) (PConst x60)) (PConst x60)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x58)) (PConst x58)) (PConst x60))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x58)) (PConst x60)) (PConst x60))) (PMul (PMul (PConst x21) (PConst x58)) (PConst x60))) (PConst 0) (PConst 3))) ; poly 138
(assert (eqmodP1 (PConst x61) (PConst 0) (PConst 3))) ; poly 139
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x16)) (PConst x16)) (PConst x27)) (PConst x27)) (PConst x57)) (PMul (PMul (PMul (PMul (PConst x5) (PConst x16)) (PConst x16)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x16)) (PConst x16)) (PConst x27)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x27)) (PConst x27)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x16)) (PConst x16)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x27)) (PConst x27))) (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x27)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x27)) (PConst x27)) (PConst x57))) (PMul (PMul (PConst x16) (PConst x16)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x27)) (PConst x27))) (PMul (PMul (PConst x5) (PConst x27)) (PConst x57))) (PMul (PMul (PConst x27) (PConst x27)) (PConst x57))) (PMul (PConst x5) (PConst x27))) (PMul (PConst x27) (PConst x27))) (PMul (PMul (PConst 2) (PConst x27)) (PConst x57))) (PMul (PConst 2) (PConst x27))) (PConst 0) (PConst 3))) ; poly 140
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x32)) (PConst x32)) (PConst x42)) (PConst x42)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x32)) (PConst x32)) (PConst x42))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x32)) (PConst x42)) (PConst x42))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x32)) (PConst x32)) (PConst x42)) (PConst x42))) (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x32)) (PConst x42))) (PMul (PMul (PMul (PConst x18) (PConst x32)) (PConst x32)) (PConst x42))) (PMul (PMul (PMul (PConst x18) (PConst x32)) (PConst x42)) (PConst x42))) (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x32)) (PConst x42))) (PConst 0) (PConst 3))) ; poly 141
(assert (eqmodP1 (PAdd (PMul (PConst x16) (PConst x16)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 142
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x15) (PConst x38)) (PConst x38)) (PConst x46)) (PMul (PMul (PConst x15) (PConst x38)) (PConst x38))) (PMul (PMul (PConst x15) (PConst x38)) (PConst x46))) (PMul (PConst x15) (PConst x38))) (PConst 0) (PConst 3))) ; poly 143
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x42) (PConst x42)) (PConst x62)) (PMul (PMul (PConst 2) (PConst x42)) (PConst x42))) (PMul (PConst x42) (PConst x62))) (PMul (PConst 2) (PConst x42))) (PConst 0) (PConst 3))) ; poly 144
(assert (eqmodP1 (PAdd (PMul (PConst x13) (PConst x13)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 145
(assert (eqmodP1 (PAdd (PConst x48) (PConst 1)) (PConst 0) (PConst 3))) ; poly 146
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x30)) (PConst x44)) (PConst x44)) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x30)) (PConst x44))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x44)) (PConst x44))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x30)) (PConst x44)) (PConst x44))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x44))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x30)) (PConst x44))) (PMul (PMul (PConst x0) (PConst x44)) (PConst x44))) (PMul (PConst x0) (PConst x44))) (PConst 0) (PConst 3))) ; poly 147
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x22) (PConst x22)) (PConst x60)) (PConst x60)) (PMul (PMul (PConst x22) (PConst x60)) (PConst x60))) (PMul (PMul (PConst 2) (PConst x22)) (PConst x22))) (PMul (PConst 2) (PConst x22))) (PConst 0) (PConst 3))) ; poly 148
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x10) (PConst x21)) (PConst x50)) (PConst x50)) (PMul (PMul (PConst x10) (PConst x50)) (PConst x50))) (PMul (PMul (PConst x21) (PConst x50)) (PConst x50))) (PMul (PMul (PConst 2) (PConst x10)) (PConst x21))) (PMul (PConst x50) (PConst x50))) (PMul (PConst 2) (PConst x10))) (PMul (PConst 2) (PConst x21))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 149
(assert (eqmodP1 (PAdd (PMul (PMul (PConst x7) (PConst x35)) (PConst x35)) (PMul (PMul (PConst 2) (PConst x7)) (PConst x35))) (PConst 0) (PConst 3))) ; poly 150
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x6) (PConst x6)) (PConst x26)) (PConst x26)) (PConst x54)) (PConst x54)) (PMul (PMul (PMul (PMul (PConst x6) (PConst x6)) (PConst x26)) (PConst x26)) (PConst x54))) (PMul (PMul (PMul (PMul (PConst x6) (PConst x26)) (PConst x26)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PConst x6) (PConst x26)) (PConst x26)) (PConst x54))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x6)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x6)) (PConst x54))) (PMul (PMul (PMul (PConst 2) (PConst x6)) (PConst x54)) (PConst x54))) (PMul (PMul (PConst 2) (PConst x6)) (PConst x54))) (PConst 0) (PConst 3))) ; poly 151
(assert (eqmodP1 (PAdd (PMul (PConst x2) (PConst x2)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 152
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x44)) (PConst x44)) (PConst x53)) (PConst x53)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x44)) (PConst x44))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x44)) (PConst x44)) (PConst x53)) (PConst x53))) (PMul (PConst x18) (PConst x18))) (PMul (PConst x44) (PConst x44))) (PMul (PConst x53) (PConst x53))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 153
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x32) (PConst x32)) (PConst x36)) (PConst x36)) (PConst x54)) (PMul (PMul (PMul (PConst x32) (PConst x32)) (PConst x36)) (PConst x36))) (PMul (PMul (PMul (PConst x32) (PConst x32)) (PConst x36)) (PConst x54))) (PMul (PMul (PMul (PConst x32) (PConst x36)) (PConst x36)) (PConst x54))) (PMul (PMul (PConst x32) (PConst x32)) (PConst x36))) (PMul (PMul (PConst x32) (PConst x36)) (PConst x36))) (PMul (PMul (PConst x32) (PConst x36)) (PConst x54))) (PMul (PConst x32) (PConst x36))) (PConst 0) (PConst 3))) ; poly 154
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x26)) (PConst x29)) (PConst x30)) (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x26)) (PConst x29))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x26)) (PConst x30))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x29)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x26))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x29))) (PMul (PMul (PConst x11) (PConst x11)) (PConst x30))) (PMul (PMul (PMul (PConst 2) (PConst x26)) (PConst x29)) (PConst x30))) (PMul (PConst x11) (PConst x11))) (PMul (PMul (PConst 2) (PConst x26)) (PConst x29))) (PMul (PConst x26) (PConst x30))) (PMul (PConst x29) (PConst x30))) (PConst x26)) (PConst x29)) (PMul (PConst 2) (PConst x30))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 155
(assert (eqmodP1 (PAdd (PMul (PConst x50) (PConst x50)) (PMul (PConst 2) (PConst x50))) (PConst 0) (PConst 3))) ; poly 156
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x39)) (PConst x45)) (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x39))) (PMul (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x35)) (PConst x35)) (PConst x39))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x5)) (PConst x39)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x5)) (PConst x39)) (PConst x39))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x39))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x5)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x35)) (PConst x35)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x5)) (PConst x39))) (PMul (PMul (PMul (PConst 2) (PConst x35)) (PConst x35)) (PConst x39))) (PMul (PMul (PConst x39) (PConst x39)) (PConst x45))) (PMul (PConst x39) (PConst x39))) (PMul (PConst x39) (PConst x45))) (PConst x39)) (PConst 0) (PConst 3))) ; poly 157
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x30) (PConst x30)) (PConst x58)) (PMul (PMul (PConst 2) (PConst x30)) (PConst x30))) (PMul (PConst 2) (PConst x58))) (PConst 1)) (PConst 0) (PConst 3))) ; poly 158
(assert (eqmodP1 (PAdd (PConst x53) (PConst 1)) (PConst 0) (PConst 3))) ; poly 159
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x4) (PConst x23)) (PConst x40)) (PConst x40)) (PConst x41)) (PConst x41)) (PMul (PMul (PMul (PMul (PConst x4) (PConst x23)) (PConst x40)) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x23)) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst x4) (PConst x40)) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst x23) (PConst x40)) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x23)) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PConst x4) (PConst x40)) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PConst x23) (PConst x40)) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x23)) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst x40) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x23)) (PConst x40)) (PConst x41))) (PMul (PMul (PConst x40) (PConst x40)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x40)) (PConst x41)) (PConst x41))) (PMul (PMul (PConst 2) (PConst x40)) (PConst x41))) (PConst 0) (PConst 3))) ; poly 160
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x39)) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57)) (PConst x57)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x28)) (PConst x39)) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x28)) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x28)) (PConst x39)) (PConst x39)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x39)) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x39)) (PConst x39)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x39) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x39)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x39) (PConst x40)) (PConst x40)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x28)) (PConst x39)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x39)) (PConst x40)) (PConst x40)) (PConst x57))) (PMul (PMul (PMul (PConst x39) (PConst x39)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PConst 2) (PConst x39)) (PConst x39)) (PConst x57))) (PMul (PMul (PMul (PConst 2) (PConst x39)) (PConst x57)) (PConst x57))) (PMul (PConst x39) (PConst x57))) (PConst 0) (PConst 3))) ; poly 161
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x27)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x21)) (PConst x25)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x21)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst x11) (PConst x21)) (PConst x25)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x21)) (PConst x25))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x21)) (PConst x25)) (PConst x25))) (PMul (PMul (PMul (PConst x11) (PConst x21)) (PConst x25)) (PConst x27))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x21)) (PConst x25))) (PConst 0) (PConst 3))) ; poly 162
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x43) (PConst x43)) (PConst x54)) (PConst x54)) (PMul (PMul (PMul (PConst 2) (PConst x43)) (PConst x43)) (PConst x54))) (PMul (PMul (PConst 2) (PConst x54)) (PConst x54))) (PConst x54)) (PConst 0) (PConst 3))) ; poly 163
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x5)) (PConst x5)) (PConst x20)) (PConst x20)) (PConst x47)) (PConst x47)) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x5)) (PConst x5)) (PConst x20)) (PConst x20)) (PConst x47))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x5)) (PConst x20)) (PConst x20)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x5)) (PConst x20)) (PConst x20)) (PConst x47))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x5)) (PConst x5)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x5)) (PConst x5)) (PConst x47))) (PMul (PMul (PMul (PConst x0) (PConst x5)) (PConst x47)) (PConst x47))) (PMul (PMul (PConst x0) (PConst x5)) (PConst x47))) (PConst 0) (PConst 3))) ; poly 164
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x25) (PConst x25)) (PConst x57)) (PMul (PMul (PConst 2) (PConst x25)) (PConst x25))) (PMul (PMul (PConst 2) (PConst x25)) (PConst x57))) (PConst x25)) (PConst 0) (PConst 3))) ; poly 165
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x30) (PConst x30)) (PConst x46)) (PConst x46)) (PConst x47)) (PConst x47)) (PConst x50)) (PConst x50)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x30)) (PConst x46)) (PConst x47)) (PConst x47)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x46)) (PConst x46)) (PConst x47)) (PConst x47)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x30)) (PConst x46)) (PConst x46)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x30)) (PConst x46)) (PConst x46)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PMul (PMul (PConst x30) (PConst x46)) (PConst x47)) (PConst x47)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst x30) (PConst x30)) (PConst x46)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PConst x30) (PConst x46)) (PConst x46)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PConst x30) (PConst x30)) (PConst x46)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst x30) (PConst x46)) (PConst x46)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PConst x30) (PConst x30)) (PConst x46)) (PConst x46))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x46)) (PConst x47)) (PConst x47))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x46)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x30)) (PConst x46))) (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x46)) (PConst x46))) (PMul (PConst x30) (PConst x46))) (PConst 0) (PConst 3))) ; poly 166
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x24)) (PConst x24)) (PConst x61)) (PConst x61)) (PMul (PMul (PMul (PMul (PConst x2) (PConst x24)) (PConst x24)) (PConst x61)) (PConst x61))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x2)) (PConst x61)) (PConst x61))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x24)) (PConst x24))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x61)) (PConst x61))) (PMul (PConst x2) (PConst x2))) (PConst x2)) (PConst 0) (PConst 3))) ; poly 167
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x33)) (PConst x34)) (PConst x34)) (PConst x53)) (PConst x53)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x33)) (PConst x34)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x33)) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x34)) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x33)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x34)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x33)) (PConst x34)) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PConst x33) (PConst x34)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PConst x33) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PConst x34) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x33)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x34)) (PConst x34)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x34)) (PConst x53)) (PConst x53))) (PMul (PConst x34) (PConst x53))) (PConst 0) (PConst 3))) ; poly 168
(assert (eqmodP1 (PAdd (PConst x21) (PConst 1)) (PConst 0) (PConst 3))) ; poly 169
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x20) (PConst x20)) (PConst x39)) (PConst x45)) (PConst x45)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x20)) (PConst x39)) (PConst x45))) (PMul (PMul (PMul (PConst x20) (PConst x39)) (PConst x45)) (PConst x45))) (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x39)) (PConst x45))) (PConst 0) (PConst 3))) ; poly 170
(assert (eqmodP1 (PAdd (PMul (PConst x23) (PConst x23)) (PConst x23)) (PConst 0) (PConst 3))) ; poly 171
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x51)) (PConst x52)) (PConst x52)) (PConst x60)) (PMul (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x51)) (PConst x52)) (PConst x52))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x51)) (PConst x52)) (PConst x60))) (PMul (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x52)) (PConst x52)) (PConst x60))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x51)) (PConst x52))) (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x52)) (PConst x52))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x52)) (PConst x60))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x51)) (PConst x52)) (PConst x52)) (PConst x60))) (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x52))) (PMul (PMul (PMul (PConst 2) (PConst x51)) (PConst x52)) (PConst x52))) (PMul (PMul (PConst x51) (PConst x52)) (PConst x60))) (PMul (PMul (PMul (PConst 2) (PConst x52)) (PConst x52)) (PConst x60))) (PMul (PConst x51) (PConst x52))) (PMul (PMul (PConst 2) (PConst x52)) (PConst x52))) (PMul (PConst x52) (PConst x60))) (PConst x52)) (PConst 0) (PConst 3))) ; poly 172
(assert (eqmodP1 (PMul (PConst x32) (PConst x35)) (PConst 0) (PConst 3))) ; poly 173
(assert (eqmodP1 (PAdd (PMul (PConst x43) (PConst x43)) (PMul (PConst 2) (PConst x43))) (PConst 0) (PConst 3))) ; poly 174
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x56)) (PConst x56)) (PMul (PMul (PMul (PConst 2) (PConst x16)) (PConst x16)) (PConst x56))) (PMul (PMul (PConst 2) (PConst x56)) (PConst x56))) (PConst x56)) (PConst 0) (PConst 3))) ; poly 175
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x16) (PConst x16)) (PConst x39)) (PConst x39)) (PMul (PMul (PConst x16) (PConst x39)) (PConst x39))) (PMul (PMul (PConst 2) (PConst x16)) (PConst x16))) (PMul (PConst 2) (PConst x16))) (PConst 0) (PConst 3))) ; poly 176
(assert (eqmodP1 (PAdd (PMul (PConst x46) (PConst x46)) (PConst x46)) (PConst 0) (PConst 3))) ; poly 177
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x57) (PConst x63)) (PConst x63)) (PMul (PMul (PConst 2) (PConst x57)) (PConst x63))) (PMul (PMul (PConst 2) (PConst x63)) (PConst x63))) (PConst x63)) (PConst 0) (PConst 3))) ; poly 178
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x12) (PConst x17)) (PConst x34)) (PConst x34)) (PMul (PMul (PConst x12) (PConst x17)) (PConst x34))) (PMul (PMul (PConst x12) (PConst x34)) (PConst x34))) (PMul (PConst x12) (PConst x34))) (PConst 0) (PConst 3))) ; poly 179
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x26)) (PConst x31)) (PConst x35)) (PConst x35)) (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x26)) (PConst x31)) (PConst x35))) (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x26)) (PConst x35)) (PConst x35))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x26)) (PConst x31)) (PConst x35)) (PConst x35))) (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x26)) (PConst x35))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x26)) (PConst x31)) (PConst x35))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x26)) (PConst x35)) (PConst x35))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x26)) (PConst x35))) (PConst 0) (PConst 3))) ; poly 180
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x40) (PConst x40)) (PConst x50)) (PMul (PConst x40) (PConst x40))) (PMul (PConst 2) (PConst x50))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 181
(assert (eqmodP1 (PAdd (PMul (PConst x26) (PConst x46)) (PMul (PConst 2) (PConst x26))) (PConst 0) (PConst 3))) ; poly 182
(assert (eqmodP1 (PConst x57) (PConst 0) (PConst 3))) ; poly 183
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x15) (PConst x25)) (PConst x25)) (PConst x37)) (PConst x40)) (PConst x40)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x25)) (PConst x25)) (PConst x40)) (PConst x40))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x25)) (PConst x37)) (PConst x40)) (PConst x40))) (PMul (PMul (PMul (PMul (PConst x25) (PConst x25)) (PConst x37)) (PConst x40)) (PConst x40))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x25)) (PConst x25)) (PConst x37))) (PMul (PMul (PMul (PConst x15) (PConst x25)) (PConst x40)) (PConst x40))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x25)) (PConst x25)) (PConst x40)) (PConst x40))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x25)) (PConst x37)) (PConst x40)) (PConst x40))) (PMul (PMul (PConst x15) (PConst x25)) (PConst x25))) (PMul (PMul (PConst x15) (PConst x25)) (PConst x37))) (PMul (PMul (PMul (PConst 2) (PConst x25)) (PConst x25)) (PConst x37))) (PMul (PMul (PConst x25) (PConst x40)) (PConst x40))) (PMul (PMul (PConst 2) (PConst x15)) (PConst x25))) (PMul (PConst x25) (PConst x25))) (PMul (PConst x25) (PConst x37))) (PMul (PConst 2) (PConst x25))) (PConst 0) (PConst 3))) ; poly 184
(assert (eqmodP1 (PAdd (PMul (PMul (PConst x41) (PConst x45)) (PConst x45)) (PMul (PConst 2) (PConst x41))) (PConst 0) (PConst 3))) ; poly 185
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54)) (PConst x54)) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PConst x0) (PConst x33)) (PConst x33)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x47)) (PConst x54))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x33)) (PConst x47)) (PConst x54)) (PConst x54))) (PMul (PMul (PMul (PConst x0) (PConst x33)) (PConst x47)) (PConst x54))) (PConst 0) (PConst 3))) ; poly 186
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x1) (PConst x9)) (PConst x38)) (PMul (PMul (PConst 2) (PConst x1)) (PConst x38))) (PMul (PConst x9) (PConst x38))) (PMul (PConst 2) (PConst x38))) (PConst 0) (PConst 3))) ; poly 187
(assert (eqmodP1 (PAdd (PConst x12) (PConst 2)) (PConst 0) (PConst 3))) ; poly 188
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x21) (PConst x38)) (PConst x45)) (PConst x45)) (PConst x49)) (PMul (PMul (PMul (PConst x21) (PConst x38)) (PConst x45)) (PConst x45))) (PMul (PMul (PMul (PConst x21) (PConst x38)) (PConst x45)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x45)) (PConst x45)) (PConst x49))) (PMul (PMul (PMul (PConst x38) (PConst x45)) (PConst x45)) (PConst x49))) (PMul (PMul (PConst x21) (PConst x38)) (PConst x45))) (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x45)) (PConst x45))) (PMul (PMul (PConst x38) (PConst x45)) (PConst x45))) (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x45)) (PConst x49))) (PMul (PMul (PConst x38) (PConst x45)) (PConst x49))) (PMul (PMul (PMul (PConst 2) (PConst x45)) (PConst x45)) (PConst x49))) (PMul (PMul (PConst 2) (PConst x21)) (PConst x45))) (PMul (PConst x38) (PConst x45))) (PMul (PMul (PConst 2) (PConst x45)) (PConst x45))) (PMul (PMul (PConst 2) (PConst x45)) (PConst x49))) (PMul (PConst 2) (PConst x45))) (PConst 0) (PConst 3))) ; poly 189
(assert (eqmodP1 (PAdd (PMul (PMul (PMul (PConst x49) (PConst x55)) (PConst x56)) (PConst x56)) (PMul (PMul (PConst 2) (PConst x49)) (PConst x55))) (PConst 0) (PConst 3))) ; poly 190
(assert (eqmodP1 (PAdd (PMul (PMul (PMul (PConst x0) (PConst x42)) (PConst x42)) (PConst x49)) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x42)) (PConst x49))) (PConst 0) (PConst 3))) ; poly 191
(check-sat)
(exit)
