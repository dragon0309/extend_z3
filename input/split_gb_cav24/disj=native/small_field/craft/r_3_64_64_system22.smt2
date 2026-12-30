; ff2ext.py (eq=both,mod=both,disj=native,neg=both, as smt2-translate --mode disj=native)
; source: benchmarks/smt2/small_field/craft/r_3_64_64_system22.smt2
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
(assert (= (mod (- (* x2 x36 x37) 0) 3) 0)) ; native 128
(assert (= (mod (- (+ (* x19 x19 x37 x47 x47 x50) (* 2 x19 x19 x37 x47 x50) (* x19 x19 x47 x47 x50) (* x19 x37 x47 x47 x50) (* 2 x19 x19 x47 x50) (* 2 x19 x37 x47 x50) (* x19 x47 x47 x50) (* 2 x19 x47 x50)) 0) 3) 0)) ; native 129
(assert (= (mod (- (+ (* x9 x9 x17 x17) (* x9 x9 x17) (* 2 x9 x17 x17) (* 2 x9 x17)) 0) 3) 0)) ; native 130
(assert (= (mod (- (+ (* x14 x51 x55 x55 x59 x59) (* 2 x14 x55 x55 x59 x59) (* x51 x55 x55 x59 x59) (* 2 x14 x51 x55 x55) (* 2 x14 x51 x59 x59) (* 2 x55 x55 x59 x59) (* x14 x55 x55) (* 2 x51 x55 x55) (* x14 x59 x59) (* 2 x51 x59 x59) (* x14 x51) (* x55 x55) (* x59 x59) (* 2 x14) x51 2) 0) 3) 0)) ; native 131
(assert (= (mod (- (+ (* x17 x17 x33 x55 x55) (* x17 x17 x33 x55) (* 2 x17 x17 x55 x55) (* 2 x17 x33 x55 x55) (* 2 x17 x17 x55) (* 2 x17 x33 x55) (* x17 x55 x55) (* x17 x55)) 0) 3) 0)) ; native 132
(assert (= (mod (- (* x32 x47) 0) 3) 0)) ; native 133
(assert (= (mod (- (+ x30 1) 0) 3) 0)) ; native 134
(assert (= (mod (- (+ (* x10 x18 x18 x19 x44) (* 2 x10 x18 x18 x44) (* x18 x18 x19 x44) (* 2 x18 x18 x44) (* 2 x10 x19 x44) (* x10 x44) (* 2 x19 x44) x44) 0) 3) 0)) ; native 135
(assert (= (mod (- (+ (* x9 x9 x54 x56) (* x9 x9 x54) (* x9 x9 x56) (* x9 x54 x56) (* x9 x9) (* x9 x54) (* x9 x56) x9) 0) 3) 0)) ; native 136
(assert (= (mod (- (+ (* x0 x0 x23 x23 x49) (* 2 x0 x0 x23 x23) (* 2 x0 x0 x23 x49) (* 2 x0 x23 x23 x49) (* x0 x0 x23) (* x0 x23 x23) (* x0 x23 x49) (* 2 x0 x23)) 0) 3) 0)) ; native 137
(assert (= (mod (- (+ (* x60 x63) x63) 0) 3) 0)) ; native 138
(assert (= (mod (- (+ (* x18 x20 x20 x53 x53) (* 2 x18 x20 x20 x53) (* 2 x20 x20 x53 x53) (* x20 x20 x53) (* 2 x18 x53 x53) (* x18 x53) (* x53 x53) (* 2 x53)) 0) 3) 0)) ; native 139
(assert (= (mod (- (+ (* x21 x21 x60 x60) (* 2 x21 x21 x60) (* x21 x60 x60) (* 2 x21 x60)) 0) 3) 0)) ; native 140
(assert (= (mod (- (+ x35 1) 0) 3) 0)) ; native 141
(assert (= (mod (- (+ (* x10 x10 x35 x35) (* 2 x10 x10) (* 2 x35 x35) 1) 0) 3) 0)) ; native 142
(assert (= (mod (- (+ (* x4 x29 x45 x45) (* 2 x4 x29 x45) (* x4 x45 x45) (* 2 x4 x45)) 0) 3) 0)) ; native 143
(assert (= (mod (- (+ (* x8 x8 x9 x28 x41 x41) (* x8 x8 x9 x41 x41) (* x8 x8 x28 x41 x41) (* 2 x8 x8 x9 x28) (* x8 x8 x41 x41) (* 2 x9 x28 x41 x41) (* 2 x8 x8 x9) (* 2 x8 x8 x28) (* 2 x9 x41 x41) (* 2 x28 x41 x41) (* 2 x8 x8) (* x9 x28) (* 2 x41 x41) x9 x28 1) 0) 3) 0)) ; native 144
(assert (= (mod (- (+ (* x16 x16) x16) 0) 3) 0)) ; native 145
(assert (= (mod (- (+ (* x31 x39 x39 x44 x56) (* x39 x39 x44 x56) (* 2 x31 x44 x56) (* 2 x44 x56)) 0) 3) 0)) ; native 146
(assert (= (mod (- (+ (* x19 x19) 2) 0) 3) 0)) ; native 147
(assert (= (mod (- (+ x7 2) 0) 3) 0)) ; native 148
(assert (= (mod (- (+ (* x5 x5 x10) (* x5 x5) (* x5 x10) x5) 0) 3) 0)) ; native 149
(assert (= (mod (- (+ (* x49 x49 x51 x63 x63) (* 2 x49 x49 x51 x63) (* 2 x51 x63 x63) (* x51 x63)) 0) 3) 0)) ; native 150
(assert (= (mod (- (+ (* x54 x54) (* 2 x54)) 0) 3) 0)) ; native 151
(assert (= (mod (- (+ (* x8 x33 x33 x37 x55 x55) (* 2 x8 x33 x33 x37 x55) (* x8 x33 x33 x55 x55) (* 2 x8 x33 x37 x55 x55) (* 2 x33 x33 x37 x55 x55) (* 2 x8 x33 x33 x55) (* x8 x33 x37 x55) (* x33 x33 x37 x55) (* 2 x8 x33 x55 x55) (* 2 x33 x33 x55 x55) (* x33 x37 x55 x55) (* x8 x33 x55) (* x33 x33 x55) (* 2 x33 x37 x55) (* x33 x55 x55) (* 2 x33 x55)) 0) 3) 0)) ; native 152
(assert (= (mod (- (+ (* x15 x15 x19 x19 x36 x49 x49) (* 2 x15 x15 x19 x19 x49 x49) (* 2 x15 x15 x19 x36 x49 x49) (* 2 x15 x19 x19 x36 x49 x49) (* 2 x15 x15 x19 x19 x36) (* x15 x15 x19 x49 x49) (* x15 x19 x19 x49 x49) (* x15 x19 x36 x49 x49) (* x15 x15 x19 x19) (* x15 x15 x19 x36) (* x15 x19 x19 x36) (* 2 x15 x19 x49 x49) (* 2 x15 x15 x19) (* 2 x15 x19 x19) (* 2 x15 x19 x36) (* x15 x19)) 0) 3) 0)) ; native 153
(assert (= (mod (- (+ (* x3 x3 x5 x8 x41 x41) (* 2 x3 x3 x5 x8 x41) (* 2 x3 x3 x5 x41 x41) (* 2 x3 x3 x8 x41 x41) (* x3 x3 x5 x41) (* x3 x3 x8 x41) (* x3 x3 x41 x41) (* 2 x5 x8 x41 x41) (* 2 x3 x3 x41) (* x5 x8 x41) (* x5 x41 x41) (* x8 x41 x41) (* 2 x5 x41) (* 2 x8 x41) (* 2 x41 x41) x41) 0) 3) 0)) ; native 154
(assert (= (mod (- (+ (* x1 x1) 2) 0) 3) 0)) ; native 155
(assert (= (mod (- (+ (* x17 x46 x46) (* 2 x17 x46)) 0) 3) 0)) ; native 156
(assert (= (mod (- (+ (* x0 x0 x1 x1 x29) (* x0 x0 x1 x1) (* 2 x0 x1 x1 x29) (* 2 x0 x1 x1) (* 2 x0 x0 x29) (* 2 x0 x0) (* x0 x29) x0) 0) 3) 0)) ; native 157
(assert (= (mod (- (+ (* x8 x8 x36 x36 x53) (* x8 x8 x36 x36) (* 2 x8 x8 x36 x53) (* x8 x36 x36 x53) (* 2 x8 x8 x36) (* x8 x36 x36) (* 2 x8 x36 x53) (* 2 x8 x36)) 0) 3) 0)) ; native 158
(assert (= (mod (- (+ (* x21 x21) 2) 0) 3) 0)) ; native 159
(assert (= (mod (- (+ (* x1 x1 x61 x61 x63) (* x1 x1 x61 x61) (* 2 x1 x1 x61 x63) (* x1 x61 x61 x63) (* 2 x1 x1 x61) (* x1 x61 x61) (* 2 x1 x61 x63) (* 2 x1 x61)) 0) 3) 0)) ; native 160
(assert (= (mod (- x25 0) 3) 0)) ; native 161
(assert (= (mod (- (+ (* x28 x28 x45 x57) (* 2 x28 x28 x45) (* 2 x45 x57) x45) 0) 3) 0)) ; native 162
(assert (= (mod (- (+ (* x45 x45) 2) 0) 3) 0)) ; native 163
(assert (= (mod (- (+ (* x11 x13 x22 x61 x61) (* 2 x11 x13 x61 x61) (* 2 x11 x13 x22) (* x11 x13)) 0) 3) 0)) ; native 164
(assert (= (mod (- (+ (* x7 x7) (* 2 x7)) 0) 3) 0)) ; native 165
(assert (= (mod (- (+ (* x3 x3 x10 x10 x12 x12) (* x3 x3 x10 x10 x12) (* 2 x3 x10 x10 x12 x12) (* 2 x3 x10 x10 x12) (* 2 x3 x3 x12 x12) (* 2 x3 x3 x12) (* x3 x12 x12) (* x3 x12)) 0) 3) 0)) ; native 166
(assert (= (mod (- (+ (* x11 x11 x28 x52 x52 x60 x60) (* 2 x11 x11 x28 x52 x52) (* 2 x11 x11 x28 x60 x60) (* 2 x28 x52 x52 x60 x60) (* x11 x11 x28) (* x28 x52 x52) (* x28 x60 x60) (* 2 x28)) 0) 3) 0)) ; native 167
(assert (= (mod (- (+ (* x1 x1 x25 x37 x38 x38) (* x1 x1 x25 x37 x38) (* x1 x1 x25 x38 x38) (* x1 x1 x37 x38 x38) (* 2 x1 x25 x37 x38 x38) (* x1 x1 x25 x38) (* x1 x1 x37 x38) (* 2 x1 x25 x37 x38) (* x1 x1 x38 x38) (* 2 x1 x25 x38 x38) (* 2 x1 x37 x38 x38) (* x1 x1 x38) (* 2 x1 x25 x38) (* 2 x1 x37 x38) (* 2 x1 x38 x38) (* 2 x1 x38)) 0) 3) 0)) ; native 168
(assert (= (mod (- x15 0) 3) 0)) ; native 169
(assert (= (mod (- (+ (* x50 x60 x60) (* x50 x60) (* 2 x60 x60) (* 2 x60)) 0) 3) 0)) ; native 170
(assert (= (mod (- (+ (* x26 x26) (* 2 x26)) 0) 3) 0)) ; native 171
(assert (= (mod (- (+ (* x14 x14 x41 x41) (* 2 x14 x14 x41) (* 2 x14 x41 x41) (* x14 x41)) 0) 3) 0)) ; native 172
(assert (= (mod (- (+ (* x0 x12 x12 x32 x32 x57 x57) (* 2 x0 x12 x12 x32 x57 x57) (* x0 x12 x32 x32 x57 x57) (* x12 x12 x32 x32 x57 x57) (* 2 x0 x12 x12 x32 x32) (* 2 x0 x12 x32 x57 x57) (* 2 x12 x12 x32 x57 x57) (* x12 x32 x32 x57 x57) (* x0 x12 x12 x32) (* 2 x0 x12 x32 x32) (* 2 x12 x12 x32 x32) (* 2 x12 x32 x57 x57) (* x0 x12 x32) (* x12 x12 x32) (* 2 x12 x32 x32) (* x12 x32)) 0) 3) 0)) ; native 173
(assert (= (mod (- (+ (* x28 x36 x36 x53 x53 x57 x57) (* 2 x28 x36 x36 x53 x53 x57) (* x28 x36 x53 x53 x57 x57) (* 2 x28 x36 x53 x53 x57) (* 2 x28 x36 x36 x57 x57) (* x28 x36 x36 x57) (* 2 x28 x36 x57 x57) (* x28 x36 x57)) 0) 3) 0)) ; native 174
(assert (= (mod (- (+ (* x34 x34 x50 x50 x56) (* x34 x34 x50 x50) (* x34 x34 x50 x56) (* 2 x34 x50 x50 x56) (* x34 x34 x50) (* 2 x34 x50 x50) (* 2 x34 x50 x56) (* 2 x34 x50)) 0) 3) 0)) ; native 175
(assert (= (mod (- (+ (* x5 x9 x25) (* x5 x25) (* 2 x9 x25) (* 2 x25)) 0) 3) 0)) ; native 176
(assert (= (mod (- (+ (* x13 x13 x16 x16) (* x13 x13 x16) (* 2 x16 x16) (* 2 x16)) 0) 3) 0)) ; native 177
(assert (= (mod (- (+ (* x11 x15 x15 x39 x43 x43) (* x11 x15 x15 x43 x43) (* 2 x15 x15 x39 x43 x43) (* 2 x11 x15 x15 x39) (* 2 x15 x15 x43 x43) (* 2 x11 x39 x43 x43) (* 2 x11 x15 x15) (* x15 x15 x39) (* 2 x11 x43 x43) (* x39 x43 x43) (* x15 x15) (* x11 x39) (* x43 x43) x11 (* 2 x39) 2) 0) 3) 0)) ; native 178
(assert (= (mod (- (+ (* x4 x4 x14 x20) (* 2 x4 x4 x20) (* x4 x14 x20) (* 2 x4 x20)) 0) 3) 0)) ; native 179
(assert (= (mod (- (+ (* x30 x62 x62) (* x62 x62) (* 2 x30) 2) 0) 3) 0)) ; native 180
(assert (= (mod (- x37 0) 3) 0)) ; native 181
(assert (= (mod (- (+ x1 2) 0) 3) 0)) ; native 182
(assert (= (mod (- (+ (* x0 x0 x30 x30) (* 2 x0 x0 x30) (* 2 x30 x30) x30) 0) 3) 0)) ; native 183
(assert (= (mod (- (+ (* x27 x30 x37 x37 x41) (* 2 x27 x30 x37 x37) (* x27 x30 x37 x41) (* 2 x27 x37 x37 x41) (* 2 x30 x37 x37 x41) (* 2 x27 x30 x37) (* x27 x37 x37) (* x30 x37 x37) (* 2 x27 x37 x41) (* 2 x30 x37 x41) (* x37 x37 x41) (* x27 x37) (* x30 x37) (* 2 x37 x37) (* x37 x41) (* 2 x37)) 0) 3) 0)) ; native 184
(assert (= (mod (- x48 0) 3) 0)) ; native 185
(assert (= (mod (- (+ (* x14 x14 x35 x36) (* x14 x14 x35) (* 2 x14 x14 x36) (* 2 x14 x35 x36) (* 2 x14 x14) (* 2 x14 x35) (* x14 x36) x14) 0) 3) 0)) ; native 186
(assert (= (mod (- (+ (* x2 x2 x44 x44 x46) (* x2 x2 x44 x44) (* x2 x2 x44 x46) (* x2 x44 x44 x46) (* x2 x2 x44) (* x2 x44 x44) (* x2 x44 x46) (* x2 x44)) 0) 3) 0)) ; native 187
(assert (= (mod (- (+ (* x9 x9 x16 x18 x58) (* 2 x9 x9 x16 x18) (* 2 x9 x9 x16 x58) (* x9 x9 x18 x58) (* x9 x16 x18 x58) (* x9 x9 x16) (* 2 x9 x9 x18) (* 2 x9 x16 x18) (* 2 x9 x9 x58) (* 2 x9 x16 x58) (* x9 x18 x58) (* x9 x9) (* x9 x16) (* 2 x9 x18) (* 2 x9 x58) x9) 0) 3) 0)) ; native 188
(assert (= (mod (- (+ (* x27 x27 x32 x32 x49 x53 x53) (* 2 x27 x27 x32 x32 x53 x53) (* 2 x27 x27 x32 x49 x53 x53) (* 2 x27 x32 x32 x49 x53 x53) (* 2 x27 x27 x32 x32 x49) (* x27 x27 x32 x53 x53) (* x27 x32 x32 x53 x53) (* x27 x32 x49 x53 x53) (* x27 x27 x32 x32) (* x27 x27 x32 x49) (* x27 x32 x32 x49) (* 2 x27 x32 x53 x53) (* 2 x27 x27 x32) (* 2 x27 x32 x32) (* 2 x27 x32 x49) (* x27 x32)) 0) 3) 0)) ; native 189
(assert (= (mod (- (+ x28 1) 0) 3) 0)) ; native 190
(assert (= (mod (- (+ (* x2 x5 x5 x31 x57 x57) (* x2 x5 x5 x31 x57) (* x5 x5 x31 x57 x57) (* x5 x5 x31 x57) (* 2 x2 x31 x57 x57) (* 2 x2 x31 x57) (* 2 x31 x57 x57) (* 2 x31 x57)) 0) 3) 0)) ; native 191
; algebraic part
(assert (eqmodP1 (PMul (PMul (PConst x2) (PConst x36)) (PConst x37)) (PConst 0) (PConst 3))) ; poly 128
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x19) (PConst x19)) (PConst x37)) (PConst x47)) (PConst x47)) (PConst x50)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x19)) (PConst x37)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst x19) (PConst x19)) (PConst x47)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst x19) (PConst x37)) (PConst x47)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x19)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x37)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PConst x19) (PConst x47)) (PConst x47)) (PConst x50))) (PMul (PMul (PMul (PConst 2) (PConst x19)) (PConst x47)) (PConst x50))) (PConst 0) (PConst 3))) ; poly 129
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x9) (PConst x9)) (PConst x17)) (PConst x17)) (PMul (PMul (PConst x9) (PConst x9)) (PConst x17))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x17)) (PConst x17))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x17))) (PConst 0) (PConst 3))) ; poly 130
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x14) (PConst x51)) (PConst x55)) (PConst x55)) (PConst x59)) (PConst x59)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x55)) (PConst x55)) (PConst x59)) (PConst x59))) (PMul (PMul (PMul (PMul (PConst x51) (PConst x55)) (PConst x55)) (PConst x59)) (PConst x59))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x51)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x51)) (PConst x59)) (PConst x59))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x55)) (PConst x55)) (PConst x59)) (PConst x59))) (PMul (PMul (PConst x14) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PConst 2) (PConst x51)) (PConst x55)) (PConst x55))) (PMul (PMul (PConst x14) (PConst x59)) (PConst x59))) (PMul (PMul (PMul (PConst 2) (PConst x51)) (PConst x59)) (PConst x59))) (PMul (PConst x14) (PConst x51))) (PMul (PConst x55) (PConst x55))) (PMul (PConst x59) (PConst x59))) (PMul (PConst 2) (PConst x14))) (PConst x51)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 131
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x17) (PConst x17)) (PConst x33)) (PConst x55)) (PConst x55)) (PMul (PMul (PMul (PConst x17) (PConst x17)) (PConst x33)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x17)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x33)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x17)) (PConst x55))) (PMul (PMul (PMul (PConst 2) (PConst x17)) (PConst x33)) (PConst x55))) (PMul (PMul (PConst x17) (PConst x55)) (PConst x55))) (PMul (PConst x17) (PConst x55))) (PConst 0) (PConst 3))) ; poly 132
(assert (eqmodP1 (PMul (PConst x32) (PConst x47)) (PConst 0) (PConst 3))) ; poly 133
(assert (eqmodP1 (PAdd (PConst x30) (PConst 1)) (PConst 0) (PConst 3))) ; poly 134
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x10) (PConst x18)) (PConst x18)) (PConst x19)) (PConst x44)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x18)) (PConst x18)) (PConst x44))) (PMul (PMul (PMul (PConst x18) (PConst x18)) (PConst x19)) (PConst x44))) (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x18)) (PConst x44))) (PMul (PMul (PMul (PConst 2) (PConst x10)) (PConst x19)) (PConst x44))) (PMul (PConst x10) (PConst x44))) (PMul (PMul (PConst 2) (PConst x19)) (PConst x44))) (PConst x44)) (PConst 0) (PConst 3))) ; poly 135
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x9) (PConst x9)) (PConst x54)) (PConst x56)) (PMul (PMul (PConst x9) (PConst x9)) (PConst x54))) (PMul (PMul (PConst x9) (PConst x9)) (PConst x56))) (PMul (PMul (PConst x9) (PConst x54)) (PConst x56))) (PMul (PConst x9) (PConst x9))) (PMul (PConst x9) (PConst x54))) (PMul (PConst x9) (PConst x56))) (PConst x9)) (PConst 0) (PConst 3))) ; poly 136
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x23)) (PConst x23)) (PConst x49)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x23)) (PConst x23))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x23)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x23)) (PConst x23)) (PConst x49))) (PMul (PMul (PConst x0) (PConst x0)) (PConst x23))) (PMul (PMul (PConst x0) (PConst x23)) (PConst x23))) (PMul (PMul (PConst x0) (PConst x23)) (PConst x49))) (PMul (PMul (PConst 2) (PConst x0)) (PConst x23))) (PConst 0) (PConst 3))) ; poly 137
(assert (eqmodP1 (PAdd (PMul (PConst x60) (PConst x63)) (PConst x63)) (PConst 0) (PConst 3))) ; poly 138
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x18) (PConst x20)) (PConst x20)) (PConst x53)) (PConst x53)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x20)) (PConst x20)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x20)) (PConst x20)) (PConst x53)) (PConst x53))) (PMul (PMul (PConst x20) (PConst x20)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x18)) (PConst x53)) (PConst x53))) (PMul (PConst x18) (PConst x53))) (PMul (PConst x53) (PConst x53))) (PMul (PConst 2) (PConst x53))) (PConst 0) (PConst 3))) ; poly 139
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x21) (PConst x21)) (PConst x60)) (PConst x60)) (PMul (PMul (PMul (PConst 2) (PConst x21)) (PConst x21)) (PConst x60))) (PMul (PMul (PConst x21) (PConst x60)) (PConst x60))) (PMul (PMul (PConst 2) (PConst x21)) (PConst x60))) (PConst 0) (PConst 3))) ; poly 140
(assert (eqmodP1 (PAdd (PConst x35) (PConst 1)) (PConst 0) (PConst 3))) ; poly 141
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x10) (PConst x10)) (PConst x35)) (PConst x35)) (PMul (PMul (PConst 2) (PConst x10)) (PConst x10))) (PMul (PMul (PConst 2) (PConst x35)) (PConst x35))) (PConst 1)) (PConst 0) (PConst 3))) ; poly 142
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x4) (PConst x29)) (PConst x45)) (PConst x45)) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x29)) (PConst x45))) (PMul (PMul (PConst x4) (PConst x45)) (PConst x45))) (PMul (PMul (PConst 2) (PConst x4)) (PConst x45))) (PConst 0) (PConst 3))) ; poly 143
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x9)) (PConst x28)) (PConst x41)) (PConst x41)) (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x9)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x28)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x9)) (PConst x28))) (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x28)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x9))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x28))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x41)) (PConst x41))) (PMul (PMul (PConst 2) (PConst x8)) (PConst x8))) (PMul (PConst x9) (PConst x28))) (PMul (PMul (PConst 2) (PConst x41)) (PConst x41))) (PConst x9)) (PConst x28)) (PConst 1)) (PConst 0) (PConst 3))) ; poly 144
(assert (eqmodP1 (PAdd (PMul (PConst x16) (PConst x16)) (PConst x16)) (PConst 0) (PConst 3))) ; poly 145
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x31) (PConst x39)) (PConst x39)) (PConst x44)) (PConst x56)) (PMul (PMul (PMul (PConst x39) (PConst x39)) (PConst x44)) (PConst x56))) (PMul (PMul (PMul (PConst 2) (PConst x31)) (PConst x44)) (PConst x56))) (PMul (PMul (PConst 2) (PConst x44)) (PConst x56))) (PConst 0) (PConst 3))) ; poly 146
(assert (eqmodP1 (PAdd (PMul (PConst x19) (PConst x19)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 147
(assert (eqmodP1 (PAdd (PConst x7) (PConst 2)) (PConst 0) (PConst 3))) ; poly 148
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x5) (PConst x5)) (PConst x10)) (PMul (PConst x5) (PConst x5))) (PMul (PConst x5) (PConst x10))) (PConst x5)) (PConst 0) (PConst 3))) ; poly 149
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x49) (PConst x49)) (PConst x51)) (PConst x63)) (PConst x63)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x49)) (PConst x49)) (PConst x51)) (PConst x63))) (PMul (PMul (PMul (PConst 2) (PConst x51)) (PConst x63)) (PConst x63))) (PMul (PConst x51) (PConst x63))) (PConst 0) (PConst 3))) ; poly 150
(assert (eqmodP1 (PAdd (PMul (PConst x54) (PConst x54)) (PMul (PConst 2) (PConst x54))) (PConst 0) (PConst 3))) ; poly 151
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x8) (PConst x33)) (PConst x33)) (PConst x37)) (PConst x55)) (PConst x55)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x33)) (PConst x33)) (PConst x37)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst x8) (PConst x33)) (PConst x33)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x33)) (PConst x37)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x33)) (PConst x33)) (PConst x37)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x33)) (PConst x33)) (PConst x55))) (PMul (PMul (PMul (PConst x8) (PConst x33)) (PConst x37)) (PConst x55))) (PMul (PMul (PMul (PConst x33) (PConst x33)) (PConst x37)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x33)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x33)) (PConst x33)) (PConst x55)) (PConst x55))) (PMul (PMul (PMul (PConst x33) (PConst x37)) (PConst x55)) (PConst x55))) (PMul (PMul (PConst x8) (PConst x33)) (PConst x55))) (PMul (PMul (PConst x33) (PConst x33)) (PConst x55))) (PMul (PMul (PMul (PConst 2) (PConst x33)) (PConst x37)) (PConst x55))) (PMul (PMul (PConst x33) (PConst x55)) (PConst x55))) (PMul (PMul (PConst 2) (PConst x33)) (PConst x55))) (PConst 0) (PConst 3))) ; poly 152
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x15) (PConst x15)) (PConst x19)) (PConst x19)) (PConst x36)) (PConst x49)) (PConst x49)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x19)) (PConst x19)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x19)) (PConst x36)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x19)) (PConst x19)) (PConst x36)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x19)) (PConst x19)) (PConst x36))) (PMul (PMul (PMul (PMul (PConst x15) (PConst x15)) (PConst x19)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst x15) (PConst x19)) (PConst x19)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst x15) (PConst x19)) (PConst x36)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PConst x15) (PConst x15)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst x15) (PConst x15)) (PConst x19)) (PConst x36))) (PMul (PMul (PMul (PConst x15) (PConst x19)) (PConst x19)) (PConst x36))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x19)) (PConst x49)) (PConst x49))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x19)) (PConst x19))) (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x19)) (PConst x36))) (PMul (PConst x15) (PConst x19))) (PConst 0) (PConst 3))) ; poly 153
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x5)) (PConst x8)) (PConst x41)) (PConst x41)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x5)) (PConst x8)) (PConst x41))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x5)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x8)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x5)) (PConst x41))) (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x8)) (PConst x41))) (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x5)) (PConst x8)) (PConst x41)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x41))) (PMul (PMul (PConst x5) (PConst x8)) (PConst x41))) (PMul (PMul (PConst x5) (PConst x41)) (PConst x41))) (PMul (PMul (PConst x8) (PConst x41)) (PConst x41))) (PMul (PMul (PConst 2) (PConst x5)) (PConst x41))) (PMul (PMul (PConst 2) (PConst x8)) (PConst x41))) (PMul (PMul (PConst 2) (PConst x41)) (PConst x41))) (PConst x41)) (PConst 0) (PConst 3))) ; poly 154
(assert (eqmodP1 (PAdd (PMul (PConst x1) (PConst x1)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 155
(assert (eqmodP1 (PAdd (PMul (PMul (PConst x17) (PConst x46)) (PConst x46)) (PMul (PMul (PConst 2) (PConst x17)) (PConst x46))) (PConst 0) (PConst 3))) ; poly 156
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x29)) (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x1)) (PConst x1)) (PConst x29))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x1)) (PConst x1))) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x29))) (PMul (PMul (PConst 2) (PConst x0)) (PConst x0))) (PMul (PConst x0) (PConst x29))) (PConst x0)) (PConst 0) (PConst 3))) ; poly 157
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x36)) (PConst x36)) (PConst x53)) (PMul (PMul (PMul (PConst x8) (PConst x8)) (PConst x36)) (PConst x36))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x36)) (PConst x53))) (PMul (PMul (PMul (PConst x8) (PConst x36)) (PConst x36)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x8)) (PConst x36))) (PMul (PMul (PConst x8) (PConst x36)) (PConst x36))) (PMul (PMul (PMul (PConst 2) (PConst x8)) (PConst x36)) (PConst x53))) (PMul (PMul (PConst 2) (PConst x8)) (PConst x36))) (PConst 0) (PConst 3))) ; poly 158
(assert (eqmodP1 (PAdd (PMul (PConst x21) (PConst x21)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 159
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x61)) (PConst x61)) (PConst x63)) (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x61)) (PConst x61))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x61)) (PConst x63))) (PMul (PMul (PMul (PConst x1) (PConst x61)) (PConst x61)) (PConst x63))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x1)) (PConst x61))) (PMul (PMul (PConst x1) (PConst x61)) (PConst x61))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x61)) (PConst x63))) (PMul (PMul (PConst 2) (PConst x1)) (PConst x61))) (PConst 0) (PConst 3))) ; poly 160
(assert (eqmodP1 (PConst x25) (PConst 0) (PConst 3))) ; poly 161
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x28) (PConst x28)) (PConst x45)) (PConst x57)) (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x28)) (PConst x45))) (PMul (PMul (PConst 2) (PConst x45)) (PConst x57))) (PConst x45)) (PConst 0) (PConst 3))) ; poly 162
(assert (eqmodP1 (PAdd (PMul (PConst x45) (PConst x45)) (PConst 2)) (PConst 0) (PConst 3))) ; poly 163
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x11) (PConst x13)) (PConst x22)) (PConst x61)) (PConst x61)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x13)) (PConst x61)) (PConst x61))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x13)) (PConst x22))) (PMul (PConst x11) (PConst x13))) (PConst 0) (PConst 3))) ; poly 164
(assert (eqmodP1 (PAdd (PMul (PConst x7) (PConst x7)) (PMul (PConst 2) (PConst x7))) (PConst 0) (PConst 3))) ; poly 165
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x12)) (PConst x12)) (PMul (PMul (PMul (PMul (PConst x3) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x12))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x10)) (PConst x10)) (PConst x12))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x12)) (PConst x12))) (PMul (PMul (PMul (PConst 2) (PConst x3)) (PConst x3)) (PConst x12))) (PMul (PMul (PConst x3) (PConst x12)) (PConst x12))) (PMul (PConst x3) (PConst x12))) (PConst 0) (PConst 3))) ; poly 166
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x11) (PConst x11)) (PConst x28)) (PConst x52)) (PConst x52)) (PConst x60)) (PConst x60)) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x28)) (PConst x52)) (PConst x52))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x11)) (PConst x28)) (PConst x60)) (PConst x60))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x52)) (PConst x52)) (PConst x60)) (PConst x60))) (PMul (PMul (PConst x11) (PConst x11)) (PConst x28))) (PMul (PMul (PConst x28) (PConst x52)) (PConst x52))) (PMul (PMul (PConst x28) (PConst x60)) (PConst x60))) (PMul (PConst 2) (PConst x28))) (PConst 0) (PConst 3))) ; poly 167
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x25)) (PConst x37)) (PConst x38)) (PConst x38)) (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x25)) (PConst x37)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x25)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x37)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x25)) (PConst x37)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x25)) (PConst x38))) (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x37)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x25)) (PConst x37)) (PConst x38))) (PMul (PMul (PMul (PConst x1) (PConst x1)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x25)) (PConst x38)) (PConst x38))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x37)) (PConst x38)) (PConst x38))) (PMul (PMul (PConst x1) (PConst x1)) (PConst x38))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x25)) (PConst x38))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x37)) (PConst x38))) (PMul (PMul (PMul (PConst 2) (PConst x1)) (PConst x38)) (PConst x38))) (PMul (PMul (PConst 2) (PConst x1)) (PConst x38))) (PConst 0) (PConst 3))) ; poly 168
(assert (eqmodP1 (PConst x15) (PConst 0) (PConst 3))) ; poly 169
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x50) (PConst x60)) (PConst x60)) (PMul (PConst x50) (PConst x60))) (PMul (PMul (PConst 2) (PConst x60)) (PConst x60))) (PMul (PConst 2) (PConst x60))) (PConst 0) (PConst 3))) ; poly 170
(assert (eqmodP1 (PAdd (PMul (PConst x26) (PConst x26)) (PMul (PConst 2) (PConst x26))) (PConst 0) (PConst 3))) ; poly 171
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x41)) (PConst x41)) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x41)) (PConst x41))) (PMul (PConst x14) (PConst x41))) (PConst 0) (PConst 3))) ; poly 172
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x12)) (PConst x12)) (PConst x32)) (PConst x32)) (PConst x57)) (PConst x57)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x12)) (PConst x12)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst x0) (PConst x12)) (PConst x32)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst x12) (PConst x12)) (PConst x32)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x12)) (PConst x12)) (PConst x32)) (PConst x32))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x12)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x12) (PConst x32)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PConst x0) (PConst x12)) (PConst x12)) (PConst x32))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x12)) (PConst x32)) (PConst x32))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x12)) (PConst x32)) (PConst x32))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x32)) (PConst x57)) (PConst x57))) (PMul (PMul (PConst x0) (PConst x12)) (PConst x32))) (PMul (PMul (PConst x12) (PConst x12)) (PConst x32))) (PMul (PMul (PMul (PConst 2) (PConst x12)) (PConst x32)) (PConst x32))) (PMul (PConst x12) (PConst x32))) (PConst 0) (PConst 3))) ; poly 173
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x28) (PConst x36)) (PConst x36)) (PConst x53)) (PConst x53)) (PConst x57)) (PConst x57)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x36)) (PConst x36)) (PConst x53)) (PConst x53)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst x28) (PConst x36)) (PConst x53)) (PConst x53)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x36)) (PConst x53)) (PConst x53)) (PConst x57))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x36)) (PConst x36)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PConst x28) (PConst x36)) (PConst x36)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x28)) (PConst x36)) (PConst x57)) (PConst x57))) (PMul (PMul (PConst x28) (PConst x36)) (PConst x57))) (PConst 0) (PConst 3))) ; poly 174
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x34) (PConst x34)) (PConst x50)) (PConst x50)) (PConst x56)) (PMul (PMul (PMul (PConst x34) (PConst x34)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PConst x34) (PConst x34)) (PConst x50)) (PConst x56))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x34)) (PConst x50)) (PConst x50)) (PConst x56))) (PMul (PMul (PConst x34) (PConst x34)) (PConst x50))) (PMul (PMul (PMul (PConst 2) (PConst x34)) (PConst x50)) (PConst x50))) (PMul (PMul (PMul (PConst 2) (PConst x34)) (PConst x50)) (PConst x56))) (PMul (PMul (PConst 2) (PConst x34)) (PConst x50))) (PConst 0) (PConst 3))) ; poly 175
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x5) (PConst x9)) (PConst x25)) (PMul (PConst x5) (PConst x25))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x25))) (PMul (PConst 2) (PConst x25))) (PConst 0) (PConst 3))) ; poly 176
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x13) (PConst x13)) (PConst x16)) (PConst x16)) (PMul (PMul (PConst x13) (PConst x13)) (PConst x16))) (PMul (PMul (PConst 2) (PConst x16)) (PConst x16))) (PMul (PConst 2) (PConst x16))) (PConst 0) (PConst 3))) ; poly 177
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x11) (PConst x15)) (PConst x15)) (PConst x39)) (PConst x43)) (PConst x43)) (PMul (PMul (PMul (PMul (PConst x11) (PConst x15)) (PConst x15)) (PConst x43)) (PConst x43))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x39)) (PConst x43)) (PConst x43))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x15)) (PConst x15)) (PConst x39))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x15)) (PConst x15)) (PConst x43)) (PConst x43))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x39)) (PConst x43)) (PConst x43))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x15)) (PConst x15))) (PMul (PMul (PConst x15) (PConst x15)) (PConst x39))) (PMul (PMul (PMul (PConst 2) (PConst x11)) (PConst x43)) (PConst x43))) (PMul (PMul (PConst x39) (PConst x43)) (PConst x43))) (PMul (PConst x15) (PConst x15))) (PMul (PConst x11) (PConst x39))) (PMul (PConst x43) (PConst x43))) (PConst x11)) (PMul (PConst 2) (PConst x39))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 178
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x4) (PConst x4)) (PConst x14)) (PConst x20)) (PMul (PMul (PMul (PConst 2) (PConst x4)) (PConst x4)) (PConst x20))) (PMul (PMul (PConst x4) (PConst x14)) (PConst x20))) (PMul (PMul (PConst 2) (PConst x4)) (PConst x20))) (PConst 0) (PConst 3))) ; poly 179
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PConst x30) (PConst x62)) (PConst x62)) (PMul (PConst x62) (PConst x62))) (PMul (PConst 2) (PConst x30))) (PConst 2)) (PConst 0) (PConst 3))) ; poly 180
(assert (eqmodP1 (PConst x37) (PConst 0) (PConst 3))) ; poly 181
(assert (eqmodP1 (PAdd (PConst x1) (PConst 2)) (PConst 0) (PConst 3))) ; poly 182
(assert (eqmodP1 (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x0) (PConst x0)) (PConst x30)) (PConst x30)) (PMul (PMul (PMul (PConst 2) (PConst x0)) (PConst x0)) (PConst x30))) (PMul (PMul (PConst 2) (PConst x30)) (PConst x30))) (PConst x30)) (PConst 0) (PConst 3))) ; poly 183
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x27) (PConst x30)) (PConst x37)) (PConst x37)) (PConst x41)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x30)) (PConst x37)) (PConst x37))) (PMul (PMul (PMul (PConst x27) (PConst x30)) (PConst x37)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x37)) (PConst x37)) (PConst x41))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x37)) (PConst x37)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x30)) (PConst x37))) (PMul (PMul (PConst x27) (PConst x37)) (PConst x37))) (PMul (PMul (PConst x30) (PConst x37)) (PConst x37))) (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x37)) (PConst x41))) (PMul (PMul (PMul (PConst 2) (PConst x30)) (PConst x37)) (PConst x41))) (PMul (PMul (PConst x37) (PConst x37)) (PConst x41))) (PMul (PConst x27) (PConst x37))) (PMul (PConst x30) (PConst x37))) (PMul (PMul (PConst 2) (PConst x37)) (PConst x37))) (PMul (PConst x37) (PConst x41))) (PMul (PConst 2) (PConst x37))) (PConst 0) (PConst 3))) ; poly 184
(assert (eqmodP1 (PConst x48) (PConst 0) (PConst 3))) ; poly 185
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PConst x14) (PConst x14)) (PConst x35)) (PConst x36)) (PMul (PMul (PConst x14) (PConst x14)) (PConst x35))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x14)) (PConst x36))) (PMul (PMul (PMul (PConst 2) (PConst x14)) (PConst x35)) (PConst x36))) (PMul (PMul (PConst 2) (PConst x14)) (PConst x14))) (PMul (PMul (PConst 2) (PConst x14)) (PConst x35))) (PMul (PConst x14) (PConst x36))) (PConst x14)) (PConst 0) (PConst 3))) ; poly 186
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x44)) (PConst x44)) (PConst x46)) (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x44)) (PConst x44))) (PMul (PMul (PMul (PConst x2) (PConst x2)) (PConst x44)) (PConst x46))) (PMul (PMul (PMul (PConst x2) (PConst x44)) (PConst x44)) (PConst x46))) (PMul (PMul (PConst x2) (PConst x2)) (PConst x44))) (PMul (PMul (PConst x2) (PConst x44)) (PConst x44))) (PMul (PMul (PConst x2) (PConst x44)) (PConst x46))) (PMul (PConst x2) (PConst x44))) (PConst 0) (PConst 3))) ; poly 187
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PConst x9) (PConst x9)) (PConst x16)) (PConst x18)) (PConst x58)) (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x9)) (PConst x16)) (PConst x18))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x9)) (PConst x16)) (PConst x58))) (PMul (PMul (PMul (PConst x9) (PConst x9)) (PConst x18)) (PConst x58))) (PMul (PMul (PMul (PConst x9) (PConst x16)) (PConst x18)) (PConst x58))) (PMul (PMul (PConst x9) (PConst x9)) (PConst x16))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x9)) (PConst x18))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x16)) (PConst x18))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x9)) (PConst x58))) (PMul (PMul (PMul (PConst 2) (PConst x9)) (PConst x16)) (PConst x58))) (PMul (PMul (PConst x9) (PConst x18)) (PConst x58))) (PMul (PConst x9) (PConst x9))) (PMul (PConst x9) (PConst x16))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x18))) (PMul (PMul (PConst 2) (PConst x9)) (PConst x58))) (PConst x9)) (PConst 0) (PConst 3))) ; poly 188
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PMul (PConst x27) (PConst x27)) (PConst x32)) (PConst x32)) (PConst x49)) (PConst x53)) (PConst x53)) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x27)) (PConst x32)) (PConst x32)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x27)) (PConst x32)) (PConst x49)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x32)) (PConst x32)) (PConst x49)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x27)) (PConst x32)) (PConst x32)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst x27) (PConst x27)) (PConst x32)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst x27) (PConst x32)) (PConst x32)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PMul (PConst x27) (PConst x32)) (PConst x49)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PConst x27) (PConst x27)) (PConst x32)) (PConst x32))) (PMul (PMul (PMul (PConst x27) (PConst x27)) (PConst x32)) (PConst x49))) (PMul (PMul (PMul (PConst x27) (PConst x32)) (PConst x32)) (PConst x49))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x32)) (PConst x53)) (PConst x53))) (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x27)) (PConst x32))) (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x32)) (PConst x32))) (PMul (PMul (PMul (PConst 2) (PConst x27)) (PConst x32)) (PConst x49))) (PMul (PConst x27) (PConst x32))) (PConst 0) (PConst 3))) ; poly 189
(assert (eqmodP1 (PAdd (PConst x28) (PConst 1)) (PConst 0) (PConst 3))) ; poly 190
(assert (eqmodP1 (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PAdd (PMul (PMul (PMul (PMul (PMul (PConst x2) (PConst x5)) (PConst x5)) (PConst x31)) (PConst x57)) (PConst x57)) (PMul (PMul (PMul (PMul (PConst x2) (PConst x5)) (PConst x5)) (PConst x31)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x31)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PConst x5) (PConst x5)) (PConst x31)) (PConst x57))) (PMul (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x31)) (PConst x57)) (PConst x57))) (PMul (PMul (PMul (PConst 2) (PConst x2)) (PConst x31)) (PConst x57))) (PMul (PMul (PMul (PConst 2) (PConst x31)) (PConst x57)) (PConst x57))) (PMul (PMul (PConst 2) (PConst x31)) (PConst x57))) (PConst 0) (PConst 3))) ; poly 191
(check-sat)
(exit)
