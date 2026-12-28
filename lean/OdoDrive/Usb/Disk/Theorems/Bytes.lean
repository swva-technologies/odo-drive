-- SPDX-License-Identifier: MIT
import OdoDrive.Usb.Disk.Spec

/-!
# The driver and the disk mean the same by their bytes
-/

namespace OdoDrive.Usb.Disk

open Storage

theorem small8 (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := UInt8.toNat_ofNat' ..

/-- The bytes of four numbers. -/
def spread (a b c d : Nat) : List UInt8 :=
  [a, a / 256, a / 65536, a / 16777216, a / 4294967296, a / 1099511627776, a / 281474976710656, a / 72057594037927936,
   b, b / 256, b / 65536, b / 16777216, b / 4294967296, b / 1099511627776, b / 281474976710656, b / 72057594037927936,
   c, c / 256, c / 65536, c / 16777216, c / 4294967296, c / 1099511627776, c / 281474976710656, c / 72057594037927936,
   d, d / 256, d / 65536, d / 16777216, d / 4294967296, d / 1099511627776, d / 281474976710656].map UInt8.ofNat

theorem bytesOf_eq (s : Words) : bytesOf s = spread (s 32).toNat (s 33).toNat (s 34).toNat (s 35).toNat := by
  show [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _] = _
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reducePow, Nat.div_one]
  rfl

theorem byte_eq {n : Nat} {b : UInt8} (h : n % 256 = b.toNat) : UInt8.ofNat n = b := UInt8.toNat_inj.mp (by rw [small8, h])

/-- How a disk reads the wrapping. The command inside has `n` bytes, and nothing comes after them. -/
theorem command_read {a b c d tag want n op : Nat} {sends : Bool} (ha : a = 0x43425355 + 4294967296 * tag) (ht : tag < 4294967296)
    (hb : b = want + (if sends then 549755813888 else 0) + 281474976710656 * n + 72057594037927936 * op) (hw : want < 4294967296)
    (hn : n = 6 ∧ c < 1099511627776 ∧ d = 0 ∨ n = 10 ∧ d = 0 ∨ n = 16) :
    commandOf (spread a b c d) = some ⟨tag, want, sends, taskOf (((spread a b c d).drop 15).take n)⟩ := by
  have e1 : little ((spread a b c d).take 4) = 0x43425355 := by
    show (UInt8.ofNat a).toNat + 256 * ((UInt8.ofNat (a / 256)).toNat + 256 * ((UInt8.ofNat (a / 65536)).toNat + 256 * ((UInt8.ofNat (a / 16777216)).toNat + 256 * 0))) = _
    simp only [small8]; omega
  have e2 : little (((spread a b c d).drop 4).take 4) = tag := by
    show (UInt8.ofNat (a / 4294967296)).toNat + 256 * ((UInt8.ofNat (a / 1099511627776)).toNat + 256 * ((UInt8.ofNat (a / 281474976710656)).toNat +
      256 * ((UInt8.ofNat (a / 72057594037927936)).toNat + 256 * 0))) = _
    simp only [small8]; omega
  have hb' : b % 4294967296 = want ∧ b / 4294967296 % 256 = (if sends then 128 else 0) ∧ b / 1099511627776 % 256 = 0 ∧ b / 281474976710656 % 256 = n := by
    cases sends <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> omega
  have e3 : little (((spread a b c d).drop 8).take 4) = want := by
    show (UInt8.ofNat b).toNat + 256 * ((UInt8.ofNat (b / 256)).toNat + 256 * ((UInt8.ofNat (b / 65536)).toNat +
      256 * ((UInt8.ofNat (b / 16777216)).toNat + 256 * 0))) = _
    simp only [small8]; omega
  have e4 : (spread a b c d).getD 12 0 = if sends then 128 else 0 := byte_eq (by rw [hb'.2.1]; cases sends <;> rfl)
  have e5 : (spread a b c d).getD 13 0 = 0 := byte_eq hb'.2.2.1
  have e6 : ((spread a b c d).getD 14 0).toNat = n := (small8 _).trans hb'.2.2.2
  have e7 : ∀ x ∈ (spread a b c d).drop (15 + n), x = 0 := by
    rcases hn with ⟨rfl, h1, h2⟩ | ⟨rfl, h2⟩ | rfl
    · intro x hx
      have hx : x ∈ [c / 1099511627776, c / 281474976710656, c / 72057594037927936,
        d, d / 256, d / 65536, d / 16777216, d / 4294967296, d / 1099511627776, d / 281474976710656].map UInt8.ofNat := hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine byte_eq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      show _ = 0
      omega
    · intro x hx
      have hx : x ∈ [d / 256, d / 65536, d / 16777216, d / 4294967296, d / 1099511627776, d / 281474976710656].map UInt8.ofNat := hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      refine byte_eq ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      show _ = 0
      omega
    · intro x hx; cases hx
  unfold commandOf
  simp only [e6]
  rw [ite_eq_left ⟨rfl, e1, by rw [e4]; cases sends <;> simp, e5, by omega, e7⟩, e2, e3, e4]
  cases sends <;> rfl

/-- A number of four bytes, the other way round. -/
def back (n : Nat) : Nat := 16777216 * (n % 256) + 65536 * (n / 256 % 256) + 256 * (n / 65536 % 256) + n / 16777216 % 256

theorem turn_nat (x : UInt64) : (turn x).toNat = back x.toNat := by
  unfold turn back
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.toNat_div, UInt64.reduceToNat]
  omega

theorem back_lt (n : Nat) : back n < 4294967296 := by unfold back; omega

/-- The four bytes of a number. -/
theorem digits {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    back (a + 256 * b + 65536 * c + 16777216 * d) = 16777216 * a + 65536 * b + 256 * c + d := by
  have s1 : (a + 256 * b + 65536 * c + 16777216 * d) / 256 = b + 256 * c + 65536 * d := by omega
  have s2 : (a + 256 * b + 65536 * c + 16777216 * d) / 65536 = c + 256 * d := by omega
  have s3 : (a + 256 * b + 65536 * c + 16777216 * d) / 16777216 = d := by omega
  unfold back
  rw [s1, s2, s3]
  omega

/-- Only the lowest four bytes count. -/
theorem back_low (n : Nat) : back (n % 4294967296) = back n := by
  have a1 : n % 4294967296 % 256 = n % 256 := by omega
  have a2 : n % 4294967296 / 256 % 256 = n / 256 % 256 := by
    rw [show 4294967296 = 256 * 16777216 from rfl, Nat.mod_mul_right_div_self]; omega
  have a3 : n % 4294967296 / 65536 % 256 = n / 65536 % 256 := by
    rw [show 4294967296 = 65536 * 65536 from rfl, Nat.mod_mul_right_div_self]; omega
  have a4 : n % 4294967296 / 16777216 % 256 = n / 16777216 % 256 := by
    rw [show 4294967296 = 16777216 * 256 from rfl, Nat.mod_mul_right_div_self]; omega
  unfold back; rw [a1, a2, a3, a4]

/-- The first byte, and four of a number after it. -/
theorem back_bytes {c n r z : Nat} (hc : c = z + 256 * back n + 1099511627776 * r) (hz : z < 256) (hn : n < 4294967296) :
    c % 256 = z ∧ 256 * (256 * (256 * (c / 256 % 256) + c / 65536 % 256) + c / 16777216 % 256) + c / 4294967296 % 256 = n ∧ c / 1099511627776 = r := by
  have h := back_lt n
  refine ⟨by omega, ?_, by omega⟩
  have : c / 256 % 4294967296 = back n := by omega
  have e : c / 256 % 256 = back n % 256 ∧ c / 65536 % 256 = back n / 256 % 256 ∧ c / 16777216 % 256 = back n / 65536 % 256 ∧
      c / 4294967296 % 256 = back n / 16777216 % 256 := by omega
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2]
  clear hc e this h
  have ⟨n0, n1, n2, n3, h0, h1, h2, h3, e⟩ : ∃ n0 n1 n2 n3, n0 < 256 ∧ n1 < 256 ∧ n2 < 256 ∧ n3 < 256 ∧ n = n0 + 256 * n1 + 65536 * n2 + 16777216 * n3 :=
    ⟨n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216, by omega⟩
  have b : back n = 16777216 * n0 + 65536 * n1 + 256 * n2 + n3 := by
    have : n % 256 = n0 ∧ n / 256 % 256 = n1 ∧ n / 65536 % 256 = n2 ∧ n / 16777216 % 256 = n3 := by omega
    unfold back; rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
  have : back n % 256 = n3 ∧ back n / 256 % 256 = n2 ∧ back n / 65536 % 256 = n1 ∧ back n / 16777216 % 256 = n0 := by
    clear e hn
    have s1 : back n / 256 = n2 + 256 * n1 + 65536 * n0 := by omega
    have s2 : back n / 65536 = n1 + 256 * n0 := by omega
    have s3 : back n / 16777216 = n0 := by omega
    rw [s1, s2, s3]
    omega
  rw [this.1, this.2.1, this.2.2.1, this.2.2.2]
  omega

theorem byte_zero {n : Nat} : UInt8.ofNat n = 0 ↔ n % 256 = 0 := by
  rw [← UInt8.toNat_inj, small8]; rfl

/-! ## The commands -/

/-- What stands in the 16 bytes after the wrapping. -/
theorem code_eq (a b c d : Nat) : (spread a b c d).drop 15 = [b / 72057594037927936,
   c, c / 256, c / 65536, c / 16777216, c / 4294967296, c / 1099511627776, c / 281474976710656, c / 72057594037927936,
   d, d / 256, d / 65536, d / 16777216, d / 4294967296, d / 1099511627776, d / 281474976710656].map UInt8.ofNat := rfl

/-- Two bytes, four and eight, the highest first. -/
theorem big2 (x y : Nat) : big ([x, y].map UInt8.ofNat) = 256 * (x % 256) + y % 256 := by
  show 256 * (256 * 0 + (UInt8.ofNat x).toNat) + (UInt8.ofNat y).toNat = _
  simp only [small8]; omega
theorem big4 (x y z w : Nat) : big ([x, y, z, w].map UInt8.ofNat) = 256 * (256 * (256 * (x % 256) + y % 256) + z % 256) + w % 256 := by
  show 256 * (256 * (256 * (256 * 0 + (UInt8.ofNat x).toNat) + (UInt8.ofNat y).toNat) + (UInt8.ofNat z).toNat) + (UInt8.ofNat w).toNat = _
  simp only [small8]; omega
theorem big_append (l r : List UInt8) (h : r.length = 4) : big (l ++ r) = 4294967296 * big l + big r := by
  match r, h with
  | [x, y, z, w], _ =>
    unfold big
    rw [List.foldl_append]
    generalize l.foldl _ 0 = n
    show 256 * (256 * (256 * (256 * n + x.toNat) + y.toNat) + z.toNat) + w.toNat = 4294967296 * n + (256 * (256 * (256 * (256 * 0 + x.toNat) + y.toNat) + z.toNat) + w.toNat)
    omega

theorem ten_task (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : UInt8) (h1 : x1 = 0) (h6 : x6 = 0) (h9 : x9 = 0) :
    (x0 = 0x28 → taskOf [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] = .read (big [x2, x3, x4, x5]) (big [x7, x8])) ∧
      (x0 = 0x2a → taskOf [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] = .write (big [x2, x3, x4, x5]) (big [x7, x8])) := by
  subst h1 h6 h9
  constructor <;> (rintro rfl; rfl)

theorem sixteen_task (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 y0 y1 y2 y3 y4 y5 : UInt8) (h1 : x1 = 0) (h6 : y4 = 0) (h9 : y5 = 0) :
    (x0 = 0x88 → taskOf [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, y0, y1, y2, y3, y4, y5] = .read (big [x2, x3, x4, x5, x6, x7, x8, x9]) (big [y0, y1, y2, y3])) ∧
      (x0 = 0x8a → taskOf [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, y0, y1, y2, y3, y4, y5] = .write (big [x2, x3, x4, x5, x6, x7, x8, x9]) (big [y0, y1, y2, y3])) := by
  subst h1 h6 h9
  constructor <;> (rintro rfl; rfl)

/-- A command of ten bytes that names blocks. -/
theorem ten_read {a b c d first count op : Nat} (hb : b / 72057594037927936 % 256 = op) (hd : d = 0)
    (hc : c = 256 * back first + 281474976710656 * (count / 256 % 256) + 72057594037927936 * (count % 256))
    (hf : first < 4294967296) (hn : count < 65536) (ho : op = 0x28 ∨ op = 0x2a) :
    taskOf (((spread a b c d).drop 15).take 10) = if op = 0x28 then .read first count else .write first count := by
  obtain ⟨c0, c1, c5⟩ := back_bytes (c := c) (z := 0) (r := 256 * (count / 256 % 256) + 65536 * (count % 256)) (by omega) (by decide) hf
  have c6 : c / 281474976710656 % 256 = count / 256 % 256 ∧ c / 72057594037927936 % 256 = count % 256 ∧ c / 1099511627776 % 256 = 0 := by
    have e1 : c / 281474976710656 = c / 1099511627776 / 256 := by rw [Nat.div_div_eq_div_mul]
    have e2 : c / 72057594037927936 = c / 1099511627776 / 65536 := by rw [Nat.div_div_eq_div_mul]
    rw [e1, e2, c5]
    clear c0 c1 c5 e1 e2 hc hb
    have h1 : count / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
    have h2 : count % 256 < 256 := Nat.mod_lt _ (by decide)
    generalize count / 256 % 256 = x at *
    generalize count % 256 = y at *
    omega
  rw [code_eq]
  have p1 : UInt8.ofNat c = 0 := byte_zero.mpr c0
  have p2 : UInt8.ofNat (c / 1099511627776) = 0 := byte_zero.mpr c6.2.2
  have p3 : UInt8.ofNat d = 0 := by rw [hd]; rfl
  have p4 : big ([c / 256, c / 65536, c / 16777216, c / 4294967296].map UInt8.ofNat) = first := (big4 ..).trans c1
  have p5 : big ([c / 281474976710656, c / 72057594037927936].map UInt8.ofNat) = count := (big2 ..).trans (by omega)
  have p0 : UInt8.ofNat (b / 72057594037927936) = UInt8.ofNat op := byte_eq (by rw [small8, hb]; omega)
  rcases ho with rfl | rfl
  · exact ((ten_task _ _ _ _ _ _ _ _ _ _ p1 p2 p3).1 p0).trans (congr (congrArg Task.read p4) p5)
  · exact ((ten_task _ _ _ _ _ _ _ _ _ _ p1 p2 p3).2 p0).trans (congr (congrArg Task.write p4) p5)

theorem cut (m : Nat) : m % 16777216 % 256 = m % 256 ∧ m % 16777216 / 256 % 256 = m / 256 % 256 ∧ m % 16777216 / 65536 % 256 = m / 65536 % 256 := by
  refine ⟨by omega, ?_, ?_⟩
  · rw [show 16777216 = 256 * 65536 from rfl, Nat.mod_mul_right_div_self]; omega
  · rw [show 16777216 = 65536 * 256 from rfl, Nat.mod_mul_right_div_self]; omega

/-- One of sixteen bytes. -/
theorem sixteen_read {a b c d first count op : Nat} (hb : b / 72057594037927936 % 256 = op)
    (hc : c = 256 * back (first / 4294967296) + 1099511627776 * (back (first % 4294967296) % 16777216))
    (hd : d = first % 256 + 256 * back count)
    (hf : first < 18446744073709551616) (hn : count < 4294967296) (ho : op = 0x88 ∨ op = 0x8a) :
    taskOf (((spread a b c d).drop 15).take 16) = if op = 0x88 then .read first count else .write first count := by
  obtain ⟨c0, c1, c5⟩ := back_bytes (c := c) (z := 0) (r := back (first % 4294967296) % 16777216) (by omega) (by decide) (n := first / 4294967296) (by omega)
  obtain ⟨d0, d1, d5⟩ := back_bytes (c := d) (z := first % 256) (r := 0) (by omega) (by omega) hn
  have low : ∀ m, m < 4294967296 → 256 * (256 * (256 * (back m % 256) + back m / 256 % 256) + back m / 65536 % 256) + m % 256 = m := fun m hm => by
    have := (back_bytes (c := 256 * back m) (z := 0) (r := 0) (by omega) (by decide) hm).2.1
    have e : 256 * back m / 256 = back m ∧ 256 * back m / 65536 = back m / 256 ∧ 256 * back m / 16777216 = back m / 65536 ∧ 256 * back m / 4294967296 = back m / 16777216 := by omega
    rw [e.1, e.2.1, e.2.2.1, e.2.2.2] at this
    have : back m / 16777216 % 256 = m % 256 := by omega
    omega
  have low := low _ (show first % 4294967296 < 4294967296 by omega)
  rw [code_eq]
  have p1 : UInt8.ofNat c = 0 := byte_zero.mpr c0
  have p2 : UInt8.ofNat (d / 1099511627776) = 0 := byte_zero.mpr (by rw [d5])
  have p3 : UInt8.ofNat (d / 281474976710656) = 0 := byte_zero.mpr (by omega)
  have p5 : big ([d / 256, d / 65536, d / 16777216, d / 4294967296].map UInt8.ofNat) = count := (big4 ..).trans d1
  have p4 : big ([c / 256, c / 65536, c / 16777216, c / 4294967296, c / 1099511627776, c / 281474976710656, c / 72057594037927936, d].map UInt8.ofNat) = first := by
    rw [show [c / 256, c / 65536, c / 16777216, c / 4294967296, c / 1099511627776, c / 281474976710656, c / 72057594037927936, d].map UInt8.ofNat =
      [c / 256, c / 65536, c / 16777216, c / 4294967296].map UInt8.ofNat ++ [c / 1099511627776, c / 281474976710656, c / 72057594037927936, d].map UInt8.ofNat from rfl,
      big_append _ _ rfl, big4, big4, c1]
    generalize back (first % 4294967296) = m at *
    have e1 : c / 281474976710656 = m % 16777216 / 256 := by rw [← c5, Nat.div_div_eq_div_mul]
    have e2 : c / 72057594037927936 = m % 16777216 / 65536 := by rw [← c5, Nat.div_div_eq_div_mul]
    rw [c5, e1, e2]
    have : m % 16777216 % 256 = m % 256 ∧ m % 16777216 / 256 % 256 = m / 256 % 256 ∧ m % 16777216 / 65536 % 256 = m / 65536 % 256 := cut m
    rw [this.1, this.2.1, this.2.2, d0]
    have : first % 4294967296 % 256 = first % 256 := by omega
    rw [this] at low
    have e : 4294967296 * (first / 4294967296) + first % 4294967296 = first := by omega
    rw [low]
    exact e
  have p0 : UInt8.ofNat (b / 72057594037927936) = UInt8.ofNat op := byte_eq (by rw [small8, hb]; omega)
  rcases ho with rfl | rfl
  · exact ((sixteen_task _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 p3).1 p0).trans (congr (congrArg Task.read p4) p5)
  · exact ((sixteen_task _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 p3).2 p0).trans (congr (congrArg Task.write p4) p5)

/-- One without a choice. -/
theorem plain_read {a b c d n op : Nat} {t : Task} (hb : b / 72057594037927936 % 256 = op)
    (h : taskOf (((spread 0 (72057594037927936 * op) c d).drop 15).take n) = t) : taskOf (((spread a b c d).drop 15).take n) = t := by
  rw [← h, code_eq, code_eq]
  have : UInt8.ofNat (b / 72057594037927936) = UInt8.ofNat (72057594037927936 * op / 72057594037927936) := byte_eq (by rw [small8]; omega)
  rw [show ∀ (x : Nat) l, List.map UInt8.ofNat (x :: l) = UInt8.ofNat x :: List.map UInt8.ofNat l from fun _ _ => rfl, this]
  rfl

end OdoDrive.Usb.Disk
