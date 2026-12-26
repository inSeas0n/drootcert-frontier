/-
  DroOtCert.RatQBridge — Constructive Zero-Choice `RatQ` & Finite-Sum Algebra Helpers
  Pure Init-only Lean 4.37.0 (zero Mathlib, zero Classical.choice, zero Quot.sound, <= {propext}).
  Reuses `ConstellationCore.RatQ`, `ConstellationCore.LinAlg`, and `ConstellationCore.FinSum`
  without duplicating canon theorems.
-/
import Vendor.ConstellationCoreSingle

namespace DroOtCert.RatQBridge

open ConstellationCore
open ConstellationCore.RatQ

/-! ### 1. Constructive `Int` Order Helpers (Zero `Classical.choice`, Zero `Quot.sound`) -/

/-- Constructive trichotomy on `Int` by matching `b - a` directly (zero `Quot.sound`). -/
theorem int_le_or_lt (a b : Int) : a ≤ b ∨ b < a := by
  cases h : Int.decLe a b with
  | isTrue hle => exact Or.inl hle
  | isFalse hnot =>
    cases hdiff : b - a with
    | ofNat k =>
      have hge : (0 : Int) ≤ b - a := by rw [hdiff]; exact Int.natCast_nonneg k
      exact False.elim (hnot (Int.sub_nonneg.mp hge))
    | negSucc k =>
      have hlt : b - a < 0 := by rw [hdiff]; exact Int.negSucc_lt_zero k
      have hba : b < a := by
        have h1 := Int.add_lt_add_right hlt a
        rw [Int.sub_add_cancel, Int.zero_add] at h1
        exact h1
      exact Or.inr hba

theorem int_lt_or_eq_of_le {a b : Int} (h : a ≤ b) : a < b ∨ a = b := by
  cases hdiff : b - a with
  | ofNat k =>
    cases k with
    | zero =>
      have heq : b = a := by
        have h1 : (b - a) + a = 0 + a := congrArg (fun z => z + a) hdiff
        rw [Int.sub_add_cancel, Int.zero_add] at h1
        exact h1
      exact Or.inr heq.symm
    | succ m =>
      have hpos : (0 : Int) < b - a := by rw [hdiff]; exact Int.ofNat_lt.mpr (Nat.zero_lt_succ m)
      have hlt : a < b := by
        have h1 := Int.add_lt_add_right hpos a
        rw [Int.zero_add, Int.sub_add_cancel] at h1
        exact h1
      exact Or.inl hlt
  | negSucc k =>
    have hlt : b - a < 0 := by rw [hdiff]; exact Int.negSucc_lt_zero k
    have hba : b < a := by
      have h1 := Int.add_lt_add_right hlt a
      rw [Int.sub_add_cancel, Int.zero_add] at h1
      exact h1
    exact False.elim (Int.lt_irrefl a (Int.lt_of_le_of_lt h hba))

theorem int_not_le_imp_lt {a b : Int} (h : ¬ (a ≤ b)) : b < a := by
  cases int_le_or_lt a b with
  | inl hle => exact False.elim (h hle)
  | inr hlt => exact hlt

theorem int_sub_le_sub {a b c d : Int} (hab : a ≤ b) (hdc : d ≤ c) : a - c ≤ b - d := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  exact RatQ.int_add_le_add hab (Int.neg_le_neg hdc)

theorem int_neg_lt_zero_of_pos {a : Int} (h : (0 : Int) < a) : -a < 0 := by
  have h1 := Int.add_lt_add_right h (-a)
  rw [Int.zero_add, Int.add_right_neg] at h1
  exact h1

theorem int_pos_of_neg_lt_zero {a : Int} (h : -a < 0) : (0 : Int) < a := by
  have h1 := Int.add_lt_add_right h a
  rw [Int.zero_add, Int.add_left_neg] at h1
  exact h1

theorem int_sq_pos_of_ne_zero {a : Int} (h : a ≠ 0) : (0 : Int) < a * a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact False.elim (h rfl)
    | succ k =>
      have hp : (0 : Int) < ((k + 1 : Nat) : Int) := Int.ofNat_lt.mpr (Nat.zero_lt_succ k)
      exact RatQ.int_mul_pos hp hp
  | negSucc k =>
    have heq : Int.negSucc k * Int.negSucc k = (((k + 1) * (k + 1) : Nat) : Int) := rfl
    rw [heq]
    exact Int.ofNat_lt.mpr (Nat.mul_pos (Nat.zero_lt_succ k) (Nat.zero_lt_succ k))

/-! ### 2. Constructive `RatQ` Ring, Order & Division Bridges -/

theorem ratq_le_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hac : RatQ.le a c) :
    RatQ.le b c :=
  RatQ.le_congr hab (RatQ.eqv_refl c) hac

theorem ratq_le_of_eqv_right {a b c : RatQ} (hbc : RatQ.eqv b c) (hab : RatQ.le a b) :
    RatQ.le a c :=
  RatQ.le_congr (RatQ.eqv_refl a) hbc hab

theorem ratq_lt_of_eqv_left {a b c : RatQ} (hab : RatQ.eqv a b) (hac : RatQ.lt a c) :
    RatQ.lt b c :=
  RatQ.lt_of_le_of_lt (RatQ.le_of_eqv (RatQ.eqv_symm hab)) hac

theorem ratq_lt_of_eqv_right {a b c : RatQ} (hbc : RatQ.eqv b c) (hab : RatQ.lt a b) :
    RatQ.lt a c :=
  RatQ.lt_of_lt_of_le hab (RatQ.le_of_eqv hbc)

theorem ratq_le_total (a b : RatQ) : RatQ.le a b ∨ RatQ.le b a := by
  cases int_le_or_lt (a.num * (b.den : Int)) (b.num * (a.den : Int)) with
  | inl h => exact Or.inl h
  | inr h => exact Or.inr (Int.le_of_lt h)

theorem ratq_lt_or_eqv_of_le {a b : RatQ} (h : RatQ.le a b) : RatQ.lt a b ∨ RatQ.eqv a b :=
  int_lt_or_eq_of_le h

theorem ratq_neg_eqv_congr {a b : RatQ} (h : RatQ.eqv a b) : RatQ.eqv (RatQ.neg a) (RatQ.neg b) := by
  show (-a.num) * (b.den : Int) = (-b.num) * (a.den : Int)
  rw [Int.neg_mul, Int.neg_mul, h]

theorem ratq_sub_eqv_congr {a b c d : RatQ} (hab : RatQ.eqv a b) (hcd : RatQ.eqv c d) :
    RatQ.eqv (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_eqv_congr hab (ratq_neg_eqv_congr hcd)

theorem ratq_mul_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.mul a RatQ.zero) RatQ.zero := by
  show (a.num * 0) * ((1 : Nat) : Int) = 0 * ((a.den * 1 : Nat) : Int)
  rw [Int.mul_zero, Int.zero_mul, Int.zero_mul]

theorem ratq_zero_mul_eqv (a : RatQ) : RatQ.eqv (RatQ.mul RatQ.zero a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv RatQ.zero a) (ratq_mul_zero_eqv a)

theorem ratq_neg_neg_eqv (a : RatQ) : RatQ.eqv (RatQ.neg (RatQ.neg a)) a := by
  show (-(-a.num)) * (a.den : Int) = a.num * (a.den : Int)
  rw [Int.neg_neg]

theorem ratq_neg_zero_eqv : RatQ.eqv (RatQ.neg RatQ.zero) RatQ.zero := rfl

theorem ratq_sub_self_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a a) RatQ.zero := by
  show (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * ((1 : Nat) : Int) =
       0 * ((a.den * a.den : Nat) : Int)
  rw [Int.neg_mul, Int.add_right_neg, Int.zero_mul, Int.zero_mul]

theorem ratq_add_neg_eqv (a : RatQ) : RatQ.eqv (RatQ.add a (RatQ.neg a)) RatQ.zero :=
  ratq_sub_self_eqv a

theorem ratq_neg_add_self_eqv (a : RatQ) : RatQ.eqv (RatQ.add (RatQ.neg a) a) RatQ.zero :=
  RatQ.eqv_trans (RatQ.add_comm_eqv (RatQ.neg a) a) (ratq_sub_self_eqv a)

theorem ratq_neg_add_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.add a b)) (RatQ.add (RatQ.neg a) (RatQ.neg b)) := by
  show (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
       ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.neg_add, Int.neg_mul, Int.neg_mul]

theorem ratq_neg_sub_eqv (a b : RatQ) :
    RatQ.eqv (RatQ.neg (RatQ.sub a b)) (RatQ.sub b a) :=
  RatQ.eqv_trans (ratq_neg_add_eqv a (RatQ.neg b))
    (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.neg a)) (ratq_neg_neg_eqv b))
      (RatQ.add_comm_eqv (RatQ.neg a) b))

theorem ratq_sub_zero_eqv (a : RatQ) : RatQ.eqv (RatQ.sub a RatQ.zero) a :=
  RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a) ratq_neg_zero_eqv) (RatQ.add_zero_eqv a)

theorem ratq_zero_sub_eqv (a : RatQ) : RatQ.eqv (RatQ.sub RatQ.zero a) (RatQ.neg a) :=
  RatQ.zero_add_eqv (RatQ.neg a)

theorem ratq_sub_add_cancel_eqv (a b : RatQ) : RatQ.eqv (RatQ.add (RatQ.sub a b) b) a :=
  RatQ.eqv_trans (RatQ.add_assoc_eqv a (RatQ.neg b) b)
    (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a) (ratq_neg_add_self_eqv b))
      (RatQ.add_zero_eqv a))

theorem ratq_add_sub_cancel_eqv (a b : RatQ) : RatQ.eqv (RatQ.sub (RatQ.add a b) b) a :=
  RatQ.eqv_trans (RatQ.add_assoc_eqv a b (RatQ.neg b))
    (RatQ.eqv_trans (RatQ.add_eqv_congr (RatQ.eqv_refl a) (ratq_add_neg_eqv b))
      (RatQ.add_zero_eqv a))

theorem ratq_mul_neg_eqv (a b : RatQ) : RatQ.eqv (RatQ.mul a (RatQ.neg b)) (RatQ.neg (RatQ.mul a b)) := by
  show (a.num * (-b.num)) * ((a.den * b.den : Nat) : Int) =
       (-(a.num * b.num)) * ((a.den * b.den : Nat) : Int)
  rw [Int.mul_neg]

theorem ratq_neg_mul_eqv (a b : RatQ) : RatQ.eqv (RatQ.mul (RatQ.neg a) b) (RatQ.neg (RatQ.mul a b)) :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv (RatQ.neg a) b)
    (RatQ.eqv_trans (ratq_mul_neg_eqv b a) (ratq_neg_eqv_congr (RatQ.mul_comm_eqv b a)))

theorem ratq_mul_sub_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul a (RatQ.sub b c)) (RatQ.sub (RatQ.mul a b) (RatQ.mul a c)) :=
  RatQ.eqv_trans (RatQ.mul_add_eqv a b (RatQ.neg c))
    (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul a b)) (ratq_mul_neg_eqv a c))

theorem ratq_sub_mul_eqv (a b c : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.sub a b) c) (RatQ.sub (RatQ.mul a c) (RatQ.mul b c)) :=
  RatQ.eqv_trans (RatQ.add_mul_eqv a (RatQ.neg b) c)
    (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.mul a c)) (ratq_neg_mul_eqv b c))

theorem ratq_sub_le_sub {a b c d : RatQ} (hab : RatQ.le a b) (hdc : RatQ.le d c) :
    RatQ.le (RatQ.sub a c) (RatQ.sub b d) :=
  RatQ.add_le_add hab (RatQ.neg_le_neg hdc)

theorem ratq_sub_nonneg_of_le {a b : RatQ} (h : RatQ.le a b) : RatQ.le RatQ.zero (RatQ.sub b a) :=
  ratq_le_of_eqv_left (ratq_sub_self_eqv a) (ratq_sub_le_sub h (RatQ.le_refl a))

theorem ratq_le_of_sub_nonneg {a b : RatQ} (h : RatQ.le RatQ.zero (RatQ.sub b a)) : RatQ.le a b := by
  have h1 := RatQ.add_le_add h (RatQ.le_refl a)
  exact RatQ.le_congr (RatQ.zero_add_eqv a) (ratq_sub_add_cancel_eqv b a) h1

theorem ratq_sub_pos_of_lt {a b : RatQ} (h : RatQ.lt a b) : RatQ.lt RatQ.zero (RatQ.sub b a) := by
  show (0 : Int) * ((b.den * a.den : Nat) : Int) <
       (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul]
  have h1 := Int.add_lt_add_right h (-(a.num * (b.den : Int)))
  rw [Int.add_right_neg] at h1
  exact h1

theorem ratq_lt_of_sub_pos {a b : RatQ} (h : RatQ.lt RatQ.zero (RatQ.sub b a)) : RatQ.lt a b := by
  have h1 : (0 : Int) * ((b.den * a.den : Nat) : Int) <
            (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((1 : Nat) : Int) := h
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one, Int.neg_mul] at h1
  have h2 := Int.add_lt_add_right h1 (a.num * (b.den : Int))
  rw [Int.zero_add, Int.add_assoc, Int.add_left_neg, Int.add_zero] at h2
  exact h2

theorem ratq_le_sub_of_add_le {a b c : RatQ} (h : RatQ.le (RatQ.add a b) c) :
    RatQ.le a (RatQ.sub c b) := by
  have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg b))
  exact ratq_le_of_eqv_left (ratq_add_sub_cancel_eqv a b) h1

theorem ratq_add_le_of_le_sub {a b c : RatQ} (h : RatQ.le a (RatQ.sub c b)) :
    RatQ.le (RatQ.add a b) c := by
  have h1 := RatQ.add_le_add h (RatQ.le_refl b)
  exact ratq_le_of_eqv_right (ratq_sub_add_cancel_eqv c b) h1

theorem ratq_sub_le_of_le_add {a b c : RatQ} (h : RatQ.le a (RatQ.add b c)) :
    RatQ.le (RatQ.sub a c) b := by
  have h1 := RatQ.add_le_add h (RatQ.le_refl (RatQ.neg c))
  exact ratq_le_of_eqv_right (ratq_add_sub_cancel_eqv b c) h1

theorem ratq_le_add_of_sub_le {a b c : RatQ} (h : RatQ.le (RatQ.sub a c) b) :
    RatQ.le a (RatQ.add b c) := by
  have h1 := RatQ.add_le_add h (RatQ.le_refl c)
  exact ratq_le_of_eqv_left (ratq_sub_add_cancel_eqv a c) h1

theorem ratq_le_of_mul_pos_right {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.le (RatQ.mul a c) (RatQ.mul b c)) : RatQ.le a b := by
  have hcnum : (0 : Int) < c.num := RatQ.pos_num_of_zero_lt hc
  have hcden : (0 : Int) < (c.den : Int) := RatQ.den_int_pos c
  have hcf : (0 : Int) < c.num * (c.den : Int) := RatQ.int_mul_pos hcnum hcden
  have h' : (a.num * c.num) * ((b.den * c.den : Nat) : Int) ≤
            (b.num * c.num) * ((a.den * c.den : Nat) : Int) := h
  rw [Int.natCast_mul, Int.natCast_mul] at h'
  have hl : (a.num * c.num) * ((b.den : Int) * (c.den : Int)) =
            (a.num * (b.den : Int)) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 a.num c.num (b.den : Int) (c.den : Int)
  have hr : (b.num * c.num) * ((a.den : Int) * (c.den : Int)) =
            (b.num * (a.den : Int)) * (c.num * (c.den : Int)) :=
    RatQ.int_mul4 b.num c.num (a.den : Int) (c.den : Int)
  rw [hl, hr] at h'
  exact RatQ.int_le_of_mul_le_mul_right h' hcf

theorem ratq_le_of_mul_pos_left {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.le (RatQ.mul c a) (RatQ.mul c b)) : RatQ.le a b :=
  ratq_le_of_mul_pos_right hc
    (RatQ.le_congr (RatQ.mul_comm_eqv c a) (RatQ.mul_comm_eqv c b) h)

theorem ratq_eqv_of_mul_pos_right {a b c : RatQ} (hc : RatQ.lt RatQ.zero c)
    (h : RatQ.eqv (RatQ.mul a c) (RatQ.mul b c)) : RatQ.eqv a b :=
  RatQ.le_antisymm_eqv
    (ratq_le_of_mul_pos_right hc (RatQ.le_of_eqv h))
    (ratq_le_of_mul_pos_right hc (RatQ.le_of_eqv (RatQ.eqv_symm h)))

theorem ratq_mul_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.mul a b) := by
  have han : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  have hbn : (0 : Int) < b.num := RatQ.pos_num_of_zero_lt hb
  show (0 : Int) * ((a.den * b.den : Nat) : Int) < (a.num * b.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact RatQ.int_mul_pos han hbn

theorem ratq_divPos_mul_cancel_eqv (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul (RatQ.divPos a b hb) b) a := by
  have hle1 : RatQ.le (RatQ.divPos a b hb) (RatQ.divPos a b hb) := RatQ.le_refl _
  have h1 : RatQ.le a (RatQ.mul (RatQ.divPos a b hb) b) := (RatQ.divPos_le_iff a b _ hb).mp hle1
  have h2 : RatQ.le (RatQ.mul (RatQ.divPos a b hb) b) a := (RatQ.le_divPos_iff a b _ hb).mp hle1
  exact RatQ.le_antisymm_eqv h2 h1

theorem ratq_mul_divPos_cancel_eqv (a b : RatQ) (hb : RatQ.lt RatQ.zero b) :
    RatQ.eqv (RatQ.mul b (RatQ.divPos a b hb)) a :=
  RatQ.eqv_trans (RatQ.mul_comm_eqv b (RatQ.divPos a b hb)) (ratq_divPos_mul_cancel_eqv a b hb)

theorem ratq_divPos_pos {a b : RatQ} (ha : RatQ.lt RatQ.zero a) (hb : RatQ.lt RatQ.zero b) :
    RatQ.lt RatQ.zero (RatQ.divPos a b hb) := by
  have han : (0 : Int) < a.num := RatQ.pos_num_of_zero_lt ha
  have hbd : (0 : Int) < (b.den : Int) := RatQ.den_int_pos b
  show (0 : Int) * ((a.den * b.num.toNat : Nat) : Int) < (a.num * (b.den : Int)) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact RatQ.int_mul_pos han hbd

theorem ratq_ofNat_pos {n : Nat} (hn : 0 < n) : RatQ.lt RatQ.zero (RatQ.ofNat n) := by
  show (0 : Int) * ((1 : Nat) : Int) < (n : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.ofNat_lt.mpr hn

theorem ratq_ofNat_add_eqv (m n : Nat) :
    RatQ.eqv (RatQ.ofNat (m + n)) (RatQ.add (RatQ.ofNat m) (RatQ.ofNat n)) := by
  show ((m + n : Nat) : Int) * ((1 * 1 : Nat) : Int) =
       ((m : Int) * ((1 : Nat) : Int) + (n : Int) * ((1 : Nat) : Int)) * ((1 : Nat) : Int)
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.natCast_add]

theorem ratq_ofNat_mul_eqv (m n : Nat) :
    RatQ.eqv (RatQ.ofNat (m * n)) (RatQ.mul (RatQ.ofNat m) (RatQ.ofNat n)) := by
  show ((m * n : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((m : Int) * (n : Int)) * ((1 : Nat) : Int)
  rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.natCast_mul]

theorem ratq_two_mul_half_eqv (a : RatQ) :
    RatQ.eqv (RatQ.mul (RatQ.ofNat 2) (RatQ.half a)) a := by
  have h2 : RatQ.eqv (RatQ.ofNat 2) (RatQ.add RatQ.one RatQ.one) := ratq_ofNat_add_eqv 1 1
  have hmul : RatQ.eqv (RatQ.mul (RatQ.ofNat 2) (RatQ.half a))
      (RatQ.mul (RatQ.add RatQ.one RatQ.one) (RatQ.half a)) :=
    RatQ.mul_eqv_congr h2 (RatQ.eqv_refl (RatQ.half a))
  have hdist := RatQ.add_mul_eqv RatQ.one RatQ.one (RatQ.half a)
  have hones := RatQ.add_eqv_congr (RatQ.one_mul_eqv (RatQ.half a)) (RatQ.one_mul_eqv (RatQ.half a))
  exact RatQ.eqv_trans hmul (RatQ.eqv_trans hdist (RatQ.eqv_trans hones (RatQ.half_add_half_eqv a)))

theorem ratq_le_abs (a : RatQ) : RatQ.le a (RatQ.abs a) := by
  show a.num * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  apply RatQ.int_mul_le_mul_of_nonneg_right _ (RatQ.den_int_nonneg a)
  cases a.num with
  | ofNat n => exact Int.le_refl (n : Int)
  | negSucc k =>
    exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero k)) (Int.natCast_nonneg (k + 1))

theorem ratq_neg_le_abs (a : RatQ) : RatQ.le (RatQ.neg a) (RatQ.abs a) := by
  show (-a.num) * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  apply RatQ.int_mul_le_mul_of_nonneg_right _ (RatQ.den_int_nonneg a)
  cases a.num with
  | ofNat n =>
    cases n with
    | zero => exact Int.le_refl 0
    | succ k =>
      have hneg : -((k + 1 : Nat) : Int) ≤ 0 :=
        Int.le_of_lt (int_neg_lt_zero_of_pos (Int.ofNat_lt.mpr (Nat.zero_lt_succ k)))
      exact Int.le_trans hneg (Int.natCast_nonneg (k + 1))
  | negSucc k =>
    have hEq : -(Int.negSucc k) = ((k + 1 : Nat) : Int) := rfl
    rw [hEq]
    exact Int.le_refl _

theorem ratq_sq_pos_of_not_eqv_zero {a : RatQ} (h : ¬ RatQ.eqv a RatQ.zero) :
    RatQ.lt RatQ.zero (RatQ.sq a) := by
  have hne : a.num ≠ 0 := by
    intro h0
    apply h
    show a.num * ((1 : Nat) : Int) = 0 * (a.den : Int)
    rw [h0, Int.zero_mul, Int.zero_mul]
  show (0 : Int) * ((a.den * a.den : Nat) : Int) < (a.num * a.num) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact int_sq_pos_of_ne_zero hne

theorem ratq_add_lt_add_of_le_of_lt {a b c d : RatQ} (hab : RatQ.le a b) (hcd : RatQ.lt c d) :
    RatQ.lt (RatQ.add a c) (RatQ.add b d) := by
  have h1 : RatQ.le RatQ.zero (RatQ.sub b a) := ratq_sub_nonneg_of_le hab
  have h2 : RatQ.lt RatQ.zero (RatQ.sub d c) := ratq_sub_pos_of_lt hcd
  have hsum : RatQ.lt RatQ.zero (RatQ.add (RatQ.sub b a) (RatQ.sub d c)) := by
    have hlt := RatQ.lt_add_of_pos_right (RatQ.sub b a) (RatQ.sub d c) h2
    exact RatQ.lt_of_le_of_lt h1 hlt
  have heqv : RatQ.eqv (RatQ.add (RatQ.sub b a) (RatQ.sub d c))
      (RatQ.sub (RatQ.add b d) (RatQ.add a c)) := by
    have hstep1 := RatQ.add_assoc_eqv b (RatQ.neg a) (RatQ.add d (RatQ.neg c))
    have hstep2 := RatQ.add_assoc_eqv (RatQ.neg a) d (RatQ.neg c)
    have hstep3 := RatQ.add_eqv_congr (RatQ.add_comm_eqv (RatQ.neg a) d) (RatQ.eqv_refl (RatQ.neg c))
    have hstep4 := RatQ.add_assoc_eqv d (RatQ.neg a) (RatQ.neg c)
    have hmid := RatQ.eqv_trans (RatQ.eqv_symm hstep2) (RatQ.eqv_trans hstep3 hstep4)
    have hcomb := RatQ.eqv_trans hstep1 (RatQ.add_eqv_congr (RatQ.eqv_refl b) hmid)
    have hcomb2 := RatQ.eqv_trans hcomb (RatQ.eqv_symm (RatQ.add_assoc_eqv b d (RatQ.add (RatQ.neg a) (RatQ.neg c))))
    exact RatQ.eqv_trans hcomb2
      (RatQ.add_eqv_congr (RatQ.eqv_refl (RatQ.add b d)) (RatQ.eqv_symm (ratq_neg_add_eqv a c)))
  exact ratq_lt_of_sub_pos (ratq_lt_of_eqv_right heqv hsum)

theorem ratq_maxQ_le_of_le {a b c : RatQ} (ha : RatQ.le a c) (hb : RatQ.le b c) :
    RatQ.le (RatQ.maxQ a b) c := by
  unfold RatQ.maxQ
  cases RatQ.bleRat a b with
  | true => exact hb
  | false => exact ha

theorem ratq_maxQ_eqv_left {a b : RatQ} (h : RatQ.le b a) : RatQ.eqv (RatQ.maxQ a b) a := by
  unfold RatQ.maxQ
  cases hle : RatQ.bleRat a b with
  | true => exact RatQ.le_antisymm_eqv h ((RatQ.bleRat_iff a b).mp hle)
  | false => exact RatQ.eqv_refl a

theorem ratq_maxQ_eqv_right {a b : RatQ} (h : RatQ.le a b) : RatQ.eqv (RatQ.maxQ a b) b := by
  unfold RatQ.maxQ
  have ht : RatQ.bleRat a b = true := (RatQ.bleRat_iff a b).mpr h
  rw [ht]
  exact RatQ.eqv_refl b

theorem ratq_mul_maxQ_nonneg_left {c a b : RatQ} (hc : RatQ.le RatQ.zero c) :
    RatQ.eqv (RatQ.mul c (RatQ.maxQ a b)) (RatQ.maxQ (RatQ.mul c a) (RatQ.mul c b)) := by
  cases ratq_le_total a b with
  | inl hab =>
    have hcm := RatQ.mul_le_mul_of_nonneg_left hab hc
    exact RatQ.eqv_trans
      (RatQ.mul_eqv_congr (RatQ.eqv_refl c) (ratq_maxQ_eqv_right hab))
      (RatQ.eqv_symm (ratq_maxQ_eqv_right hcm))
  | inr hba =>
    have hcm := RatQ.mul_le_mul_of_nonneg_left hba hc
    exact RatQ.eqv_trans
      (RatQ.mul_eqv_congr (RatQ.eqv_refl c) (ratq_maxQ_eqv_left hba))
      (RatQ.eqv_symm (ratq_maxQ_eqv_left hcm))

/-! ### 3. Constructive Finite `RatQ` Summations (`sumFinQ`, `sumListQ`) -/

/-- Exact `RatQ` sum over `Fin n` via single-argument structural recursion. -/
def sumFinQ : (n : Nat) → (Fin n → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | n + 1, f =>
    RatQ.add (sumFinQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
             (f ⟨n, Nat.lt_succ_self n⟩)

/-- Exact `RatQ` sum over a `List RatQ`. -/
def sumListQ : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (sumListQ xs)

theorem sumFinQ_zero (f : Fin 0 → RatQ) : sumFinQ 0 f = RatQ.zero := rfl

theorem sumFinQ_succ (n : Nat) (f : Fin (n + 1) → RatQ) :
    sumFinQ (n + 1) f =
      RatQ.add (sumFinQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (f ⟨n, Nat.lt_succ_self n⟩) := rfl

theorem sumFinQ_congr_eqv {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.eqv (f i) (g i)) :
    RatQ.eqv (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    rw [sumFinQ_succ, sumFinQ_succ]
    exact RatQ.add_eqv_congr
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinQ_le_of_pointwise {n : Nat} {f g : Fin n → RatQ} (h : ∀ i, RatQ.le (f i) (g i)) :
    RatQ.le (sumFinQ n f) (sumFinQ n g) := by
  induction n with
  | zero => exact RatQ.le_refl RatQ.zero
  | succ n ih =>
    rw [sumFinQ_succ, sumFinQ_succ]
    exact RatQ.add_le_add
      (ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (h ⟨n, Nat.lt_succ_self n⟩)

theorem sumFinQ_add_eqv {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.add (f i) (g i))) (RatQ.add (sumFinQ n f) (sumFinQ n g)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (RatQ.add_zero_eqv RatQ.zero)
  | succ n ih =>
    rw [sumFinQ_succ, sumFinQ_succ, sumFinQ_succ]
    let sf := sumFinQ n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let sg := sumFinQ n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let fn := f ⟨n, Nat.lt_succ_self n⟩
    let gn := g ⟨n, Nat.lt_succ_self n⟩
    have h1 := RatQ.add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                                       (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                                  (RatQ.eqv_refl (RatQ.add fn gn))
    -- (sf + sg) + (fn + gn) == (sf + fn) + (sg + gn)
    have h2 := RatQ.add_assoc_eqv sf sg (RatQ.add fn gn)
    have h3 := RatQ.eqv_symm (RatQ.add_assoc_eqv sg fn gn)
    have h4 := RatQ.add_eqv_congr (RatQ.add_comm_eqv sg fn) (RatQ.eqv_refl gn)
    have h5 := RatQ.add_assoc_eqv fn sg gn
    have hmid := RatQ.eqv_trans h3 (RatQ.eqv_trans h4 h5)
    have h6 := RatQ.eqv_trans h2 (RatQ.add_eqv_congr (RatQ.eqv_refl sf) hmid)
    have h7 := RatQ.eqv_symm (RatQ.add_assoc_eqv sf fn (RatQ.add sg gn))
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h6 h7)

theorem sumFinQ_neg_eqv {n : Nat} (f : Fin n → RatQ) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.neg (f i))) (RatQ.neg (sumFinQ n f)) := by
  induction n with
  | zero => exact RatQ.eqv_refl RatQ.zero
  | succ n ih =>
    rw [sumFinQ_succ, sumFinQ_succ]
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (RatQ.eqv_refl _))
      (RatQ.eqv_symm (ratq_neg_add_eqv _ _))

theorem sumFinQ_sub_eqv {n : Nat} (f g : Fin n → RatQ) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.sub (f i) (g i))) (RatQ.sub (sumFinQ n f) (sumFinQ n g)) :=
  RatQ.eqv_trans (sumFinQ_add_eqv f (fun i => RatQ.neg (g i)))
    (RatQ.add_eqv_congr (RatQ.eqv_refl _) (sumFinQ_neg_eqv g))

theorem sumFinQ_scale_left_eqv {n : Nat} (c : RatQ) (f : Fin n → RatQ) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.mul c (f i))) (RatQ.mul c (sumFinQ n f)) := by
  induction n with
  | zero => exact RatQ.eqv_symm (ratq_mul_zero_eqv c)
  | succ n ih =>
    rw [sumFinQ_succ, sumFinQ_succ]
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (RatQ.eqv_refl _))
      (RatQ.eqv_symm (RatQ.mul_add_eqv c _ _))

theorem sumFinQ_scale_right_eqv {n : Nat} (f : Fin n → RatQ) (c : RatQ) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.mul (f i) c)) (RatQ.mul (sumFinQ n f) c) :=
  RatQ.eqv_trans
    (sumFinQ_congr_eqv (fun i => RatQ.mul_comm_eqv (f i) c))
    (RatQ.eqv_trans (sumFinQ_scale_left_eqv c f) (RatQ.mul_comm_eqv c (sumFinQ n f)))

theorem sumFinQ_const_eqv (n : Nat) (c : RatQ) :
    RatQ.eqv (sumFinQ n (fun _ => c)) (RatQ.mul (RatQ.ofNat n) c) := by
  induction n with
  | zero => exact RatQ.eqv_symm (ratq_zero_mul_eqv c)
  | succ n ih =>
    rw [sumFinQ_succ]
    have h1 := RatQ.add_eqv_congr ih (RatQ.eqv_symm (RatQ.one_mul_eqv c))
    have h2 := RatQ.eqv_symm (RatQ.add_mul_eqv (RatQ.ofNat n) RatQ.one c)
    have h3 := RatQ.mul_eqv_congr (RatQ.eqv_symm (ratq_ofNat_add_eqv n 1)) (RatQ.eqv_refl c)
    exact RatQ.eqv_trans h1 (RatQ.eqv_trans h2 h3)

theorem sumFinQ_le_mul_card {n : Nat} {f : Fin n → RatQ} {bound : RatQ}
    (h : ∀ i, RatQ.le (f i) bound) :
    RatQ.le (sumFinQ n f) (RatQ.mul (RatQ.ofNat n) bound) :=
  ratq_le_of_eqv_right (sumFinQ_const_eqv n bound) (sumFinQ_le_of_pointwise h)

theorem sumFinQ_nonneg {n : Nat} {f : Fin n → RatQ} (h : ∀ i, RatQ.le RatQ.zero (f i)) :
    RatQ.le RatQ.zero (sumFinQ n f) := by
  have hz : RatQ.eqv (sumFinQ n (fun _ => RatQ.zero)) RatQ.zero :=
    RatQ.eqv_trans (sumFinQ_const_eqv n RatQ.zero) (ratq_mul_zero_eqv (RatQ.ofNat n))
  exact ratq_le_of_eqv_left hz (sumFinQ_le_of_pointwise h)

theorem sumFinQ_swap_eqv {m n : Nat} (f : Fin m → Fin n → RatQ) :
    RatQ.eqv (sumFinQ m (fun i => sumFinQ n (fun j => f i j)))
             (sumFinQ n (fun j => sumFinQ m (fun i => f i j))) := by
  induction m with
  | zero =>
    have hzero : RatQ.eqv (sumFinQ n (fun _ => RatQ.zero)) RatQ.zero :=
      RatQ.eqv_trans (sumFinQ_const_eqv n RatQ.zero) (ratq_mul_zero_eqv (RatQ.ofNat n))
    exact RatQ.eqv_symm hzero
  | succ m ih =>
    rw [sumFinQ_succ]
    have h1 := RatQ.add_eqv_congr
      (ih (fun i j => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
      (RatQ.eqv_refl (sumFinQ n (fun j => f ⟨m, Nat.lt_succ_self m⟩ j)))
    have h2 := RatQ.eqv_symm
      (sumFinQ_add_eqv (fun j => sumFinQ m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ j))
                       (fun j => f ⟨m, Nat.lt_succ_self m⟩ j))
    exact RatQ.eqv_trans h1 h2

/-- Bridge between `sumFinQ` on integer values and `ConstellationCore.FinSum.finSum` (`Pillar 14`). -/
theorem sumFinQ_ofInt_eqv_finSum : ∀ (n : Nat) (f : Fin n → Int),
    RatQ.eqv (sumFinQ n (fun i => RatQ.ofInt (f i)))
             (RatQ.ofInt (ConstellationCore.FinSum.finSum n f))
  | 0, _ => RatQ.eqv_refl RatQ.zero
  | n + 1, f => by
    rw [sumFinQ_succ, ConstellationCore.FinSum.finSum_succ]
    have ih := sumFinQ_ofInt_eqv_finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hadd : ∀ a b : Int, RatQ.eqv (RatQ.add (RatQ.ofInt a) (RatQ.ofInt b)) (RatQ.ofInt (a + b)) := by
      intro a b
      show (a * ((1 : Nat) : Int) + b * ((1 : Nat) : Int)) * ((1 : Nat) : Int) =
           (a + b) * ((1 * 1 : Nat) : Int)
      rw [Nat.mul_one, Int.natCast_one, Int.mul_one, Int.mul_one, Int.mul_one, Int.mul_one]
    exact RatQ.eqv_trans
      (RatQ.add_eqv_congr ih (RatQ.eqv_refl (RatQ.ofInt (f ⟨n, Nat.lt_succ_self n⟩))))
      (hadd _ _)

/-- Bridge between `sumFinQ` on integer values and `ConstellationCore.LinAlg.sumFin` (`Pillar 2`). -/
theorem sumFinQ_ofInt_eqv_linAlg_sumFin (n : Nat) (f : Fin n → Int) :
    RatQ.eqv (sumFinQ n (fun i => RatQ.ofInt (f i)))
             (RatQ.ofInt (ConstellationCore.LinAlg.sumFin f)) :=
  sumFinQ_ofInt_eqv_finSum n f

end DroOtCert.RatQBridge
