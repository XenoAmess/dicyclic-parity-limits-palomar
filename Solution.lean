module

public import Std

@[expose] public section
section -- Bounds

/-!
Positive series truncated at L = 7. All summands are computed by the
Lean kernel, with no input tables. The coordinates j and J are shifted
up by 7. The outer sum uses p = j + J and l = a + b where a, b are
flag gaps, so its signed displacement is p − 14 − s − e.

Write P(n) = odd(n) / 2^tri(n). Each flag weight has common denominator
W. Each kernel summand has denominator K. This is checked in weight_exact,
summand_exact and tail_exact. The four certificates compare integers after
clearing the common scale W²K. The analytic majorant on the omitted tails
and the identification with the group probabilities are separate steps.
-/

namespace Dicyclic.Bounds

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

def sigma : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sigma n f + f n

def odd : Nat → Nat
  | 0 => 1
  | n+1 => odd n * (2^(n+1)-1)

def tri (n : Nat) := n*(n+1)/2

/-- Number of binary r by c matrices spanning a fixed nonzero vector.
The r = 0 row is a dummy value multiplied by zero. Expose the first
column, separating zero, the specified vector, and all other choices.
The last case lifts every remaining column in two ways. -/
def hit : Nat → Nat → Nat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => hit (r+1) c + 2^((r+1)*c) + (2^(r+1)-2)*2^c*hit r c
termination_by structural _ c => c

def W := 2^112 * odd 14
def K := 2^1500 * odd 23 * odd 23
def scale := W * W * K

def exponent (s e j a : Nat) : Nat :=
  let x := j - a
  (x*x + j*j + 84 + 14*s + 7*e) - (13+s)*x - (13+s+e)*j

def weight (s e j a : Nat) : Nat :=
  2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)

/-- Group flag pairs by p and l, reconstructing J = p − j, b = l − a. -/
def mass (s e p l : Nat) : Nat :=
  sigma (p+1) fun j =>
    if j ≤ 14 ∧ p-j ≤ 14 then
      sigma (l+1) fun a =>
        if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0
    else 0

def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))

def subtotal (s e p : Nat) (top : Bool) : Nat :=
  sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)

def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)

def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))

def bracket (s e target : Nat) : Prop :=
  target * (truncated s e false + tail) < truncated s e true * 10^12 ∧
  (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false


/-- Every odd denominator product divides its larger counterpart. -/
theorem odd_div {a n : Nat} (h : a ≤ n) : odd n / odd a * odd a = odd n := by
  apply Nat.div_mul_cancel
  induction n with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact Nat.dvd_refl _
  | succ n ih =>
    by_cases he : a = n+1
    · subst a
      exact Nat.dvd_refl _
    · rw [odd]
      exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n

private theorem checked {n i : Nat} {f : Nat → Bool} (h : allBelow n f = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    by_cases eq : i = n
    · subst i
      exact h.2
    · exact ih h.1 (by omega)

def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)

private theorem offsets :
    allBelow 2 (fun s => allBelow 2 (fun e => allBelow 15 (fun j => allBelow (j+1)
      (fun a => decide ((exponent s e j a : Int) = signed s e j a ∧
        exponent s e j a ≤ 112))))) = true := by decide +kernel

/-- Shifted natural coordinates encode exactly the signed exponent. -/
theorem exponent_correct {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    (exponent s e j a : Int) = signed s e j a ∧ exponent s e j a ≤ 112 := by
  have h := checked (i := s) offsets (by omega)
  have h' := checked (i := e) h (by omega)
  have h'' := checked (i := j) h' (by omega)
  exact of_decide_eq_true (checked (i := a) h'' (by omega))

theorem weight_exact {s e j a : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hj : j ≤ 14) (ha : a ≤ j) :
    weight s e j a * 2^(exponent s e j a) * odd a = W * 2^(tri a) := by
  have h := (exponent_correct hs he hj ha).2
  have hd := odd_div (Nat.le_trans ha hj)
  have hp := Nat.pow_sub_mul_pow 2 (show exponent s e j a ≤ 112 + tri a by omega)
  unfold weight W
  rw [Nat.mul_right_comm _ (odd 14 / odd a), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

theorem kernel_exact {h k r c b : Nat} (hh : h ≤ 21) (hk : k ≤ 23)
    (hr : r ≤ 51) (hc : c ≤ 22) (ht : h ≤ 7 ∨ k ≤ 7) :
    ((odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))) *
      2^(h*k+k+r*c) * odd h * odd k = K * b * 2^(tri h) * 2^(tri k) := by
  have hrc := Nat.mul_le_mul hr hc
  have hhk : h*k ≤ 161 := by
    rcases ht with ht | ht
    · exact Nat.mul_le_mul ht hk
    · have := Nat.mul_le_mul hh ht
      omega
  have hp := Nat.pow_sub_mul_pow 2
    (show h*k+k+r*c ≤ 1500 + tri h + tri k by omega)
  have hd := odd_div (show h ≤ 23 by omega)
  have hd' := odd_div hk
  rw [Nat.mul_assoc _ (2^(1500 + tri h + tri k - (h*k+k+r*c))) _, hp, Nat.pow_add,
      Nat.pow_add]
  unfold K
  calc
    _ = (odd 23 / odd h * odd h) * (odd 23 / odd k * odd k) * b *
        2^1500 * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [hd, hd']; ac_rfl

theorem bounds {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    h ≤ 21 ∧ k ≤ 23 ∧ k+l ≤ 51 ∧ h+e ≤ 22 ∧ (h ≤ 7 ∨ k ≤ 7) := by
  omega

theorem tail_exact :
    tail * 2^64 = 512 * (432 * 2^8 + 81) * scale ∧ 0 < scale := by decide +kernel

theorem summand_exact {s e p l t : Nat} (hs : s ≤ 1) (he : e ≤ 1)
    (hp : p ≤ 28) (hl : l ≤ p) (ht : t ≤ 7) (top : Bool) :
    let h := t + (p - (14+s+e))
    let k := t + (14+s+e-p)
    let r := k+l
    let c := h+e
    let q := 2^(r*c)
    let b := if top then q + (2^k-1)*hit r c else 2^k*q
    summand s e p l t top * 2^(h*k+k+r*c) * odd h * odd k =
      K * b * 2^(tri h) * 2^(tri k) := by
  obtain ⟨hh, hk, hr, hc, hm⟩ := bounds hs he hp hl ht
  exact kernel_exact hh hk hr hc hm

/-- Window for an arbitrary rational ratio a/b in units of 10⁻¹². -/
def window (target a b : Nat) :=
  target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b

/-- Arbitrary rational tail increments bounded by the proposed majorant.
This is a conditional arithmetic implication only. -/
theorem enclosure {s e target : Nat} (valid : bracket s e target)
    (a b d : Nat) (hd : 0 < d) (ha : a ≤ tail*d) (hb : b ≤ tail*d) :
    window target (truncated s e true*d + a) (truncated s e false*d + b) := by
  obtain ⟨lo, hi⟩ := valid
  have l := Nat.mul_lt_mul_of_pos_right lo hd
  have u := Nat.mul_lt_mul_of_pos_right hi hd
  constructor
  · calc
      _ ≤ target * (truncated s e false*d + tail*d) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left hb _)
      _ = target * (truncated s e false + tail) * d := by rw [← Nat.add_mul, Nat.mul_assoc]
      _ < _ := l
      _ = truncated s e true*d * 10^12 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · calc
      _ ≤ (truncated s e true*d + tail*d) * 10^12 :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left ha _)
      _ = (truncated s e true + tail) * 10^12 * d := by rw [← Nat.add_mul]; ac_rfl
      _ < _ := u
      _ = (target+1) * (truncated s e false*d) := by rw [Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem separated {x y a b c d : Nat} (h : window x a b) (g : window y c d)
    (hxy : y < x) : c*b < a*d := by
  have hb : 0 < b := by
    have h' := h.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  have hd : 0 < d := by
    have h' := g.2
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at h'
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := 10^12)
  calc
    _ = c*10^12*b := by ac_rfl
    _ < (y+1)*d*b := Nat.mul_lt_mul_of_pos_right g.2 hb
    _ ≤ x*d*b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hxy)
    _ = x*b*d := by ac_rfl
    _ < a*10^12*d := Nat.mul_lt_mul_of_pos_right h.1 hd
    _ = _ := by ac_rfl

theorem even_zero : bracket 0 0 641282638668 := by unfold bracket; decide +kernel
theorem odd_zero : bracket 1 0 640855225347 := by unfold bracket; decide +kernel
theorem even_nonzero : bracket 0 1 644055151948 := by unfold bracket; decide +kernel
theorem odd_nonzero : bracket 1 1 644055151948 := by unfold bracket; decide +kernel

/-- The two zero-square truncations stay strictly separated for all
rational perturbations in the allowed error ranges. -/
theorem parity_gap (a b c d m n : Nat) (hm : 0 < m) (hn : 0 < n)
    (ha : a ≤ tail*m) (hb : b ≤ tail*m) (hc : c ≤ tail*n) (hd : d ≤ tail*n) :
    (truncated 1 0 true*n + c) * (truncated 0 0 false*m + b) <
      (truncated 0 0 true*m + a) * (truncated 1 0 false*n + d) :=
  separated (enclosure even_zero a b m hm ha hb) (enclosure odd_zero c d n hn hc hd)
    (by decide)

end Dicyclic.Bounds

end
section -- MixedBase

/-! Positive series with m = 2d. The offset coordinates are shifted up by six.
The two flag sums p and v range from 0 to 24. For each pair of sums the
intersection variables h and k are determined by t = min(h,k).
All comparisons use integer arithmetic in the kernel. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 24000

def power (d : Nat) := 380 + (2*d+19)*(2*d+32)
def amplitude (d : Nat) := 2^84 * odd (d+12)
def common (d : Nat) := 2^(power d) * odd 19 * odd 19
def scaleD (d : Nat) := amplitude d * amplitude d * common d

def energy (s i : Nat) := i*i + 30 + 6*s - (11+s)*i

def wt (s d i j : Nat) : Nat :=
  let a := d+j-i
  2^(84 + tri a - (energy s i + energy s j)) * (odd (d+12) / odd a)

def block (s d p v : Nat) : Nat :=
  sigma (p+1) fun i =>
    if i ≤ 12 ∧ p-i ≤ 12 then
      sigma (v+1) fun j =>
        if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then
          wt s d i j * wt s d (p-i) (v-j) else 0
    else 0

def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)

def series (s d : Nat) (top : Bool) :=
  sigma 25 fun p => sigma 25 fun v =>
    block s d p v * sigma 7 (fun t => term s d p v t top)

def errorD (d : Nat) :=
  512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))

def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)

end Dicyclic.Mixed

end
section -- MixedScale

/-! Identify the unsigned terms of the even-multiplicity certificate.
No bound on d is needed for clearing denominators. -/
namespace Dicyclic.Mixed
open Dicyclic.Bounds

theorem energy_exact {s i : Nat} (hs : s ≤ 1) (hi : i ≤ 12) :
    (energy s i : Int) = ((i:Int)-6)*(i-6+1-s) ∧ energy s i ≤ 42 := by
  have h : ∀ s : Fin 2, ∀ i : Fin 13, (energy s.val i.val : Int) =
      ((i.val:Int)-6)*((i.val:Int)-6+1-s.val) ∧ energy s.val i.val ≤ 42 := by
    decide +kernel
  exact h ⟨s,by omega⟩ ⟨i,by omega⟩

theorem wt_exact {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    wt s d i j * 2^(energy s i + energy s j) * odd (d+j-i) =
    amplitude d * 2^(tri (d+j-i)) := by
  have h1 := (energy_exact hs hi).2
  have h2 := (energy_exact hs hj).2
  have hd := odd_div (show d+j-i ≤ d+12 by omega)
  have hp := Nat.pow_sub_mul_pow 2
    (show energy s i + energy s j ≤ 84 + tri (d+j-i) by omega)
  unfold wt amplitude
  rw [Nat.mul_right_comm _ (odd (d+12) / odd (d+j-i)), hp, Nat.mul_assoc, hd, Nat.pow_add]
  ac_rfl

/-- The numerator and denominator terms differ by the matrix factor. -/
theorem clear (d h k a b : Nat) (hh : h ≤ 19) (hk : k ≤ 19)
    (ha : a ≤ power d) :
    ((odd 19 / odd h)*(odd 19 / odd k)*b*2^(power d+tri h+tri k-a)) *
      2^a * odd h * odd k = common d * b * 2^(tri h) * 2^(tri k) := by
  unfold common
  generalize power d = L at *
  have hp := Nat.pow_sub_mul_pow 2 (show a ≤ L+tri h+tri k by omega)
  rw [Nat.mul_assoc _ (2^(L+tri h+tri k-a)) _, hp, Nat.pow_add, Nat.pow_add]
  calc
    _ = (odd 19 / odd h * odd h) * (odd 19 / odd k * odd k) * b *
        2^(L) * 2^(tri h) * 2^(tri k) := by ac_rfl
    _ = _ := by rw [odd_div hh, odd_div hk]; ac_rfl

theorem dimensions {s d i j u v t : Nat} (hs : s ≤ 1) (hj : j ≤ 12)
    (hv : v ≤ 12) (ht : t ≤ 6) (hi : i ≤ d+j) (hu : u ≤ d+v) :
    let h := t + (j+v-(12+s))
    let k := t + (12+s-(j+v))
    h ≤ 19 ∧ k ≤ 19 ∧ (h+2*d+12+s-(i+u)) = k+(d+j-i)+(d+v-u) := by
  omega

theorem evaluated {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24) (ht : t ≤ 6) :
    let h := t + (v-(12+s))
    let k := t + (12+s-v)
    let c := h+2*d
    let r := c+12+s-p
    term s d p v t true * 2^(h*k+k+r*c) * odd h * odd k =
      common d * (2^(r*c)+(2^k-1)*hit r c) * 2^(tri h) * 2^(tri k) ∧
    term s d p v t false * 2^(h*k) * odd h * odd k =
      common d * 2^(tri h) * 2^(tri k) := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hh : h ≤ 19 := by unfold h; omega
  have hk : k ≤ 19 := by unfold k; omega
  have rc := Nat.mul_le_mul (show r ≤ 2*d+32 by unfold r c; omega)
      (show c ≤ 2*d+19 by unfold c; omega)
  rw [Nat.mul_comm (2*d+32) (2*d+19)] at rc
  have small := Nat.mul_le_mul hh hk
  have large : h*k+k+r*c ≤ power d := by unfold power; omega
  constructor
  · exact clear d h k _ _ hh hk large
  · have eq := clear d h k (h*k) 1 hh hk (by omega)
    simp only [Nat.mul_one] at eq
    exact eq

theorem tail_scaled (d : Nat) :
    errorD d * 2^49 = 512 * (432 * 2^7 + 81) * scaleD d := by
  have dv (n : Nat) (hn : n ≤ 84) : scaleD d / 2^n * 2^n = scaleD d := by
    apply Nat.div_mul_cancel
    unfold scaleD amplitude
    exact Nat.dvd_trans (Nat.pow_dvd_pow 2 hn)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_trans (Nat.dvd_mul_right _ _)
        (Nat.dvd_mul_right _ _)))
  have h := dv 42 (by decide)
  have g := dv 49 (by decide)
  unfold errorD
  rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_assoc 81, g, Nat.mul_assoc 432,
      show (2:Nat)^49 = 2^42 * 2^7 by decide, ← Nat.mul_assoc (scaleD d / 2^42), h]
  rw [Nat.mul_assoc 512, Nat.add_mul, Nat.mul_assoc 432, Nat.mul_comm (2^7)]
end Dicyclic.Mixed

end
section -- Tails

/-!
Rational truncations for the positive series of §6. The partial sums use
symmetric lists for the four signed coordinates and a nonnegative list for
the last one. Bounds on *every* larger box give bounds on the sum represented
by its lower cut, without needing a library of real analysis.
-/
namespace Dicyclic.Tails

set_option maxHeartbeats 600000

def q (n : Nat) : Rat := (1/2 : Rat)^n

@[simp] theorem q_zero : q 0 = 1 := by simp [q]
theorem q_step (n : Nat) : q (n+1) = q n * (1/2) := Rat.pow_succ _ _
theorem q_pos (n : Nat) : 0 < q n := Rat.pow_pos (by decide +kernel)
theorem q_nn (n : Nat) : 0 ≤ q n := Rat.le_of_lt (q_pos n)

theorem q_mono {n m : Nat} (h : n ≤ m) : q m ≤ q n := by
  induction h with
  | refl => exact Rat.le_refl
  | @step m _ ih =>
    rw [q_step]
    have := q_nn m
    grind

theorem q_one (n : Nat) : q n ≤ 1 := by
  simpa only [q_zero] using q_mono (Nat.zero_le n)

def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))

theorem P_unit (n : Nat) : 0 ≤ P n ∧ P n ≤ 1 := by
  induction n with
  | zero => rw [P]; decide +kernel
  | succ n ih =>
    rw [P]
    have hn : 0 ≤ 1 - q (n+1) := by have := q_one (n+1); grind
    have hu : 1 - q (n+1) ≤ 1 := by have := q_nn (n+1); grind
    exact ⟨Rat.mul_nonneg ih.1 hn, Rat.le_trans
      (Rat.mul_le_mul_of_nonneg_left hu ih.1) (by rw [Rat.mul_one]; exact ih.2)⟩

theorem P_relative {a b : Nat} (h : a ≤ b) :
    P a * (1 - q a + q b) ≤ P b ∧ P b ≤ P a := by
  induction h with
  | refl => constructor <;> grind
  | @step b _ ih =>
    rw [P]
    have h1 := Rat.mul_le_mul_of_nonneg_right ih.2 (q_nn (b+1))
    have h2 := Rat.mul_nonneg (P_unit b).1 (q_nn (b+1))
    rw [q_step] at h1 h2 ⊢
    grind

theorem P_floor (b : Nat) : 1/4 ≤ P b := by
  cases b with
  | zero => rw [P]; decide +kernel
  | succ n =>
    have h := (P_relative (show 1 ≤ n+1 by omega)).1
    rw [show P 1 = 1/2 by decide +kernel, show q 1 = 1/2 by decide +kernel] at h
    have := q_nn (n+1)
    grind

theorem P_pos (a : Nat) : 0 < P a := by have := P_floor a; grind

def recip (a : Nat) := (P a)⁻¹

theorem recip_pos (a : Nat) : 0 < recip a := Rat.inv_pos.mpr (P_pos a)
theorem recip_nn (a : Nat) : 0 ≤ recip a := Rat.le_of_lt (recip_pos a)
theorem recip_bound (a : Nat) : recip a ≤ 4 := by
  apply Rat.le_of_mul_le_mul_right _ (P_pos a)
  rw [recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos a))]
  have := P_floor a
  grind

/-- Relative reweighting, including all increments of the even multiplicity. -/
theorem recip_pair {a b : Nat} (h : a ≤ b) :
    recip a ≤ recip b ∧ (1 - q a) * recip b ≤ recip a := by
  have ha := P_pos a
  have hb := P_pos b
  have ea : P a * recip a = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt ha)
  have eb : P b * recip b = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt hb)
  obtain ⟨hl,hu⟩ := P_relative h
  have hlo : P a * (1-q a) ≤ P b := by
    have := Rat.mul_nonneg (P_unit a).1 (q_nn b)
    grind
  constructor
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← eb]
    exact Rat.mul_le_mul_of_nonneg_right hu (recip_nn b)
  · apply Rat.le_of_mul_le_mul_left _ ha
    rw [ea, ← Rat.mul_assoc]
    apply Rat.le_trans (b := P b * recip b) _ (by rw [eb]; exact Rat.le_refl)
    exact Rat.mul_le_mul_of_nonneg_right hlo (recip_nn b)

def signed : Nat → List Int
  | 0 => [0]
  | n+1 => (n+1 : Int) :: -(n+1 : Int) :: signed n

def unsigned : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: unsigned n

def sum {α : Type} : List α → (α → Rat) → Rat
  | [], _ => 0
  | a::xs, f => f a + sum xs f

def gauss (a i : Int) : Rat := q (i * (i + a)).toNat
def square (i : Nat) : Rat := q (i*i)
def Z (a : Int) (n : Nat) := sum (signed n) (gauss a)
def Y (n : Nat) := sum (unsigned n) square
def U (n : Nat) := 4 * q (n*(n+1))
def V (n : Nat) := 2 * q ((n+1)*(n+1))

private theorem gauss_each {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) :
    gauss a (n+1) ≤ q (n*(n+1)) ∧ gauss a (-(n+1)) ≤ q (n*(n+1)) := by
  have hv : (0 : Int) ≤ n+1 := by omega
  have h := Int.mul_le_mul_of_nonneg_left ha hv
  have h' := Int.mul_le_mul_of_nonneg_left ha' hv
  have hl : ((n*(n+1) : Nat) : Int) ≤ (n+1 : Int)*(n+1+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have hr : ((n*(n+1) : Nat) : Int) ≤ -(n+1 : Int)*(-(n+1)+a) := by
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  unfold gauss
  constructor <;> apply q_mono <;> omega

private theorem half {a b : Nat} (h : a+1 ≤ b) : q b ≤ q a * (1/2) := by
  rw [← q_step]
  exact q_mono h

theorem gauss_tail {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Z a n + U n ≤ Z a L + U L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show n*(n+1)+1 ≤ (n+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have h1 := gauss_each ha ha' n
    have hz : Z a (n+1) = gauss a (n+1) + (gauss a (-(n+1)) + Z a n) := by
      simp only [Z, signed, sum]
    rw [hz]
    unfold U at *
    grind

theorem square_tail {L n : Nat} (h : L ≤ n) : Y n + V n ≤ Y L + V L := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hq := half (show (n+1)*(n+1)+1 ≤ (n+1+1)*(n+1+1) by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    have hy : Y (n+1) = q ((n+1)*(n+1)) + Y n := by simp only [Y, unsigned, sum, square]
    rw [hy]
    unfold V at *
    grind

theorem gauss_total {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) (n : Nat) : Z a n ≤ 3 := by
  by_cases hn : 2 ≤ n
  · have h := gauss_tail ha ha' hn
    have hu : 0 ≤ U n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
    have h0 : Z a 2 + U 2 ≤ 3 := by
      have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl <;> decide +kernel
    grind
  · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    have : n = 0 ∨ n = 1 := by omega
    rcases ‹a = -1 ∨ a = 0 ∨ a = 1› with rfl | rfl | rfl <;>
      rcases ‹n = 0 ∨ n = 1› with rfl | rfl <;> decide +kernel

theorem square_total (n : Nat) : Y n ≤ 2 := by
  have h := square_tail (Nat.zero_le n)
  have hv : 0 ≤ V n := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have h0 : Y 0 + V 0 ≤ 2 := by decide +kernel
  grind

/-- Expose the first column. Combine the two exceptional columns into
one term of weight 2 q(R+1) and the other columns into weight 1-q(R). -/
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c

def factor (k r c : Nat) := q k + (1 - q k) * probability r c

theorem probability_unit (r c : Nat) : 0 ≤ probability r c ∧ probability r c ≤ 1 := by
  induction c generalizing r with
  | zero => cases r <;> rw [probability] <;> decide +kernel
  | succ c ih =>
    cases r with
    | zero => rw [probability]; decide +kernel
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      have hn : 0 ≤ 1 - q r := by have := q_one r; grind
      have h1 := Rat.mul_nonneg hn h.1
      have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
      have h3 := Rat.mul_nonneg (q_nn r) h'.1
      have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
      have h5 := q_nn r
      rw [probability, q_step]
      grind

theorem factor_unit (k r c : Nat) : 0 ≤ factor k r c ∧ factor k r c ≤ 1 := by
  have h := probability_unit r c
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have h1 := Rat.mul_nonneg hn h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have h3 := q_nn k
  unfold factor
  grind

/-- A single common increment of both matrix dimensions. -/
theorem first_column (r c : Nat) :
    probability (r+1) (c+1) ≤ probability r c + q r ∧
    probability r c ≤ probability (r+1) (c+1) + q r := by
  have h := probability_unit r c
  have h' := probability_unit (r+1) c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  have h3 := Rat.mul_nonneg (q_nn r) h'.1
  have h4 := Rat.mul_le_mul_of_nonneg_left h'.2 (q_nn r)
  have h5 := q_nn r
  rw [probability, q_step]
  grind

theorem diagonal (r c t : Nat) :
    probability (r+t) (c+t) + 2*q (r+t) ≤ probability r c + 2*q r ∧
    probability r c + 2*q (r+t) ≤ probability (r+t) (c+t) + 2*q r := by
  induction t with
  | zero => simp only [Nat.add_zero]; exact ⟨Rat.le_refl, Rat.le_refl⟩
  | succ t ih =>
    have := first_column (r+t) (c+t)
    rw [← Nat.add_assoc, ← Nat.add_assoc, q_step]
    grind

def eps := q 50
def slack := 1 - q 20

theorem factor_shift (k r c t : Nat) (hr : 52 ≤ r) :
    factor k (r+t) (c+t) ≤ factor k r c + eps ∧
    factor k r c ≤ factor k (r+t) (c+t) + eps := by
  have h := diagonal r c t
  have hq := q_nn (r+t)
  have hn : 0 ≤ 1 - q k := by have := q_one k; grind
  have hl := Rat.mul_le_mul_of_nonneg_left h.1 hn
  have hu := Rat.mul_le_mul_of_nonneg_left h.2 hn
  have hg := Rat.mul_nonneg hn hq
  have hk := Rat.mul_nonneg (q_nn k) (q_nn r)
  have h1 := q_mono hr
  have h2 : 2*q 52 ≤ eps := by decide +kernel
  unfold factor
  grind

theorem slack_pair {a b : Nat} (ha : 20 ≤ a) (h : a ≤ b) :
    recip a ≤ recip b ∧ slack * recip b ≤ recip a := by
  have h1 := recip_pair h
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_mono ha) (recip_nn b)
  unfold slack
  grind


variable {α : Type}

theorem sum_nonneg (xs : List α) {f : α → Rat} (h : ∀ i ∈ xs, 0 ≤ f i) :
    0 ≤ sum xs f := by
  induction xs with
  | nil => rw [sum]; exact Rat.le_refl
  | cons a xs ih =>
    rw [sum]
    exact Rat.add_nonneg (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem sum_mono (xs : List α) {f g : α → Rat} (h : ∀ i ∈ xs, f i ≤ g i) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp only [sum]; exact Rat.le_refl
  | cons a xs ih =>
    have h1 := h a (by simp)
    have h2 := ih fun i hi => h i (by simp [hi])
    simp only [sum]
    grind

theorem sum_left (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => a * f x) = a * sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.mul_add]

theorem sum_right (xs : List α) (a : Rat) (f : α → Rat) :
    sum xs (fun x => f x * a) = sum xs f * a := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => rw [sum, sum, ih, Rat.add_mul]

theorem sum_sub (xs : List α) (f g : α → Rat) :
    sum xs (fun x => f x - g x) = sum xs f - sum xs g := by
  induction xs with
  | nil => simp only [sum]; decide +kernel
  | cons x xs ih => rw [sum, sum, sum, ih]; grind

theorem signed_mono {L n : Nat} (h : L ≤ n) {f : Int → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ sum (signed n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    have hp2 := hp (-(n+1))
    simp only [signed, sum]
    grind

theorem unsigned_mono {L n : Nat} (h : L ≤ n) {f : Nat → Rat} (hp : ∀ i, 0 ≤ f i) :
    sum (unsigned L) f ≤ sum (unsigned n) f := by
  induction h with
  | refl => exact Rat.le_refl
  | @step n _ ih =>
    have hp1 := hp (n+1)
    simp only [unsigned, sum]
    grind

abbrev Kernel := Int → Int → Int → Int → Nat → Rat

def box (n : Nat) (f : Kernel) :=
  sum (signed n) fun i => sum (signed n) fun j =>
  sum (signed n) fun u => sum (signed n) fun v =>
  sum (unsigned n) fun b => f i j u v b

theorem box_sub (n : Nat) (f g : Kernel) :
    box n (fun i j u v b => f i j u v b - g i j u v b) = box n f - box n g := by
  simp only [box, sum_sub]

theorem box_left (n : Nat) (a : Rat) (f : Kernel) :
    box n (fun i j u v b => a * f i j u v b) = a * box n f := by
  simp only [box, sum_left]

theorem box_cmp (n : Nat) {f g : Kernel}
    (h : ∀ i ∈ signed n, ∀ j ∈ signed n, ∀ u ∈ signed n, ∀ v ∈ signed n,
      ∀ b ∈ unsigned n, f i j u v b ≤ g i j u v b) : box n f ≤ box n g := by
  unfold box
  exact sum_mono _ fun i hi => sum_mono _ fun j hj => sum_mono _ fun u hu =>
    sum_mono _ fun v hv => sum_mono _ fun b hb => h i hi j hj u hu v hv b hb

theorem box_mono {f : Kernel} {L n : Nat} (h : L ≤ n)
    (hp : ∀ i j u v b, 0 ≤ f i j u v b) : box L f ≤ box n f := by
  unfold box
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun j _ =>
    sum_nonneg _ fun u _ => sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro i _
  apply Rat.le_trans (signed_mono h fun j => sum_nonneg _ fun u _ =>
    sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro j _
  apply Rat.le_trans (signed_mono h fun u => sum_nonneg _ fun v _ =>
    sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro u _
  apply Rat.le_trans (signed_mono h fun v => sum_nonneg _ fun b _ => hp i j u v b)
  apply sum_mono; intro v _
  exact unsigned_mono h (hp i j u v)

/-- Exact product majorant: two flag-gap and two intersection denominators. -/
def major (a c : Int) : Kernel := fun i j u v b =>
  256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))

theorem major_exact (a c : Int) (n : Nat) :
    box n (major a c) = 256 * (Z a n * (Z c n * (Z a n * (Z c n * Y n)))) := by
  simp only [box, major, Z, Y, sum_left, sum_right]


theorem prod_le {a b c d : Rat} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a*c ≤ b*d := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hab hc)
      (Rat.mul_le_mul_of_nonneg_left hcd (Rat.le_trans ha hab))

private structure Range (l n M E : Rat) : Prop where
  nn : 0 ≤ l
  pos : 0 ≤ n
  hi : n ≤ M
  lo : l ≤ M
  err : n - l ≤ E
  em : 0 ≤ E

private theorem Range.mul {l n M E l' n' M' E' : Rat}
    (h : Range l n M E) (g : Range l' n' M' E') :
    Range (l*l') (n*n') (M*M') (E*M' + M*E') := by
  have hm := Rat.le_trans h.pos h.hi
  have gm := Rat.le_trans g.pos g.hi
  refine ⟨Rat.mul_nonneg h.nn g.nn, Rat.mul_nonneg h.pos g.pos,
    prod_le h.pos g.pos h.hi g.hi, prod_le h.nn g.nn h.lo g.lo, ?_,
    Rat.add_nonneg (Rat.mul_nonneg h.em gm) (Rat.mul_nonneg hm g.em)⟩
  have hl := Rat.mul_le_mul_of_nonneg_right h.err g.pos
  have hr := Rat.mul_le_mul_of_nonneg_left g.err h.nn
  have h1 := Rat.mul_le_mul_of_nonneg_left g.hi h.em
  have h2 := Rat.mul_le_mul_of_nonneg_right h.lo g.em
  grind

private theorem zRange {a : Int} (ha : -1 ≤ a) (ha' : a ≤ 1) {L n : Nat} (h : L ≤ n) :
    Range (Z a L) (Z a n) 3 (U L) := by
  have hu (b : Nat) : 0 ≤ U b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hz (b : Nat) : 0 ≤ Z a b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hz _, hz _, gauss_total ha ha' n, gauss_total ha ha' L, ?_, hu _⟩
  have ht := gauss_tail ha ha' h
  have := hu n
  grind

private theorem yRange {L n : Nat} (h : L ≤ n) : Range (Y L) (Y n) 2 (V L) := by
  have hv (b : Nat) : 0 ≤ V b := Rat.mul_nonneg (by decide +kernel) (q_nn _)
  have hy (b : Nat) : 0 ≤ Y b := sum_nonneg _ (fun i _ => q_nn _)
  refine ⟨hy _, hy _, square_total n, square_total L, ?_, hv _⟩
  have ht := square_tail h
  have := hv n
  grind

def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))

theorem major_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) :
    box n (major a c) - box L (major a c) ≤ tail L := by
  have x := zRange ha ha' h
  have y := zRange hc hc' h
  have e := (x.mul (y.mul (x.mul (y.mul (yRange h))))).err
  rw [major_exact, major_exact]
  unfold U V at e
  unfold tail
  grind

theorem dominated_tail {a c : Int} (ha : -1 ≤ a) (ha' : a ≤ 1)
    (hc : -1 ≤ c) (hc' : c ≤ 1) {L n : Nat} (h : L ≤ n) {f : Kernel}
    (hf : ∀ i j u v b, f i j u v b ≤ major a c i j u v b) :
    box n f ≤ box L f + tail L := by
  have hh := box_mono (f := fun i j u v b => major a c i j u v b - f i j u v b)
    h (fun i j u v b => (Rat.le_iff_sub_nonneg _ _).mp (hf i j u v b))
  rw [box_sub, box_sub] at hh
  have he := major_tail ha ha' hc hc' h
  grind


/-- Parameters d=0 give §6.1 and e=0 gives §6.2. The short
multiplicity is 2*d+e and the parity is s. -/
structure Params where
  s : Nat
  e : Nat
  d : Nat
  hs : s ≤ 1
  he : e ≤ 1

namespace Params

variable (p : Params)

def A : Int := 1 - (p.s : Int)
def C : Int := 1 - (p.s : Int) - (p.e : Int)
def gap (i j : Int) := ((p.d : Int) + j - i).toNat
def ok (i j : Int) := i ≤ (p.d : Int) + j
instance (i j : Int) : Decidable (p.ok i j) := by unfold ok; infer_instance

def h (j v : Int) (b : Nat) := b + (j + v - p.s - p.e).toNat
def k (j v : Int) (b : Nat) := b + ((p.s : Int) + p.e - j - v).toNat
def rows (i j u v : Int) (b : Nat) := p.k j v b + p.gap i j + p.gap u v
def cols (j v : Int) (b : Nat) := p.h j v b + 2*p.d + p.e
def F (i j u v : Int) (b : Nat) :=
  factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)

def bare (i j u v : Int) (b : Nat) :=
  gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v *
    (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))

def mass (i j u v : Int) (b : Nat) :=
  if p.ok i j ∧ p.ok u v then
    p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v))
  else 0

def kernel (top : Bool) : Kernel := fun i j u v b =>
  if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b

def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)

theorem bare_nn (i j u v : Int) (b : Nat) : 0 ≤ p.bare i j u v b := by
  unfold bare gauss
  repeat' first | apply Rat.mul_nonneg | apply q_nn | apply recip_nn

theorem mass_nn (i j u v : Int) (b : Nat) : 0 ≤ p.mass i j u v b := by
  unfold mass
  split
  · exact Rat.mul_nonneg (p.bare_nn i j u v b) (Rat.mul_nonneg (recip_nn _) (recip_nn _))
  · exact Rat.le_refl

theorem kernel_unit (top : Bool) (i j u v : Int) (b : Nat) :
    0 ≤ p.kernel top i j u v b ∧ p.kernel top i j u v b ≤ p.mass i j u v b := by
  have hn := p.mass_nn i j u v b
  have hf : 0 ≤ p.F i j u v b ∧ p.F i j u v b ≤ 1 := factor_unit _ _ _
  cases top with
  | false => exact ⟨hn, Rat.le_refl⟩
  | true =>
    have hh := Rat.mul_le_mul_of_nonneg_left hf.2 hn
    rw [Rat.mul_one] at hh
    exact ⟨Rat.mul_nonneg hn hf.1, hh⟩

theorem mass_dom (i j u v : Int) (b : Nat) :
    p.mass i j u v b ≤ major p.A p.C i j u v b := by
  have hg (a x : Int) : 0 ≤ gauss a x := q_nn _
  have g : 0 ≤ gauss p.A i * (gauss p.C j * (gauss p.A u * gauss p.C v)) :=
    Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (Rat.mul_nonneg (hg _ _) (hg _ _)))
  have hb : 0 ≤ square b := q_nn _
  have hk : q (p.h j v b * p.k j v b) ≤ square b :=
    q_mono (Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hr (m n : Nat) : recip m * recip n ≤ 16 := by
    have hh := prod_le (recip_nn _) (recip_nn _) (recip_bound m) (recip_bound n)
    exact Rat.le_trans hh (by decide +kernel)
  have hm := Rat.mul_le_mul_of_nonneg_left hk g
  unfold mass
  split
  · have h1 := Rat.mul_le_mul_of_nonneg_left (hr (p.gap i j) (p.gap u v)) (p.bare_nn i j u v b)
    have h2 := Rat.mul_le_mul_of_nonneg_left (hr (p.h j v b) (p.k j v b))
      (Rat.mul_nonneg g (q_nn (p.h j v b * p.k j v b)))
    unfold bare at h1 ⊢
    unfold major
    grind
  · unfold major
    have := Rat.mul_nonneg g hb
    grind

theorem partial_mono {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top L ≤ p.partialSum top n :=
  box_mono h fun i j u v b => (p.kernel_unit top i j u v b).1

theorem partial_tail {L n : Nat} (h : L ≤ n) (top : Bool) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  have hs := p.hs
  have he := p.he
  apply dominated_tail (a := p.A) (c := p.C) (by unfold A; omega) (by unfold A; omega)
    (by unfold C; omega) (by unfold C; omega) h
  exact fun i j u v b => Rat.le_trans (p.kernel_unit top i j u v b).2 (p.mass_dom i j u v b)

end Params


theorem tail_pos (L : Nat) : 0 < tail L := by
  have h := q_pos (L*(L+1))
  have k := q_pos ((L+1)*(L+1))
  unfold tail
  grind

theorem tail_decay (n : Nat) : tail n * ((n : Rat)+1) ≤ 262656 := by
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have h2 : n ≤ n*(n+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have h3 : n ≤ (n+1)*(n+1) := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hd : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  have hl := Rat.mul_le_mul_of_nonneg_right (q_mono h2) hd
  have hr := Rat.mul_le_mul_of_nonneg_right (q_mono h3) hd
  unfold tail
  grind

theorem tail_small (x : Rat) (hx : 0 < x) :
    ∃ L : Nat, ∀ n, L ≤ n → tail n < x := by
  let L := (262656 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((262656 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (262656 / x)
  have h : 262656 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have hd := tail_decay n
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

namespace Params

variable (p : Params)

theorem denom_pos (n : Nat) : 0 < p.partialSum false n := by
  have h : 0 < p.partialSum false 0 := by
    have h0 : p.ok 0 0 := by unfold ok; omega
    simp only [partialSum, box, signed, unsigned, sum, kernel, Bool.false_eq_true,
      ↓reduceIte, mass, h0, and_self, Rat.add_zero]
    unfold bare gauss
    repeat' first | apply Rat.mul_pos | apply q_pos | apply recip_pos
  have := p.partial_mono (Nat.zero_le n) false
  grind

theorem unit (n : Nat) : 0 ≤ p.partialSum true n ∧ p.partialSum true n ≤ p.partialSum false n := by
  constructor
  · unfold partialSum box
    exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun b _ => (p.kernel_unit true i j u v b).1
  · exact box_cmp n fun i _ j _ u _ v _ b _ => (p.kernel_unit true i j u v b).2

theorem all_boxes (top : Bool) (L n : Nat) :
    p.partialSum top n ≤ p.partialSum top L + tail L := by
  cases Nat.le_total L n with
  | inl h => exact p.partial_tail h top
  | inr h =>
    have := p.partial_mono h top
    have := tail_pos L
    grind

/-- Lower Dedekind cut of the ratio of the two suprema: the numerator
has a partial sum above x times a positive upper bound for the denominator.
This definition does not refer to the truncation error estimate. -/
def meanCut (x : Rat) : Prop :=
  ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧
    x * b < p.partialSum true n

def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L

theorem lower_mem {x : Rat} {L : Nat} (hx : x < p.lower L) : p.meanCut x := by
  have hd := p.denom_pos L
  have ht := tail_pos L
  have hb : 0 < p.partialSum false L + tail L := by grind
  exact ⟨L, _, hb, p.all_boxes false L, (Rat.lt_div_iff hb).mp hx⟩

theorem upper_bound {x : Rat} (hx : p.meanCut x) (L : Nat) : x < p.upper L := by
  obtain ⟨n,b,hb,hu,hx⟩ := hx
  have hd := p.denom_pos L
  have ha := p.all_boxes true L n
  have ht := tail_pos L
  apply (Rat.lt_div_iff hd).mpr
  cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
  | inl h =>
    have := Rat.mul_le_mul_of_nonneg_left (hu L) h
    grind
  | inr h =>
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hd)
    have := (p.unit L).1
    grind

/-- Exhaustion by finite enclosures is exact as a statement about cuts. -/
theorem mean_iff (x : Rat) :
    p.meanCut x ↔ ∃ L, x < p.lower L := by
  refine ⟨?_, fun ⟨_,hx⟩ => p.lower_mem hx⟩
  rintro ⟨n,b,hb,hu,hx⟩
  have ht : 0 < p.partialSum true n - x*b := by grind
  cases (Rat.le_total : x ≤ 0 ∨ 0 ≤ x) with
  | inl h =>
    refine ⟨n, (Rat.lt_div_iff (by have := p.denom_pos n; have := tail_pos n; grind)).mpr ?_⟩
    have h0 := (p.unit n).1
    have hd := p.denom_pos n
    have ht := tail_pos n
    by_cases hz : x = 0
    · subst x; grind
    · have hz' : x < 0 := Rat.lt_of_le_of_ne h hz
      have := Rat.mul_lt_mul_of_pos_right hz'
        (show 0 < p.partialSum false n + tail n by grind)
      grind
  | inr h =>
    have hpos : 0 < x+1 := by grind
    have he : 0 < (p.partialSum true n - x*b) / (x+1) :=
      (Rat.lt_div_iff hpos).mpr (by grind)
    obtain ⟨m, hm⟩ := tail_small _ he
    let L := n+m
    have ht' := (Rat.lt_div_iff hpos).mp (hm L (by unfold L; omega))
    have hg := p.partial_mono (show n ≤ L by unfold L; omega) true
    have h1 := Rat.mul_le_mul_of_nonneg_left (hu L) h
    have h2 := tail_pos L
    have h3 := p.denom_pos L
    refine ⟨L, (Rat.lt_div_iff (by grind)).mpr ?_⟩
    grind

end Params


def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps

theorem slack_pos : 0 < slack := by decide +kernel
theorem rho_ge : 1 ≤ rho := by decide +kernel
theorem loss_pos : 0 ≤ loss := by decide +kernel
theorem loss_small : 1/100000 + 2*loss < 17/1000000 := by decide +kernel

private theorem two_weights {a b u v : Nat} (ha : 20 ≤ a) (hu : 20 ≤ u)
    (hab : a ≤ b) (huv : u ≤ v) :
    recip a * recip u ≤ recip b * recip v ∧
    recip b * recip v ≤ rho * (recip a * recip u) := by
  have x := slack_pair ha hab
  have y := slack_pair hu huv
  refine ⟨prod_le (recip_nn _) (recip_nn _) x.1 y.1, ?_⟩
  have sp := Rat.le_of_lt slack_pos
  have z := prod_le (Rat.mul_nonneg sp (recip_nn _)) (Rat.mul_nonneg sp (recip_nn _))
    x.2 y.2
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos slack_pos slack_pos)
  rw [← Rat.mul_assoc _ rho, show slack*slack*rho = 1 by decide +kernel, Rat.one_mul]
  grind

structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a

private theorem local_shift {b b' f f' : Rat} (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ f')
    (h : b ≤ b') (hu : b' ≤ rho * b) (ht : f' ≤ f + eps) (hl : f ≤ f' + eps) :
    Shift (b*f) b (b'*f') b' := by
  refine ⟨h,hu,?_,?_⟩
  · have h1 := Rat.mul_le_mul_of_nonneg_left hl hb
    have h2 := Rat.mul_le_mul_of_nonneg_right h hg
    grind
  · have h1 := Rat.mul_le_mul_of_nonneg_left ht (Rat.le_trans hb h)
    have h2 := Rat.mul_le_mul_of_nonneg_right hu hf
    grind

private theorem shift_sum (xs : List α) {a b a' b' : α → Rat}
    (h : ∀ i ∈ xs, Shift (a i) (b i) (a' i) (b' i)) :
    Shift (sum xs a) (sum xs b) (sum xs a') (sum xs b') := by
  constructor
  · exact sum_mono xs fun i hi => (h i hi).bd
  · rw [← sum_left]
    exact sum_mono xs fun i hi => (h i hi).bu
  · rw [← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).ad
  · rw [← sum_left, ← sum_left, ← sum_sub]
    exact sum_mono xs fun i hi => (h i hi).au

private theorem signed6 (i : Int) (hi : i ∈ signed 6) : -6 ≤ i ∧ i ≤ 6 := by
  simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hi
  omega

def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩

private theorem cell_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d)
    (i j u v : Int) (hi : i ∈ signed 6) (hj : j ∈ signed 6)
    (hu : u ∈ signed 6) (hv : v ∈ signed 6) (b : Nat) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.kernel true i j u v b) (p.kernel false i j u v b)
      (r.kernel true i j u v b) (r.kernel false i j u v b) := by
  let p := centered s 32 hs
  let r := centered s d hs
  have i' := signed6 i hi
  have j' := signed6 j hj
  have u' := signed6 u hu
  have v' := signed6 v hv
  have hp : p.ok i j ∧ p.ok u v := by unfold Params.ok p centered; dsimp; omega
  have hr : r.ok i j ∧ r.ok u v := by unfold Params.ok r centered; dsimp; omega
  have hq : 20 ≤ p.gap i j ∧ 20 ≤ p.gap u v ∧ p.gap i j ≤ r.gap i j ∧
      p.gap u v ≤ r.gap u v := by
    unfold Params.gap p r centered
    dsimp
    omega
  have hw := two_weights hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hx := p.bare_nn i j u v b
  have h1 := Rat.mul_le_mul_of_nonneg_left hw.1 hx
  have h2 := Rat.mul_le_mul_of_nonneg_left hw.2 hx
  have hm : p.mass i j u v b ≤ r.mass i j u v b ∧
      r.mass i j u v b ≤ rho * p.mass i j u v b := by
    simp only [Params.mass, ite_eq_left hp, ite_eq_left hr]
    rw [show r.bare i j u v b = p.bare i j u v b from rfl]
    exact ⟨h1, Rat.le_trans h2 (by rw [← Rat.mul_assoc, Rat.mul_comm _ rho, Rat.mul_assoc]; exact Rat.le_refl)⟩
  let t := 2*(d-32)
  have hrr : 52 ≤ p.rows i j u v b ∧ r.rows i j u v b = p.rows i j u v b + t ∧
      r.cols j v b = p.cols j v b + t := by
    unfold Params.rows Params.cols Params.gap Params.k Params.h p r centered t
    dsimp
    omega
  have hF : r.F i j u v b ≤ p.F i j u v b + eps ∧
      p.F i j u v b ≤ r.F i j u v b + eps := by
    unfold Params.F
    rw [hrr.2.1,hrr.2.2]
    exact factor_shift _ _ _ _ hrr.1
  exact local_shift (p.mass_nn i j u v b) (factor_unit _ _ _).1 (factor_unit _ _ _).1
    hm.1 hm.2 hF.1 hF.2

theorem finite_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    Shift (p.partialSum true 6) (p.partialSum false 6)
      (r.partialSum true 6) (r.partialSum false 6) := by
  dsimp only
  unfold Params.partialSum box
  exact shift_sum _ fun i hi => shift_sum _ fun j hj => shift_sum _ fun u hu =>
    shift_sum _ fun v hv => shift_sum _ fun b _ => cell_shift hs hd i j u v hi hj hu hv b


private theorem compare_lower {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    a / (b+t) ≤ a' / (b'+t) + loss := by
  have hb' := h.bd
  have hd : 0 < b+t := by grind
  have hd' : 0 < b'+t := by grind
  have hz : 0 ≤ a / (b+t) := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.zero_mul]
    exact ha
  have hu : a / (b+t) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hd
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hd), Rat.one_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h.bu hz
  have h2 := Rat.mul_le_mul_of_nonneg_left hu
    (Rat.mul_nonneg (show 0 ≤ rho-1 by have := rho_ge; grind) (Rat.le_of_lt hb))
  have h3 := Rat.mul_le_mul_of_nonneg_left (show b ≤ b'+t by grind) loss_pos
  have h4 := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt hd)
  have h5 := h.ad
  apply Rat.le_of_mul_le_mul_right _ hd'
  rw [Rat.add_mul, Rat.div_mul_cancel (Rat.ne_of_gt hd')]
  unfold loss at h3 ⊢
  grind

private theorem compare_upper {a b a' b' t : Rat} (ha : 0 ≤ a) (hb : 0 < b)
    (hle : a ≤ b) (ht : 0 < t) (h : Shift a b a' b') :
    (a'+t) / b' ≤ (a+t) / b + loss := by
  have h0 := h.bd
  have hb' : 0 < b' := by grind
  have hz : 0 ≤ (a+t) / b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    grind
  have h1 := Rat.mul_le_mul_of_nonneg_left h0 hz
  have h2 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hle h0)
    (show 0 ≤ rho-1 by have := rho_ge; grind)
  have h3 := h.au
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)] at h1
  apply Rat.le_of_mul_le_mul_right _ hb'
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb')]
  unfold loss
  grind

theorem enclosure_shift {s : Nat} (hs : s ≤ 1) {d : Nat} (hd : 32 ≤ d) :
    let p := centered s 32 hs
    let r := centered s d hs
    p.lower 6 ≤ r.lower 6 + loss ∧ r.upper 6 ≤ p.upper 6 + loss := by
  have h := finite_shift hs hd
  have hu := (centered s 32 hs).unit 6
  have hp := (centered s 32 hs).denom_pos 6
  exact ⟨compare_lower hu.1 hp hu.2 (tail_pos 6) h, compare_upper hu.1 hp hu.2 (tail_pos 6) h⟩

def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)

/-- Transfer from a comparison in the ungrouped 6-box at min(d,32).
The cut on the odd side has a rational upper endpoint whose translate
by 10^{-5} belongs to the even cut. -/
theorem transfer (d : Nat)
    (finite : (odd (min d 32)).upper 6 + 17/1000000 < (even (min d 32)).lower 6) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) := by
  refine ⟨(odd d).upper 6, fun y hy => (odd d).upper_bound hy 6, (even d).lower_mem (L := 6) ?_⟩
  cases Nat.le_total d 32 with
  | inl h => rw [Nat.min_eq_left h] at finite; grind
  | inr h =>
    rw [Nat.min_eq_right h] at finite
    have he : (even 32).lower 6 ≤ (even d).lower 6 + loss :=
      (enclosure_shift (s := 0) (by decide) h).1
    have ho : (odd d).upper 6 ≤ (odd 32).upper 6 + loss :=
      (enclosure_shift (s := 1) (by decide) h).2
    have := loss_small
    grind


open Dicyclic.Bounds

theorem q_add (a b : Nat) : q (a+b) = q a * q b := by
  induction b with
  | zero => rw [Nat.add_zero, q_zero, Rat.mul_one]
  | succ b ih => rw [← Nat.add_assoc, q_step, ih, q_step b, Rat.mul_assoc]

theorem q_clear (n : Nat) : ((2^n : Nat) : Rat) * q n = 1 := by
  induction n with
  | zero => rw [q_zero]; decide +kernel
  | succ n ih =>
    rw [Nat.pow_succ, Rat.natCast_mul, Rat.natCast_ofNat, q_step]
    grind

theorem cast_minus {n a : Nat} (h : a ≤ n) : ((n-a : Nat) : Rat) = (n : Rat) - a := by
  have hi := congrArg (fun z : Nat => (z : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at hi
  grind

private theorem tri_next (n : Nat) : tri (n+1) = tri n + (n+1) := by
  unfold tri
  rw [show (n+1)*(n+1+1) = n*(n+1)+(n+1)*2 by
    simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]; omega,
    Nat.add_mul_div_right _ _ (by decide)]

theorem P_clear (a : Nat) : (Bounds.odd a : Rat) * q (tri a) = P a := by
  induction a with
  | zero => rw [P]; decide +kernel
  | succ a ih =>
    rw [Bounds.odd, Rat.natCast_mul, cast_minus (show 1 ≤ 2^(a+1) from Nat.two_pow_pos _), Rat.natCast_ofNat,
      tri_next, q_add, P, ← ih]
    have := q_clear (a+1)
    grind

theorem odd_clear (a : Nat) : (Bounds.odd a : Rat) * (q (tri a) * recip a) = 1 := by
  rw [← Rat.mul_assoc, P_clear, recip]
  exact Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))

theorem hit_clear (r c : Nat) :
    (Bounds.hit r c : Rat) * q (r*c) = probability r c := by
  induction c generalizing r with
  | zero => cases r <;> rw [Bounds.hit, probability] <;> simp
  | succ c ih =>
    cases r with
    | zero => rw [Bounds.hit, probability]; simp
    | succ r =>
      have h2 : 2 ≤ 2^(r+1) := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ r+1 by omega)
      rw [Bounds.hit, Rat.natCast_add, Rat.natCast_add, Rat.natCast_mul, Rat.natCast_mul,
        cast_minus h2, Rat.natCast_ofNat, probability, ← ih, ← ih,
        Nat.mul_succ, q_add]
      have h := q_clear ((r+1)*c)
      have h' := q_clear (r+1)
      have hc := q_clear c
      rw [Nat.succ_mul, q_add] at h ⊢
      rw [q_step] at h' ⊢
      grind


open Dicyclic.Bounds Dicyclic.Mixed

theorem clear_factor {a b c : Rat} (he : a * b = c) {x : Rat} (hx : b * x = 1) :
    a = c * x := by rw [← he, Rat.mul_assoc, hx, Rat.mul_one]

private theorem flag_scale {a g t e : Nat}
    (h : a * 2^e * Bounds.odd g = t * 2^(tri g)) :
    (a : Rat) = (t : Rat) * (q e * recip g) := by
  have hh := congrArg (fun n : Nat => (n : Rat)) h
  simp only [Rat.natCast_mul] at hh
  rw [Rat.mul_assoc] at hh
  have hf : ((2^e : Nat) : Rat) * (Bounds.odd g : Rat) *
      (q e * (q (tri g) * recip g)) = 1 := by
    have := odd_clear g
    have := q_clear e
    grind
  have he := clear_factor hh hf
  have hq := q_clear (tri g)
  grind

private theorem term_scale {a h k t u e : Nat}
    (hh : a * 2^e * Bounds.odd h * Bounds.odd k = t * u * 2^(tri h) * 2^(tri k)) :
    (a : Rat) = (t : Rat) * ((u : Rat) * q e * (recip h * recip k)) := by
  have he := congrArg (fun n : Nat => (n : Rat)) hh
  simp only [Rat.natCast_mul] at he
  rw [Rat.mul_assoc, Rat.mul_assoc] at he
  have hf : ((2^e : Nat) : Rat) * ((Bounds.odd h : Rat) * (Bounds.odd k : Rat)) *
      (q e * ((q (tri h) * recip h) * (q (tri k) * recip k))) = 1 := by
    have := odd_clear h
    have := odd_clear k
    have := q_clear e
    grind
  have hv := clear_factor he hf
  have := q_clear (tri h)
  have := q_clear (tri k)
  grind

private theorem mean_clear (k r c : Nat) :
    ((2^(r*c)+(2^k-1)*Bounds.hit r c : Nat) : Rat) * q (k+r*c) = factor k r c := by
  rw [Rat.natCast_add, Rat.natCast_mul, cast_minus (show 1 ≤ 2^k from Nat.two_pow_pos _),
    Rat.natCast_ofNat, q_add, factor, ← hit_clear]
  have := q_clear k
  have := q_clear (r*c)
  grind

def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)

theorem cell_clear {s p v t : Nat} (d : Nat) (hs : s ≤ 1) (hv : v ≤ 24)
    (ht : t ≤ 6) (top : Bool) :
    (Mixed.term s d p v t top : Rat) = (Mixed.common d : Rat) * cell s d p v t top := by
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  have hx := Mixed.evaluated (p := p) d hs hv ht
  cases top with
  | false =>
    have hh : Mixed.term s d p v t false * 2^(h*k) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * 1 * 2^(tri h) * 2^(tri k) := by rw [Nat.mul_one]; exact hx.2
    rw [term_scale hh, Rat.natCast_ofNat, Rat.one_mul]
    simp only [cell, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
    rfl
  | true =>
    have hh : Mixed.term s d p v t true * 2^(h*k+k+r*c) * Bounds.odd h * Bounds.odd k =
        Mixed.common d * (2^(r*c)+(2^k-1)*Bounds.hit r c) * 2^(tri h) * 2^(tri k) := hx.1
    rw [term_scale hh, Nat.add_assoc, q_add]
    change _ = (Mixed.common d : Rat) * (q (h*k) * (recip h * recip k) * factor k r c)
    rw [← mean_clear]
    grind

def offset (i : Nat) := (i : Int) - 6

def flag (s d i j : Nat) : Rat :=
  gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)

theorem flag_clear {s i j : Nat} (hs : s ≤ 1) (hi : i ≤ 12) (hj : j ≤ 12) (d : Nat) :
    (Mixed.wt s d i j : Rat) = (Mixed.amplitude d : Rat) * flag s d i j := by
  have e (m : Nat) (hm : m ≤ 12) :
      Mixed.energy s m = (offset m * (offset m + (1 - (s : Int)))).toNat := by
    have h := (Mixed.energy_exact hs hm).1
    unfold offset
    rw [← Int.add_sub_assoc, ← h, Int.toNat_natCast]
  rw [flag_scale (Mixed.wt_exact hs hi hj d), q_add, e i hi, e j hj]
  rfl


open Dicyclic.Bounds

def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f

theorem R_zero (f : Nat → Rat) : R 0 f = 0 := rfl

theorem R_step (n : Nat) (f : Nat → Rat) : R (n+1) f = R n f + f n := by
  unfold R
  rw [List.range_succ]
  induction List.range n with
  | nil => simp only [sum, List.nil_append, Rat.zero_add, Rat.add_zero]
  | cons i xs ih => simp only [List.cons_append, sum]; rw [ih, Rat.add_assoc]

theorem R_cast (n : Nat) (f : Nat → Nat) :
    (Bounds.sigma n f : Rat) = R n (fun i => (f i : Rat)) := by
  induction n with
  | zero => rw [R_zero, Bounds.sigma]; decide +kernel
  | succ n ih => rw [R_step, Bounds.sigma, Rat.natCast_add, ih]

theorem R_ext (n : Nat) {f g : Nat → Rat} (h : ∀ i, i < n → f i = g i) : R n f = R n g := by
  apply Rat.le_antisymm
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl
  · exact sum_mono _ fun i hi => by rw [h i (List.mem_range.mp hi)]; exact Rat.le_refl

theorem R_add (n : Nat) (f g : Nat → Rat) :
    R n (fun i => f i + g i) = R n f + R n g := by
  induction n with
  | zero => simp only [R_zero, Rat.add_zero]
  | succ n ih => rw [R_step, R_step, R_step, ih]; grind

theorem R_left (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => a * f i) = a * R n f := sum_left _ _ _

theorem R_right (n : Nat) (a : Rat) (f : Nat → Rat) :
    R n (fun i => f i * a) = R n f * a := sum_right _ _ _

theorem R_nil (n : Nat) : R n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [R_step, ih, Rat.add_zero]

theorem R_swap (n m : Nat) (f : Nat → Nat → Rat) :
    R n (fun i => R m (fun j => f i j)) = R m (fun j => R n (fun i => f i j)) := by
  induction n with
  | zero => simp only [R_zero, R_nil]
  | succ n ih =>
    rw [R_step,ih]
    simp only [R_step (n := n), R_add]

theorem R_pad {n m : Nat} (h : n ≤ m) (f : Nat → Rat) :
    R n f = R m (fun i => if i < n then f i else 0) := by
  induction h with
  | refl => exact R_ext n fun i hi => by simp [hi]
  | @step m h ih => rw [R_step, ite_eq_right (Nat.not_lt_of_ge h), Rat.add_zero]; exact ih

theorem R_delta {n k : Nat} (h : k < n) (f : Nat → Rat) :
    R n (fun j => if j = k then f j else 0) = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [R_step]
    by_cases h0 : n = k
    · subst n
      rw [ite_eq_left rfl]
      have hz : R k (fun j => if j = k then f j else 0) = R k (fun _ => 0) :=
        R_ext k fun j hj => by rw [ite_eq_right (by omega)]
      rw [hz, R_nil, Rat.zero_add]
    · rw [ite_eq_right h0, ih (by omega), Rat.add_zero]

private theorem group_pair (f : Nat → Nat → Rat) (p : Nat) (hp : p < 25) :
    R 13 (fun i => R 13 (fun j => if p = i+j then f i j else 0)) =
      R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0) := by
  rw [R_pad (show 13 ≤ 25 by decide), R_pad (show p+1 ≤ 25 by omega)]
  apply R_ext; intro i hi
  by_cases ha : i ≤ 12 ∧ i ≤ p ∧ p-i ≤ 12
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have hx : R 13 (fun j => if p = i+j then f i j else 0) =
        R 13 (fun j => if j = p-i then f i j else 0) := by
      apply R_ext; intro j _
      split <;> split <;> first | rfl | omega
    rw [hx, R_delta (by omega)]
  · by_cases he : i < 13
    · have hx : R 13 (fun j => if p = i+j then f i j else 0) = R 13 (fun _ => 0) :=
        R_ext 13 fun j hj => by rw [ite_eq_right (by omega)]
      rw [hx, R_nil, ite_eq_left he]
      split <;> first | rfl | split <;> first | rfl | omega
    · rw [ite_eq_right he]
      split <;> first | rfl | split <;> first | rfl | omega

theorem convolution (f : Nat → Nat → Rat) :
    R 13 (fun i => R 13 (fun j => f i j)) =
    R 25 (fun p => R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)) := by
  calc
    _ = R 13 (fun i => R 13 fun j => R 25 fun p => if p = i+j then f i j else 0) := by
      apply R_ext; intro i hi
      apply R_ext; intro j hj
      exact (R_delta (show i+j < 25 by omega) (fun _ => f i j)).symm
    _ = R 13 (fun i => R 25 fun p => R 13 fun j => if p = i+j then f i j else 0) :=
      R_ext _ fun i _ => R_swap _ _ _
    _ = _ := by rw [R_swap]; exact R_ext _ (group_pair f)

theorem signed_align (f : Int → Rat) :
    sum (signed 6) f = R 13 (fun i => f (offset i)) := by
  rw [show signed 6 = [6,-6,5,-5,4,-4,3,-3,2,-2,1,-1,0] by decide +kernel]
  unfold R
  rw [show List.range 13 = [0,1,2,3,4,5,6,7,8,9,10,11,12] by decide +kernel]
  simp only [sum, offset]
  grind

theorem unsigned_align (f : Nat → Rat) : sum (unsigned 6) f = R 7 f := by
  rw [show unsigned 6 = [6,5,4,3,2,1,0] by decide +kernel]
  unfold R
  rw [show List.range 7 = [0,1,2,3,4,5,6] by decide +kernel]
  simp only [sum]
  grind


def pair (p : Nat) (f : Nat → Nat → Rat) :=
  R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)

private theorem pair_swap (p m : Nat) (f : Nat → Nat → Nat → Rat) :
    pair p (fun i u => R m (fun j => f i u j)) =
      R m (fun j => pair p fun i u => f i u j) := by
  unfold pair
  rw [R_swap m]
  apply R_ext; intro i _
  by_cases h : i ≤ 12 ∧ p-i ≤ 12
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, R_nil]

theorem box_groups (f : Kernel) :
    box 6 f = R 25 (fun p => R 25 (fun v =>
      pair p (fun i u => pair v (fun j w => R 7 fun b =>
        f (offset i) (offset j) (offset u) (offset w) b)))) := by
  let g := fun i j u w => R 7 fun b => f (offset i) (offset j) (offset u) (offset w) b
  have hx : box 6 f =
      R 13 (fun i => R 13 fun u => R 13 fun j => R 13 fun w => g i j u w) := by
    simp only [box, signed_align, unsigned_align, g]
    apply R_ext; intro i _
    rw [R_swap]
  rw [hx, convolution]
  apply R_ext; intro p _
  rw [← pair_swap]
  unfold pair
  apply R_ext; intro i _
  split
  · exact convolution _
  · rfl

open Dicyclic.Mixed

def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance

def unitCell (s d p v i j u w : Nat) (top : Bool) :=
  if admissible d i j u w then
    flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top)
  else 0

private theorem center_one {s i j u w b d : Nat} (hs : s ≤ 1)
    (ha : admissible d i j u w) (top : Bool) :
    (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b =
      flag s d i j * flag s d u w * cell s d (i+u) (j+w) b top := by
  let p := centered s d hs
  have hi : p.ok (offset i) (offset j) ∧ p.ok (offset u) (offset w) := by
    unfold Params.ok offset p centered
    dsimp
    unfold admissible at ha
    omega
  let h := b + (j+w-(12+s))
  let k := b + (12+s-(j+w))
  have hh : p.h (offset j) (offset w) b = h := by
    unfold Params.h offset p h centered; dsimp; omega
  have hk : p.k (offset j) (offset w) b = k := by
    unfold Params.k offset p k centered; dsimp; omega
  have hg (a z : Nat) : p.gap (offset a) (offset z) = d+z-a := by
    unfold Params.gap offset p centered; dsimp; omega
  have hr : p.rows (offset i) (offset j) (offset u) (offset w) b =
      h+2*d+12+s-(i+u) := by
    unfold Params.rows
    rw [hg,hg,hk]
    unfold h k
    unfold admissible at ha
    omega
  have hc : p.cols (offset j) (offset w) b = h+2*d := by
    unfold Params.cols
    rw [hh]
    rfl
  have hf : p.F (offset i) (offset j) (offset u) (offset w) b =
      factor k (h+2*d+12+s-(i+u)) (h+2*d) := by
    unfold Params.F
    rw [hr,hc,hk]
  change p.kernel _ _ _ _ _ _ = _
  have hA : p.A = 1-(s:Int) := rfl
  have hC : p.C = 1-(s:Int) := by simp only [Params.C, p, centered, Int.natCast_zero, Int.sub_zero]
  unfold Params.kernel Params.mass Params.bare flag cell
  rw [ite_eq_left hi, hh,hk,hg,hg,hf,hA,hC]
  dsimp only [h,k]
  cases top <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

theorem center_group {s p v i j u w d : Nat} (hs : s ≤ 1)
    (hp : i+u = p) (hv : j+w = v) (top : Bool) :
    (R 7 fun b => (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b) =
      unitCell s d p v i j u w top := by
  subst p v
  unfold unitCell
  split
  next h =>
    rw [← R_left]
    exact R_ext _ fun b _ => center_one hs h top
  next h =>
    have hx : ¬ ((centered s d hs).ok (offset i) (offset j) ∧
        (centered s d hs).ok (offset u) (offset w)) := by
      unfold Params.ok offset centered
      dsimp
      unfold admissible at h; omega
    cases top <;> simp only [Params.kernel, Params.mass, ite_eq_right hx, Rat.zero_mul,
      Bool.false_eq_true, ↓reduceIte, R_nil]


open Dicyclic.Mixed Dicyclic.Bounds

theorem cast_cell_sum {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    (Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Rat) =
      (Mixed.common d : Rat) * R 7 (fun b => cell s d p v b top) := by
  rw [R_cast, ← R_left]
  exact R_ext _ fun b hb => cell_clear d hs hv (by omega) top

private theorem scaled_block {s v : Nat} (hs : s ≤ 1) (hv : v ≤ 24) (d p : Nat) (top : Bool) :
    ((Mixed.block s d p v * Bounds.sigma 7 (fun b => Mixed.term s d p v b top) : Nat) : Rat) =
    (scaleD d : Rat) * pair p (fun i u =>
      pair v (fun j w => R 7 fun b =>
        (centered s d hs).kernel top (offset i) (offset j) (offset u) (offset w) b)) := by
  rw [Rat.natCast_mul, cast_cell_sum hs hv, Mixed.block, R_cast]
  unfold pair
  rw [← R_right, ← R_left (p+1)]
  apply R_ext; intro i hip
  split
  next hi =>
    rw [R_cast, ← R_right, ← R_left (v+1)]
    apply R_ext; intro j hjv
    have hx := center_group (d := d) hs (show i+(p-i) = p by omega) (show j+(v-j) = v by omega) top
    by_cases hj : j ≤ 12 ∧ v-j ≤ 12
    · simp only [ite_eq_left hj, hx]
      unfold unitCell
      by_cases ha : admissible d i j (p-i) (v-j)
      · have hall : j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) :=
          ⟨hj.1,hj.2,ha⟩
        rw [ite_eq_left hall, ite_eq_left ha, Rat.natCast_mul, flag_clear hs hi.1 hj.1,
          flag_clear hs hi.2 hj.2, scaleD, Rat.natCast_mul, Rat.natCast_mul]
        grind
      · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
          fun h => ha h.2.2
        rw [ite_eq_right hall, ite_eq_right ha, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
    · have hall : ¬(j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j)) :=
        fun h => hj ⟨h.1,h.2.1⟩
      rw [ite_eq_right hall, ite_eq_right hj, Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]
  next => rw [Rat.natCast_ofNat, Rat.zero_mul, Rat.mul_zero]

/-- The checked integer sums use grouped coordinates. This identity
regroups the actual five-dimensional rational box for either numerator
or denominator, without any bound on d. -/
theorem series_clear {s : Nat} (hs : s ≤ 1) (d : Nat) (top : Bool) :
    (Mixed.series s d top : Rat) =
      (scaleD d : Rat) * (centered s d hs).partialSum top 6 := by
  rw [Mixed.series, R_cast, Params.partialSum, box_groups, ← R_left]
  apply R_ext; intro p _
  rw [R_cast, ← R_left]
  exact R_ext _ fun v hv => scaled_block hs (by omega) d p top

theorem error_clear (d : Nat) :
    (Mixed.errorD d : Rat) = (scaleD d : Rat) * Tails.tail 6 := by
  have hh := congrArg (fun z : Nat => (z : Rat)) (Mixed.tail_scaled d)
  simp only [Rat.natCast_mul] at hh
  have he := clear_factor hh (q_clear 49)
  rw [he]
  have h : ((512 : Nat) : Rat) * ((432*2^7+81 : Nat) : Rat) * q 49 = Tails.tail 6 :=
    by decide +kernel
  rw [← h]
  grind


open Dicyclic.Mixed

private theorem clear_gap {a b c d x : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : 1000000 * ((x*c) * (x*b)) + 17 * ((x*b) * (x*d)) < 1000000 * ((x*a) * (x*d))) :
    c/d + 17/1000000 < a/b := by
  have xx : 0 ≤ x*x := by
    cases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with
    | inl hp => exact Rat.mul_nonneg hp hp
    | inr hp =>
      have hn : 0 ≤ -x := by grind
      have := Rat.mul_nonneg hn hn
      grind
  have ht : c*b + (17/1000000)*(b*d) < a*d := by
    apply Rat.lt_of_mul_lt_mul_right _ xx
    grind
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hd)
  have := Rat.div_mul_cancel (a := c) (Rat.ne_of_gt hd)
  grind

theorem finite_gap {d : Nat} (h : Mixed.gap d) :
    (odd d).upper 6 + 17/1000000 < (even d).lower 6 := by
  unfold Mixed.gap at h
  dsimp only at h
  have hc := Rat.natCast_lt_natCast.mpr h
  simp only [Rat.natCast_add,Rat.natCast_mul,show (10:Nat)^6 = 1000000 by decide,
    Rat.natCast_ofNat,series_clear (s := 0) (by decide),series_clear (s := 1) (by decide),
    error_clear] at hc
  have h0 := (even d).denom_pos 6
  have h1 := (odd d).denom_pos 6
  have ht := tail_pos 6
  have hbb : 0 < (even d).partialSum false 6 + Tails.tail 6 := by grind
  unfold Params.lower Params.upper
  apply clear_gap (x := (Mixed.scaleD d : Rat)) hbb h1
  unfold even odd
  simp only [Rat.mul_add] at hc ⊢
  exact hc

/-- The sole input is exactly the existing kernel certificate
`Dicyclic.Mixed.verified`. The conclusion concerns the infinite positive
series for every even multiplicity, including d > 32. -/
theorem all_even (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (d : Nat) :
    ∃ x : Rat, (∀ y, (odd d).meanCut y → y < x) ∧ (even d).meanCut (x + 1/100000) :=
  transfer d (finite_gap (verified (min d 32) (Nat.min_le_right _ _)))

end Dicyclic.Tails

end
section -- Variation

/-!
Uniform variation estimate for the positive series (§4). Integer offsets
follow Tails.Params. Common factors independent of all offsets cancel
from the normalized finite and limiting laws. The conditional event test
can be chosen separately for each subset of outcomes.
-/

namespace Dicyclic.Variation

set_option maxHeartbeats 600000
open Dicyclic.Tails

/-- Symmetric absolute error on rational quantities. -/
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e

theorem Close.symm {a b e : Rat} (h : Close a b e) : Close b a e := ⟨h.2,h.1⟩

theorem Close.enlarge {a b e t : Rat} (h : Close a b e) (ht : e ≤ t) :
    Close a b t := by unfold Close at *; grind

theorem Close.scale {a b e t : Rat} (h : Close a b e) (ht : 0 ≤ t) :
    Close (t*a) (t*b) (t*e) := by
  have h1 := Rat.mul_le_mul_of_nonneg_left h.1 ht
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 ht
  unfold Close; grind

theorem Close.trans {a b c e f : Rat} (h : Close a b e) (g : Close b c f) :
    Close a c (e+f) := by unfold Close at *; grind

theorem Close.product {a b c d e f u v : Rat}
    (h : Close a b e) (g : Close c d f)
    (hc : 0 ≤ c) (hb : 0 ≤ b) (hu : c ≤ u) (hv : b ≤ v) (he : 0 ≤ e) (hf : 0 ≤ f) :
    Close (a*c) (b*d) (u*e + v*f) := by
  have h1 := (h.scale hc).enlarge (Rat.mul_le_mul_of_nonneg_right hu he)
  have h2 := (g.scale hb).enlarge (Rat.mul_le_mul_of_nonneg_right hv hf)
  rw [Rat.mul_comm c a, Rat.mul_comm c b] at h1
  exact h1.trans h2

theorem P_down {i j : Nat} (h : i ≤ j) : P i ≤ P j + q i := by
  have h1 := (P_relative h).1
  have h2 := Rat.mul_le_mul_of_nonneg_right (P_unit i).2 (q_nn i)
  have h3 := Rat.mul_nonneg (P_unit i).1 (q_nn j)
  grind

theorem P_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (P i) (P j) z := by
  unfold Close
  cases Nat.le_total i j with
  | inl h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn i
    grind
  | inr h =>
    have h1 := P_down h
    have h2 := (P_relative h).2
    have h3 := q_nn j
    grind

theorem recip_ge (a : Nat) : 1 ≤ recip a := by
  apply Rat.le_of_mul_le_mul_left _ (P_pos a)
  rw [Rat.mul_one, recip, Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos a))]
  exact (P_unit a).2

def ratio (i j : Nat) := P i * recip j
theorem ratio_nn (i j : Nat) : 0 ≤ ratio i j := Rat.mul_nonneg (P_unit i).1 (recip_nn j)
theorem ratio_le (i j : Nat) : ratio i j ≤ 4 := by
  have := prod_le (P_unit i).1 (recip_nn j) (P_unit i).2 (recip_bound j)
  rw [Rat.one_mul] at this
  exact this

theorem ratio_close {i j : Nat} {z : Rat} (hi : q i ≤ z) (hj : q j ≤ z) :
    Close (ratio i j) 1 (4*z) := by
  have hz := Rat.le_trans (q_nn i) hi
  have h := ((P_close hi hj).scale (recip_nn j)).enlarge
    (Rat.mul_le_mul_of_nonneg_right (recip_bound j) hz)
  rw [Rat.mul_comm _ (P i), recip, Rat.inv_mul_cancel _ (Rat.ne_of_gt (P_pos j))] at h
  exact h

/-- Exact cost of the four ratios after cancelling common products. -/
theorem joint_close {z : Rat} {a b c d e f g h : Nat}
    (ha : q a ≤ z) (hb : q b ≤ z) (hc : q c ≤ z) (hd : q d ≤ z)
    (he : q e ≤ z) (hf : q f ≤ z) (hg : q g ≤ z) (hh : q h ≤ z) :
    Close (ratio a b * (ratio c d * (ratio e f * ratio g h))) 1 (340*z) := by
  have hz := Rat.le_trans (q_nn a) ha
  have step {x y u v : Rat} (hx : Close x 1 u) (hy : Close y 1 v)
      (hn : 0 ≤ x) (hu : x ≤ 4) (he : 0 ≤ u) (hf : 0 ≤ v) :
      Close (x*y) 1 (u+4*v) := by
    have k := hy.product hx hn (by decide +kernel) hu (by decide +kernel : (1:Rat) ≤ 1) hf he
    rw [Rat.mul_comm y x, Rat.one_mul, Rat.one_mul, Rat.add_comm] at k
    exact k
  have h1 := step (ratio_close he hf) (ratio_close hg hh) (ratio_nn _ _) (ratio_le _ _)
    (by grind) (by grind)
  have h2 := step (ratio_close hc hd) h1 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  have h3 := step (ratio_close ha hb) h2 (ratio_nn _ _) (ratio_le _ _) (by grind) (by grind)
  exact h3.enlarge (by grind)


/-- D controls all distances of large indices from n/2. -/
def D (i j u v : Int) (t : Nat) :=
  2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t

def z (n d : Nat) := q (n/2) / q d

theorem z_pos (n d : Nat) : 0 < z n d :=
  (Rat.lt_div_iff (q_pos d)).mpr (by rw [Rat.zero_mul]; exact q_pos _)

theorem z_bound {i d n : Nat} (h : n/2 ≤ i+d) : q i ≤ z n d := by
  apply Rat.le_of_mul_le_mul_right _ (q_pos d)
  rw [z, Rat.div_mul_cancel (Rat.ne_of_gt (q_pos d)), ← q_add]
  exact q_mono h

def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j

/-- Admissibility i ≤ d+j and u ≤ d+v is included in p.mass. -/
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  0 ≤ B p n i ∧ 0 ≤ B p n u ∧
  (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧
  C p n j ≤ r p n ∧ C p n v ≤ r p n

instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance

def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) :=
  (C p n j - m p - p.h j v t).toNat

def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :=
  ratio n (B p n i).toNat *
    (ratio n (B p n u).toNat *
      (ratio (C p n j).toNat (residual p n j v t) *
        ratio (C p n v).toNat (residual p n v j t)))

theorem corr_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ correction p n i j u v t := by
  unfold correction
  repeat' first | apply ratio_nn | apply Rat.mul_nonneg

theorem corr_pos (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 < correction p n i j u v t := by
  unfold correction ratio
  repeat' first | apply Rat.mul_pos | apply P_pos | apply recip_pos

theorem nearby (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let err := z n (D i j u v t)
    q (B p n i).toNat ≤ err ∧ q (B p n u).toNat ≤ err ∧
    Close (correction p n i j u v t) 1 (340*err) := by
  have he := p.he
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · apply z_bound; unfold B r m D; omega -splitNatAbs
  · unfold correction
    apply joint_close
    all_goals apply z_bound
    all_goals simp only [residual, B, C, r, m, D, Params.h]
    all_goals omega -splitNatAbs

theorem outside {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : ¬valid p n i j u v t) : 1 ≤ z n (D i j u v t) := by
  rw [← q_zero]
  apply z_bound
  have he := p.he
  unfold valid B C r m Params.h at h
  unfold D
  omega -splitNatAbs

/-- All potentially nonzero tuples fit in the radius-r box. -/
theorem in_box {p : Params} {n : Nat} {i j u v : Int} {t : Nat}
    (h : valid p n i j u v t) (h1 : p.ok i j) (h2 : p.ok u v) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold valid B C r m Params.h at h
  unfold Params.ok at h1 h2
  unfold r m
  omega


def G (i : Int) := q i.natAbs

theorem Gs (n : Nat) : sum (signed n) G + 2*q n = 3 := by
  induction n with
  | zero => rw [signed, sum, sum]; decide +kernel
  | succ n ih =>
    rw [signed, sum, sum]
    have h1 : G (n+1) = q (n+1) := by unfold G; congr
    have h2 : G (-(n+1)) = q (n+1) := by unfold G; congr
    rw [h1,h2,q_step]
    grind

theorem Gu (n : Nat) : sum (unsigned n) q + q n = 2 := by
  induction n with
  | zero => rw [unsigned, sum, sum]; decide +kernel
  | succ n ih => rw [unsigned, sum, q_step]; grind

def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))

theorem geom_nn (i j u v : Int) (t : Nat) : 0 ≤ geometric i j u v t := by
  unfold geometric G
  repeat' first | apply q_nn | apply Rat.mul_nonneg

theorem geom_sum (n : Nat) : box n geometric ≤ 162 := by
  have h := Gs n
  have h' := Gu n
  have hn := q_nn n
  have hp : sum (signed n) G ≤ 3 := by grind
  have hu : sum (unsigned n) q ≤ 2 := by grind
  have h1 : 0 ≤ sum (signed n) G := sum_nonneg _ fun _ _ => q_nn _
  have h2 : 0 ≤ sum (unsigned n) q := sum_nonneg _ fun _ _ => q_nn _
  simp only [box, geometric, sum_left, sum_right]
  have f {x y : Rat} (hx : 0 ≤ x) (he : x ≤ y) :
      0 ≤ sum (signed n) G * x ∧ sum (signed n) G * x ≤ 3*y :=
    ⟨Rat.mul_nonneg h1 hx, prod_le h1 hx hp he⟩
  have z1 := f h2 hu
  have z2 := f z1.1 z1.2
  have z3 := f z2.1 z2.2
  exact Rat.le_trans (f z3.1 z3.2).2 (by decide +kernel)

private theorem sq (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem gaussian_geom {a : Int} (ha : -1 ≤ a) (hb : a ≤ 1) (i : Int) :
    gauss a i ≤ 16 * (q (2*i.natAbs) * G i) := by
  have he : 2*i.natAbs + i.natAbs ≤ (i*(i+a)).toNat + 4 := by
    have h : 3*(i.natAbs : Int) ≤ i*(i+a)+4 := by
      by_cases h : 0 ≤ i
      · have := Int.mul_le_mul_of_nonneg_left ha h
        have := sq (i-2)
        rw [Int.natAbs_of_nonneg h]
        grind
      · have := Int.mul_le_mul_of_nonneg_left hb (show 0 ≤ -i by omega)
        have := sq (i+2)
        rw [← Int.natAbs_neg i, Int.natAbs_of_nonneg (by omega)]
        grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 4 = 1/16 by decide +kernel] at h
  unfold gauss G
  grind

theorem square_geom (t : Nat) : square t ≤ 2*(q t * q t) := by
  have he : t+t ≤ t*t+1 := by
    have := sq (t-1)
    have h : (t:Int)+t ≤ t*t+1 := by grind
    omega
  have h := q_mono he
  rw [q_add, q_add, show q 1 = 1/2 by decide +kernel] at h
  unfold square
  grind


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem tilted (p : Params) (i j u v : Int) (t : Nat) :
    p.mass i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (p.mass_dom i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind

def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t =>
  if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0

/-- Conditional expectations or indicator probabilities at each coordinate. -/
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1

def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop :=
  ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v →
    Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)

def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t

def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162

theorem point_nn (n : Nat) : 0 ≤ pointBound n :=
  Rat.mul_nonneg (by decide +kernel) (q_nn _)

private theorem kernel_estimate {e c f g : Rat} (he : 0 ≤ e)
    (hc : Close c 1 (340*e)) (hg : 0 ≤ g ∧ g ≤ 1) (hgf : Close g f (2*e)) :
    Close (c*g) f (342*e) := by
  have h1 := hc.product hgf hg.1 (by decide +kernel) hg.2
    (by decide +kernel : (1:Rat) ≤ 1) (by grind) (by grind)
  rw [Rat.one_mul] at h1
  exact h1.enlarge (by grind)

theorem point_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (i j u v : Int) (t : Nat) :
    Close (weightTest (finiteWeight p n) g i j u v t)
      (weightTest p.mass f i j u v t) (pointBound n * geometric i j u v t) := by
  let e := z n (D i j u v t)
  have he := Rat.le_of_lt (z_pos n (D i j u v t))
  have hc : p.mass i j u v t * (342 * e) ≤ pointBound n * geometric i j u v t := by
    have hm := Rat.mul_le_mul_of_nonneg_right (tilted p i j u v t)
      (show 0 ≤ 342 * e from Rat.mul_nonneg (by decide +kernel) he)
    apply Rat.le_trans hm
    have hq : e * q (D i j u v t) = q (n/2) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _))
    unfold pointBound
    rw [← hq]
    grind
  apply Close.enlarge _ hc
  have hm := p.mass_nn i j u v t
  unfold weightTest finiteWeight
  split
  next hv =>
    by_cases hok : p.ok i j ∧ p.ok u v
    · have hh := nearby p n i j u v t
      have hq : q (B p n i).toNat + q (B p n u).toNat ≤ 2*e := by
        have h1 := hh.1
        have h2 := hh.2.1
        unfold e; grind
      have hu := (hgf i j u v t hv hok.1 hok.2).enlarge hq
      rw [Rat.mul_assoc]
      exact (kernel_estimate he hh.2.2 (hg i j u v t) hu).scale hm
    · simp only [Params.mass, ite_eq_right hok, Rat.zero_mul, Rat.add_zero, Close]
      exact ⟨Rat.le_refl,Rat.le_refl⟩
  next hv =>
    have ho : 1 ≤ e := outside hv
    have ht := hf i j u v t
    have hx : Close 0 (f i j u v t) (342 * e) := by unfold Close; grind
    have h := hx.scale hm
    rw [Rat.mul_zero] at h
    rw [Rat.zero_mul]
    exact h


theorem sum_add (xs : List α) (f g : α → Rat) :
    sum xs (fun i => f i + g i) = sum xs f + sum xs g := by
  induction xs with
  | nil => rw [sum, sum, sum, Rat.add_zero]
  | cons i xs ih => rw [sum,sum,sum,ih]; grind

theorem box_add (n : Nat) (f g : Kernel) :
    box n (fun i j u v t => f i j u v t + g i j u v t) = box n f + box n g := by
  simp only [box, sum_add]

theorem sum_close (L : Nat) {g f e : Kernel}
    (h : ∀ i j u v t, Close (g i j u v t) (f i j u v t) (e i j u v t)) :
    Close (box L g) (box L f) (box L e) := by
  constructor
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).1
  · rw [← box_add]
    exact box_cmp _ fun i _ j _ u _ v _ t _ => (h i j u v t).2

theorem event_estimate {p : Params} {n : Nat} {g f : Kernel}
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (L : Nat) :
    Close (box L (weightTest (finiteWeight p n) g)) (box L (weightTest p.mass f)) (summed n) := by
  have h := sum_close L (e := fun i j u v t => pointBound n * geometric i j u v t)
    (point_estimate hg hf hgf)
  rw [box_left] at h
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) (point_nn n))

def one : Kernel := fun _ _ _ _ _ => 1

theorem one_test : Test one := fun _ _ _ _ _ => by unfold one; decide +kernel

theorem mass_estimate (p : Params) (n L : Nat) :
    Close (box L (finiteWeight p n)) (box L p.mass) (summed n) := by
  have hh : Coupled p n one one := by
    intro i j u v t _ _ _
    have h := q_nn (B p n i).toNat
    have h' := q_nn (B p n u).toNat
    unfold Close one
    grind
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest, one, Rat.mul_one]
  simpa only [eq] using event_estimate one_test one_test hh L

private theorem signed_mem (n : Nat) {i : Int} (hi : i ∈ signed n) :
    i.natAbs ≤ n := by
  induction n with
  | zero => simp only [signed,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [signed, List.mem_cons] at hi
    rcases hi with rfl | rfl | h
    · omega
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem unsigned_mem (n : Nat) {i : Nat} (hi : i ∈ unsigned n) :
    i ≤ n := by
  induction n with
  | zero => simp only [unsigned,List.mem_singleton] at hi; omega
  | succ n ih =>
    simp only [unsigned, List.mem_cons] at hi
    rcases hi with rfl | h
    · omega
    · exact Nat.le_succ_of_le (ih h)

private theorem sum_eq (xs : List α) {g f : α → Rat} (h : ∀ i ∈ xs, g i = f i) :
    sum xs g = sum xs f := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [sum,sum,h a (by simp), ih fun i hi => h i (by simp [hi])]

theorem signed_cut {R L : Nat} (h : R ≤ L) (f : Int → Rat) :
    sum (signed L) (fun i => if i.natAbs ≤ R then f i else 0) = sum (signed R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (signed_mem R hi)
  | @step L h ih =>
    have hL : R ≤ L := h
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

theorem unsigned_cut {R L : Nat} (h : R ≤ L) (f : Nat → Rat) :
    sum (unsigned L) (fun i => if i ≤ R then f i else 0) = sum (unsigned R) f := by
  induction h with
  | refl => exact sum_eq _ fun i hi => ite_eq_left (unsigned_mem R hi)
  | @step L h ih =>
    rw [unsigned,sum,ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le h)),ih,Rat.zero_add]

def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t =>
  if i.natAbs ≤ R then
    if j.natAbs ≤ R then
      if u.natAbs ≤ R then
        if v.natAbs ≤ R then
          if t ≤ R then f i j u v t else 0
        else 0
      else 0
    else 0
  else 0

theorem box_mask {R L : Nat} (h : R ≤ L) (f : Kernel) :
    box L (mask R f) = box R f := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    next => rfl
    next =>
      induction xs with
      | nil => rfl
      | cons a xs ih => rw [sum,ih,Rat.add_zero]
  unfold box mask
  simp only [pull, unsigned_cut h, signed_cut h]


theorem support {p : Params} {n : Nat} (i j u v : Int) (t : Nat)
    (h : finiteWeight p n i j u v t ≠ 0) :
    i.natAbs ≤ r p n ∧ j.natAbs ≤ r p n ∧ u.natAbs ≤ r p n ∧ v.natAbs ≤ r p n ∧
      t ≤ r p n := by
  unfold finiteWeight Params.mass at h
  split at h
  next hv =>
    split at h
    next hi => exact in_box hv hi.1 hi.2
    next => rw [Rat.zero_mul] at h; contradiction
  next => contradiction

theorem finite_box {p : Params} {n L : Nat} (h : r p n ≤ L) (f : Kernel) :
    box L (weightTest (finiteWeight p n) f) = box (r p n) (weightTest (finiteWeight p n) f) := by
  rw [← box_mask h]
  apply congrArg (box L)
  funext i j u v t
  by_cases hx : finiteWeight p n i j u v t = 0
  · simp only [mask,weightTest,hx,Rat.zero_mul,ite_self]
  · obtain ⟨h1,h2,h3,h4,h5⟩ := support i j u v t hx
    simp only [mask,ite_eq_left h1,ite_eq_left h2,ite_eq_left h3,ite_eq_left h4,ite_eq_left h5]

theorem finite_box_mass {p : Params} {n L : Nat} (h : r p n ≤ L) :
    box L (finiteWeight p n) = box (r p n) (finiteWeight p n) := by
  have eq (w : Kernel) : weightTest w one = w := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  simpa only [eq] using finite_box h one

theorem weight_nn (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    0 ≤ finiteWeight p n i j u v t := by
  unfold finiteWeight
  split
  · exact Rat.mul_nonneg (p.mass_nn ..) (corr_nn ..)
  · exact Rat.le_refl

theorem zero_mass (p : Params) : 1 ≤ p.mass 0 0 0 0 0 := by
  have yes : p.ok 0 0 := by unfold Params.ok; omega
  have hh : p.h 0 0 0 = 0 := by unfold Params.h; omega
  have hx : p.mass 0 0 0 0 0 =
      (recip 0 * recip (p.k 0 0 0)) * (recip (p.gap 0 0) * recip (p.gap 0 0)) := by
    simp only [Params.mass, ite_eq_left (And.intro yes yes), Params.bare, gauss, hh,
      Int.zero_mul,Int.toNat_zero,Nat.zero_mul,q_zero,Rat.one_mul]
  have g {x y : Rat} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x*y := by
    have h := prod_le (by decide +kernel : (0:Rat) ≤ 1) (by decide +kernel) hx hy
    rw [Rat.one_mul] at h
    exact h
  rw [hx]
  exact g (g (recip_ge _) (recip_ge _)) (g (recip_ge _) (recip_ge _))

theorem mass_lower (p : Params) (L : Nat) : 1 ≤ box L p.mass := by
  have h := box_mono (f := p.mass) (Nat.zero_le L) p.mass_nn
  apply Rat.le_trans _ h
  simp only [box,signed,unsigned,sum,Rat.add_zero]
  exact zero_mass p

theorem finite_pos (p : Params) {n : Nat} (hn : 2 ≤ n) (L : Nat) :
    0 < box L (finiteWeight p n) := by
  have h := box_mono (f := finiteWeight p n) (Nat.zero_le L) (weight_nn p n)
  have hz : 0 < box 0 (finiteWeight p n) := by
    have hv : valid p n 0 0 0 0 0 := by
      have he := p.he
      unfold valid B C Params.h r m
      omega
    simp only [box,signed,unsigned,sum,Rat.add_zero,finiteWeight,ite_eq_left hv]
    exact Rat.mul_pos (by have := zero_mass p; grind) (corr_pos ..)
  grind

theorem test_box {w f : Kernel} (hw : ∀ i j u v t, 0 ≤ w i j u v t) (hf : Test f) (L : Nat) :
    0 ≤ box L (weightTest w f) ∧ box L (weightTest w f) ≤ box L w := by
  constructor
  · exact sum_nonneg _ fun i _ => sum_nonneg _ fun j _ => sum_nonneg _ fun u _ =>
      sum_nonneg _ fun v _ => sum_nonneg _ fun t _ =>
        Rat.mul_nonneg (hw i j u v t) (hf i j u v t).1
  · apply box_cmp
    intro i _ j _ u _ v _ t _
    have h := Rat.mul_le_mul_of_nonneg_left (hf i j u v t).2 (hw i j u v t)
    rw [Rat.mul_one] at h
    exact h


def finiteMean (p : Params) (n : Nat) (g : Kernel) :=
  box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)

/-- Infinite normalized positive series, tested against a conditional event. -/
def limitCut (p : Params) (f : Kernel) (y : Rat) :=
  ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧
    y*b < box L (weightTest p.mass f)

/-- Absolute deviation at most e from x in terms of rational cuts. -/
def Within (cut : Rat → Prop) (x e : Rat) :=
  (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)

theorem full_event (p : Params) (y : Rat) : limitCut p one y ↔ y < 1 := by
  have eq : weightTest p.mass one = p.mass := by
    funext i j u v t; rw [weightTest,one,Rat.mul_one]
  unfold limitCut
  rw [eq]
  constructor
  · rintro ⟨L,b,hb,hu,hy⟩
    have h := hu L
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro hy
    obtain ⟨L,hL⟩ := tail_small (1-y) (by grind)
    have ht := hL L (Nat.le_refl _)
    have hm := mass_lower p L
    have hp := tail_pos L
    refine ⟨L,_,show 0 < box L p.mass + tail L by grind, p.all_boxes false L,?_⟩
    have h1 := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt hy) (Rat.le_of_lt hp)
    have h2 := Rat.mul_le_mul_of_nonneg_right hm (show 0 ≤ 1-y by grind)
    grind

theorem event_mono {p : Params} {f : Kernel} (hf : Test f) {L R : Nat} (h : L ≤ R) :
    box L (weightTest p.mass f) ≤ box R (weightTest p.mass f) :=
  box_mono h fun i j u v t => Rat.mul_nonneg (p.mass_nn ..) (hf i j u v t).1

theorem finite_unit {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) :
    0 ≤ finiteMean p n g ∧ finiteMean p n g ≤ 1 := by
  have hp := finite_pos p hn (r p n)
  have h := test_box (weight_nn p n) hg (r p n)
  unfold finiteMean
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

private theorem normalized {a b c d e : Rat} (hb : 0 < b) (ha : 0 ≤ a ∧ a ≤ b)
    (h : Close a c e) (g : Close b d e) : Close (a/b*d) c (2*e) := by
  have hx : 0 ≤ a/b := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.zero_mul]
    exact ha.1
  have hy : a/b ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ hb
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul]
    exact ha.2
  have he : 0 ≤ e := by unfold Close at h; grind
  have h1 := (g.symm.scale hx).enlarge (Rat.mul_le_mul_of_nonneg_right hy he)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hb), Rat.one_mul] at h1
  exact (h1.trans h).enlarge (by grind)

theorem large_box {p : Params} {n L : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) (hL : r p n ≤ L) :
    Close (finiteMean p n g * box L p.mass) (box L (weightTest p.mass f)) (2*summed n) := by
  have ha := event_estimate hg hf hgf L
  have hb := mass_estimate p n L
  rw [finite_box hL] at ha
  rw [finite_box_mass hL] at hb
  exact normalized (finite_pos p hn _) (test_box (weight_nn p n) hg _) ha hb

/-- Uniform in the number of short factors and in the chosen event.
The conditional discrepancy is the surjectivity-conditioning error.
The constant, while deliberately generous, is entirely explicit. -/
theorem uniform_tv {p : Params} {n : Nat} {g f : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hf : Test f) (hgf : Coupled p n g f) :
    Within (limitCut p f) (finiteMean p n g) (2*summed n) := by
  have hx := finite_unit (p := p) hn hg
  have he : 0 ≤ 2*summed n := Rat.mul_nonneg (by decide +kernel)
    (Rat.mul_nonneg (point_nn n) (by decide +kernel))
  constructor
  · rintro y ⟨j,b,hb,hu,hy⟩
    let L := r p n + j
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).2
    have h2 := event_mono (p := p) hf (show j ≤ L by unfold L; omega)
    have h3 := Rat.mul_le_mul_of_nonneg_left (hu L) hx.1
    have h4 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (mass_lower p L) (hu L)) he
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
    grind
  · intro y hy
    obtain ⟨j,hj⟩ := tail_small (finiteMean p n g - 2*summed n - y) (by grind)
    let L := r p n + j
    have ht := hj L (by unfold L; omega)
    have h1 := (large_box hn hg hf hgf (L := L) (by unfold L; omega)).1
    have h2 := mass_lower p L
    have hp := tail_pos L
    have h3 := Rat.mul_le_mul_of_nonneg_right (show y ≤ 1 by grind) (Rat.le_of_lt hp)
    have h4 := Rat.mul_le_mul_of_nonneg_right h2 (show 0 ≤ finiteMean p n g - y by grind)
    refine ⟨L, _, show 0 < box L p.mass + tail L by grind, p.all_boxes false L, ?_⟩
    grind

theorem geometric_rate (n : Nat) : 2*summed n = 14872398004224 * q (n/2) := by
  unfold summed pointBound; grind

theorem original (p : Params) : limitCut p p.F = p.meanCut := by rfl


/-- Extra finite factors in the two flag weights and intersection
distribution. Here a = c-m and a' = c'-m. -/
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b

def interFactor (n a a' h : Nat) :=
  P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n

theorem P_cancel (i : Nat) : P i * recip i = 1 := Rat.mul_inv_cancel _ (Rat.ne_of_gt (P_pos _))

theorem cancel (n b c a b' c' a' h : Nat) :
    P n * (flagFactor n b c a * flagFactor n b' c' a' * interFactor n a a' h) =
      ratio n b * (ratio n b' * (ratio c (a-h) * ratio c' (a'-h))) := by
  unfold ratio flagFactor interFactor
  have := P_cancel n
  have := P_cancel a
  have := P_cancel a'
  have := P_cancel (n-a)
  have := P_cancel (n-a')
  grind

def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat

theorem finite_formula (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    let f := flagFactor n (B p n i).toNat (C p n j).toNat (a p n j)
    let g := flagFactor n (B p n u).toNat (C p n v).toNat (a p n v)
    let h := interFactor n (a p n j) (a p n v) (p.h j v t)
    finiteWeight p n i j u v t =
      if valid p n i j u v t then p.mass i j u v t * (P n * (f*g*h)) else 0 := by
  dsimp only
  have he : p.h v j t = p.h j v t := by unfold Params.h; omega
  have h1 : residual p n j v t = a p n j - p.h j v t := by unfold residual a; omega
  have h2 : residual p n v j t = a p n v - p.h j v t := by unfold residual a; rw [he]; omega
  unfold finiteWeight correction
  rw [h1,h2,cancel]

theorem offset_id {p : Params} {n : Nat} (hs : r p n % 2 = p.s)
    {i j u v : Int} {t : Nat} (hv : valid p n i j u v t) (hi : p.ok i j) (hu : p.ok u v) :
    let a₁ := a p n j
    let a₂ := a p n v
    a₁ ≤ n ∧ a₂ ≤ n ∧ p.h j v t ≤ a₁ ∧ p.h j v t ≤ a₂ ∧
    p.k j v t + a₁ + a₂ = n + p.h j v t ∧
    (B p n i).toNat + p.gap i j = (C p n j).toNat ∧
    (B p n u).toNat + p.gap u v = (C p n v).toNat := by
  dsimp only
  unfold valid at hv
  unfold Params.ok at hi hu
  simp only [a,B,C,r,m,Params.gap,Params.h,Params.k] at *
  omega

theorem mean_error {p : Params} {n : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) :
    Within p.meanCut (finiteMean p n g) (14872398004224 * q (n/2)) := by
  rw [← geometric_rate]
  exact uniform_tv hn hg (fun _ _ _ _ _ => factor_unit _ _ _) hgf


/-- Unnormalized probability at |h-k|=d and t=min(h,k). -/
def piTerm (d t : Nat) :=
  q (t*(t+d)) * (recip t * recip (t+d))

def piSum (d L : Nat) := sum (unsigned L) (piTerm d)

theorem pi_zero (d : Nat) : piTerm d 0 = recip d := by
  unfold piTerm
  rw [Nat.zero_mul, Nat.zero_add, q_zero, show recip 0 = 1 by decide +kernel,
    Rat.one_mul,Rat.one_mul]

theorem pi_nn (d t : Nat) : 0 ≤ piTerm d t :=
  Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (recip_nn _) (recip_nn _))

theorem pi_le (d t : Nat) : piTerm d t ≤ 16*q (t*(t+d)) := by
  have hu := prod_le (recip_nn _) (recip_nn _) (recip_bound t) (recip_bound (t+d))
  have h := Rat.mul_le_mul_of_nonneg_left hu (q_nn (t*(t+d)))
  unfold piTerm
  grind

theorem inv_step (a : Nat) : recip (a+1) * (1-q (a+1)) = recip a := by
  have h := P_cancel (a+1)
  have := P_cancel a
  rw [P] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (P_pos a) <;> grind

theorem pi_shift (d t : Nat) :
    piTerm (d+1) t = piTerm d t * q t + piTerm d (t+1) * (1-q (t+1)) := by
  have h0 : t*(t+(d+1)) = t*(t+d)+t := by rw [← Nat.add_assoc, Nat.mul_succ]
  have h1 : (t+1)*(t+1+d) = t*(t+(d+1)) + (t+d+1) := by
    rw [Nat.succ_mul, show t+1+d = t+d+1 by omega, Nat.add_assoc]
  unfold piTerm
  rw [h1,h0,show t+1+d = t+d+1 by omega,show t+(d+1) = t+d+1 by omega,
    q_add _ (t+d+1),q_add _ t]
  have h := inv_step t
  have h' := inv_step (t+d)
  grind

theorem pi_step (d L : Nat) :
    piSum (d+1) L = piSum d L + piTerm d (L+1)*(1-q (L+1)) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero]
    rw [pi_shift,q_zero,Rat.mul_one]
  | succ L ih =>
    have h (a : Nat) : piSum a (L+1) = piTerm a (L+1) + piSum a L := by
      unfold piSum; rw [unsigned,sum]
    rw [h,h,ih,pi_shift d (L+1)]
    grind

theorem pi_distance (d L a : Nat) :
    piSum d L ≤ piSum (d+a) L ∧
    piSum (d+a) L ≤ piSum d L + (a:Rat) * (16*q ((L+1)*(L+1))) := by
  induction a with
  | zero => simp only [Nat.add_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.add_zero]; exact ⟨Rat.le_refl,Rat.le_refl⟩
  | succ a ih =>
    have h : (L+1)*(L+1) ≤ (L+1)*(L+1+(d+a)) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    have hu := q_mono h
    have hb := pi_le (d+a) (L+1)
    have hn := pi_nn (d+a) (L+1)
    have h1 := Rat.mul_nonneg hn (q_nn (L+1))
    have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) hn
    rw [← Nat.add_assoc, pi_step, Rat.natCast_add, Rat.natCast_ofNat]
    grind

theorem pi_range (d L : Nat) :
    recip d ≤ piSum d L ∧ piSum d L ≤ recip d + 16 * q d * (1 - q L) := by
  induction L with
  | zero =>
    simp only [piSum,unsigned,sum,Rat.add_zero,pi_zero,q_zero]
    grind
  | succ L ih =>
    have h : d+(L+1) ≤ (L+1)*(L+1+d) := by rw [Nat.succ_mul]; omega
    have hu := q_mono h
    rw [q_add, q_step] at hu
    have hb := pi_le d (L+1)
    have hn := pi_nn d (L+1)
    have hh : piSum d (L+1) = piTerm d (L+1) + piSum d L := by
      unfold piSum; rw [unsigned,sum]
    rw [hh,q_step]
    grind


private theorem q_little (L : Nat) : (L : Rat) * q ((L+1)*(L+1)) ≤ q L := by
  have hp : L ≤ 2^L := by
    induction L with
    | zero => exact Nat.zero_le _
    | succ L ih =>
      have := Nat.two_pow_pos L
      rw [Nat.pow_succ]; omega
  have hs : L+L ≤ (L+1)*(L+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  have hq := q_mono hs
  rw [q_add] at hq
  apply Rat.le_trans (prod_le Rat.natCast_nonneg (q_nn _) (Rat.natCast_le_natCast.mpr hp) hq)
  rw [← Rat.mul_assoc, q_clear, Rat.one_mul]
  exact Rat.le_refl

theorem pi_close (d L : Nat) : Close (piSum d L) (recip L) (32*q L) := by
  have hh := pi_distance d L L
  have h1 := pi_range (d+L) L
  have h2 := recip_pair (show L ≤ d+L by omega)
  have h3 := Rat.mul_le_mul_of_nonneg_left (recip_bound (d+L)) (q_nn L)
  have h4 := q_little L
  have h5 := q_mono (show L ≤ d+L by omega)
  have h6 := Rat.mul_nonneg (q_nn (d+L)) (q_nn L)
  have h7 := q_nn L
  unfold Close
  grind

theorem pi_normalized (d L : Nat) : Close (P L * piSum d L) 1 (32*q L) := by
  have h := (pi_close d L).scale (P_unit L).1
  rw [P_cancel] at h
  have hx := Rat.mul_le_mul_of_nonneg_right (P_unit L).2
    (show 0 ≤ 32*q L by exact Rat.mul_nonneg (by decide +kernel) (q_nn _))
  rw [Rat.one_mul] at hx
  exact h.enlarge hx

theorem q_small (x : Rat) (hx : 0 < x) : ∃ L : Nat, ∀ n, L ≤ n → 32*q n < x := by
  let L := (32 / x).floor.toNat
  refine ⟨L, fun n hn => ?_⟩
  have hn' : ((32 / x).floor : Rat) ≤ n := by
    rw [← Rat.intCast_natCast, Rat.intCast_le_intCast]
    unfold L at hn
    omega
  have hf := Rat.lt_floor_add_one (32 / x)
  have h : 32 / x < (n : Rat) + 1 := by grind
  have hu := (Rat.div_lt_iff hx).mp h
  have h1 : q n * ((n : Rat)+1) ≤ 1 := by
    clear hn hn' h hu
    induction n with
    | zero => rw [q_zero]; decide +kernel
    | succ n ih =>
      have := q_one n
      rw [q_step,Rat.natCast_add,Rat.natCast_ofNat]
      grind
  have hpos : 0 ≤ (n : Rat)+1 := Rat.add_nonneg Rat.natCast_nonneg (by decide +kernel)
  apply Rat.lt_of_mul_lt_mul_right _ hpos
  grind

/-- The positive sum over h-k fixed is exactly 1/P∞, expressed by
equality of the lower cuts of the two increasing partial sequences. -/
theorem pi_mass (d : Nat) (x : Rat) :
    (∃ L, x < piSum d L) ↔ (∃ L, x < recip L) := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (piSum d j - x) (by grind)
    let L := j+n
    have hm : piSum d j ≤ piSum d L :=
      unsigned_mono (Nat.le_add_right _ _) (pi_nn d)
    have he := (pi_close d L).1
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩
  · rintro ⟨j,hj⟩
    obtain ⟨n,hn⟩ := q_small (recip j - x) (by grind)
    let L := j+n
    have hm : recip j ≤ recip L := (recip_pair (Nat.le_add_right _ _)).1
    have he := (pi_close d L).2
    have hq := hn L (by unfold L; omega)
    exact ⟨L, by grind⟩

theorem pi_limit (d : Nat) (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (P L * piSum d L) 1 ε := by
  obtain ⟨N,hN⟩ := q_small ε hε
  exact ⟨N,fun L hL => (pi_normalized d L).enlarge (Rat.le_of_lt (hN L hL))⟩

theorem pi_coordinate (p : Params) (j v : Int) (t : Nat) :
    piTerm (j+v-p.s-p.e).natAbs t =
      q (p.h j v t * p.k j v t) * (recip (p.h j v t) * recip (p.k j v t)) := by
  let d := j+v-p.s-p.e
  have hh : p.h j v t = t+d.natAbs ∧ p.k j v t = t ∨
      p.h j v t = t ∧ p.k j v t = t+d.natAbs := by
    unfold Params.h Params.k d
    omega
  change piTerm d.natAbs _ = _
  unfold piTerm
  rcases hh with ⟨h,k⟩ | ⟨h,k⟩
  · rw [h,k,Nat.mul_comm t, Rat.mul_comm (recip t)]
  · rw [h,k]

end Dicyclic.Variation

end
section -- Rectangular

/-!
The rectangular hit limit via first-column recurrences. The finite
complement identity and the analogous identity for the truncated
intersection sums control both signs of the dimension excess. No rank
enumeration or interchange of formal series is needed.
-/
namespace Dicyclic.Rectangular
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation

def U (r c : Nat) := q r + (1-q r)*probability r c

theorem uniform_base (c : Nat) : U 0 c = 1 := by unfold U; rw [q_zero]; grind

theorem uniform_step (r c : Nat) :
    U (r+1) (c+1) = q (r+1)*U (r+1) c + (1-q (r+1))*U r c := by
  unfold U
  rw [probability,q_step]
  grind

theorem complement (r c : Nat) :
    q r * (1 - probability (r+1) c) = q c * U r c := by
  induction c generalizing r with
  | zero =>
    unfold U
    rw [q_zero,probability]
    cases r <;> rw [probability] <;> grind
  | succ c ih =>
    cases r with
    | zero =>
      have h := ih 0
      rw [uniform_base,q_zero] at h
      rw [uniform_base, probability,q_step c, q_step 0,q_zero]
      grind
    | succ r =>
      have h := ih r
      have h' := ih (r+1)
      rw [uniform_step,probability, q_step (r+1),q_step c]
      rw [q_step r] at h' ⊢
      grind

theorem U_close (r c : Nat) : Close (U r c) (probability r c) (q r) := by
  have h := probability_unit r c
  have h1 := Rat.mul_nonneg (q_nn r) h.1
  have h2 := Rat.mul_le_mul_of_nonneg_left h.2 (q_nn r)
  unfold Close U
  grind

def W (d L : Nat) := sum (unsigned L) (fun t => piTerm d t * q t)
def posD (d L : Nat) := P L * W d L
def negD (d L : Nat) := q d * posD d L
def target (x : Int) (L : Nat) :=
  q (-x).toNat * posD x.natAbs L

theorem W_nonneg (d L : Nat) : 0 ≤ W d L :=
  sum_nonneg _ fun _ _ => Rat.mul_nonneg (pi_nn _ _) (q_nn _)

theorem W_bound (d L : Nat) : W d L ≤ piSum d L := by
  apply sum_mono; intro t _
  have h := Rat.mul_le_mul_of_nonneg_left (q_one t) (pi_nn d t)
  rw [Rat.mul_one] at h
  exact h

theorem posD_bounds (d L : Nat) : 0 ≤ posD d L ∧ posD d L ≤ 1+32*q L :=
  ⟨Rat.mul_nonneg (P_unit L).1 (W_nonneg _ _),
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (W_bound d L) (P_unit L).1) (pi_normalized d L).1⟩

theorem lower_shift (d t : Nat) :
    piTerm d (t+1) * (1-q (t+1)) = q (d+1) * (piTerm (d+1) t * q t) := by
  have h : (t+1)*(t+1+d) = (d+1)+(t*(t+(d+1))+t) := by
    rw [Nat.succ_mul,show t+1+d=t+(d+1) by omega]; omega
  unfold piTerm
  rw [h,q_add,q_add _ t,show t+1+d=t+(d+1) by omega]
  have := inv_step t
  grind

theorem complement_sum (d L : Nat) :
    piSum d (L+1) = W d (L+1) + q (d+1) * W (d+1) L := by
  have h (j n : Nat) : W j (n+1) = piTerm j (n+1)*q (n+1)+ W j n := by
    unfold W; rw [unsigned,sum]
  have h' (j n : Nat) : piSum j (n+1) = piTerm j (n+1)+piSum j n := by
    unfold piSum; rw [unsigned,sum]
  induction L with
  | zero =>
    rw [h',h]
    have hx := lower_shift d 0
    simp only [W,piSum,unsigned,sum,Rat.add_zero, q_zero, Rat.mul_one] at *
    grind
  | succ L ih =>
    rw [h',h,h (d+1)]
    have := lower_shift d (L+1)
    grind

theorem posD_close (d L : Nat) :
    Close (posD d L + q (d+1) * posD (d+1) L) 1 (48*q L) := by
  have hx := complement_sum d L
  rw [show piSum d (L+1) = piTerm d (L+1) + piSum d L by unfold piSum; rw [unsigned,sum],
      show W d (L+1) = piTerm d (L+1)*q (L+1)+W d L by unfold W; rw [unsigned,sum]] at hx
  have hm := pi_normalized d L
  have h1 := pi_le d (L+1)
  have h2 := q_mono (show L ≤ (L+1)*(L+1+d) by rw [Nat.succ_mul]; omega)
  have h3 := Rat.mul_nonneg (P_unit L).1 (pi_nn d (L+1))
  have h4 := Rat.mul_le_mul_of_nonneg_right (P_unit L).2 (pi_nn d (L+1))
  have h5 := Rat.mul_nonneg h3 (q_nn (L+1))
  have h6 := Rat.mul_le_mul_of_nonneg_left (q_one (L+1)) h3
  have h7 := q_nn L
  unfold Close at hm ⊢
  unfold posD
  have he := congrArg (fun x : Rat => P L * x) hx
  grind


theorem prob_step_pos (r c d : Nat) (hc : c = r+d) :
    probability (r+1) c = 1 - q d * U r c := by
  have h := complement r c
  rw [show q c = q r * q d by rw [hc,q_add]] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (q_pos r) <;> grind

theorem prob_step_neg (r c d : Nat) (hr : r = c+d) :
    U r c = q d * (1 - probability (r+1) c) := by
  have h := complement r c
  rw [show q r = q c * q d by rw [hr,q_add]] at h
  apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_left _ (q_pos c) <;> grind

private theorem next_pos {r c d L : Nat} (hc : c = r+(d+1))
    (h : Close (probability r c) (posD (d+1) L) (96*q L + 2*q r)) :
    Close (probability (r+1) c) (posD d L) (48*q L + q (d+1)*(96*q L + 3*q r)) := by
  have h0 := posD_close d L
  have h1 := ((U_close r c).trans h).scale (q_nn (d+1))
  rw [prob_step_pos r c _ hc]
  unfold Close at *
  grind

theorem pos_side (r c d L : Nat) (hc : c = r+d) (hd : 1 ≤ d) :
    Close (probability r c) (posD d L) (96*q L + 2*q r) := by
  induction r generalizing d with
  | zero =>
    have h := posD_bounds d L
    have := q_nn L
    rw [probability,q_zero]
    unfold Close
    grind
  | succ r ih =>
    have hc' : c = r+(d+1) := by omega
    have h0 := next_pos hc' (ih _ hc' (by omega))
    apply h0.enlarge
    have h1 := q_mono (show 2 ≤ d+1 by omega)
    rw [show q 2 = 1/4 by decide +kernel] at h1
    have h2 := Rat.mul_le_mul_of_nonneg_right h1 (q_nn r)
    have h3 := Rat.mul_le_mul_of_nonneg_right h1 (q_nn L)
    have := q_nn r
    have := q_nn L
    rw [q_step r]
    grind

theorem pos_bound (r c d L : Nat) (hc : c = r+d) :
    Close (probability r c) (posD d L) (96*q L + 4*q r) := by
  cases r with
  | zero =>
    have := posD_bounds d L
    have := q_nn L
    rw [probability,q_zero]
    unfold Close
    grind
  | succ r =>
    have hc' : c = r+(d+1) := by omega
    apply (next_pos hc' (pos_side _ _ _ L hc' (by omega))).enlarge
    have h := q_mono (show 1 ≤ d+1 by omega)
    rw [show q 1 = 1/2 by decide +kernel] at h
    have h1 := Rat.mul_le_mul_of_nonneg_right h (q_nn r)
    have h2 := Rat.mul_le_mul_of_nonneg_right h (q_nn L)
    have := q_nn r
    rw [q_step r]
    grind

theorem neg_aux (r c d L j : Nat) (hr : r = c+d) (hd : 1 ≤ d) :
    Close (probability r c) (negD d L) (48*q L + 2*q r + 33*q j) := by
  induction j generalizing r d with
  | zero =>
    have h := posD_bounds d L
    have h1 := Rat.mul_nonneg (q_nn d) h.1
    have h2 := Rat.mul_le_mul_of_nonneg_right (q_one d) h.1
    have := probability_unit r c
    have := q_nn L
    have := q_nn r
    rw [q_zero]
    unfold Close negD
    grind
  | succ j ih =>
    have hx := ih (r+1) (d+1) (by omega) (by omega)
    have hp := posD_close d L
    have hc : Close (1-probability (r+1) c) (posD d L)
        (96*q L + 2*q (r+1) + 33*q j) := by
      unfold negD at hx
      unfold Close at *
      grind
    have h1 := U_close r c
    rw [prob_step_neg _ _ _ hr] at h1
    apply (h1.symm.trans (hc.scale (q_nn d))).enlarge
    have h := q_mono hd
    rw [show q 1 = 1/2 by decide +kernel] at h
    have h2 := Rat.mul_le_mul_of_nonneg_right h (q_nn L)
    have h3 := Rat.mul_le_mul_of_nonneg_right h (q_nn r)
    have h4 := Rat.mul_le_mul_of_nonneg_right h (q_nn j)
    have := q_nn r
    rw [q_step j,q_step r]
    grind

theorem rectangular (r c L : Nat) :
    Close (probability r c) (target ((c : Int)-r) L) (96*q L + 4*q r) := by
  unfold target
  by_cases h : r ≤ c
  · rw [show (-((c:Int)-r)).toNat = 0 by omega, q_zero,Rat.one_mul]
    exact pos_bound _ _ _ _ (by omega)
  · have heq : ((c:Int)-r).natAbs = (-((c:Int)-r)).toNat := by omega
    rw [heq]
    apply (neg_aux r c _ L L (by omega) (by omega)).enlarge
    have := q_nn L
    have := q_nn r
    grind


theorem target_formula (x : Int) (L : Nat) :
    target x L = P L * sum (unsigned L) (fun t => piTerm x.natAbs t * q (t + (-x).toNat)) := by
  simp only [target, posD, W, q_add _ (-x).toNat, ← Rat.mul_assoc, sum_right]
  grind

theorem target_bounds (x : Int) (L : Nat) :
    0 ≤ target x L ∧ target x L ≤ 1 + 32*q L := by
  have h := posD_bounds x.natAbs L
  have h2 := Rat.mul_le_mul_of_nonneg_right (q_one (-x).toNat) h.1
  rw [Rat.one_mul] at h2
  exact ⟨Rat.mul_nonneg (q_nn _) h.1, Rat.le_trans h2 h.2⟩

theorem rectangular_sharp (r c L : Nat) :
    Close (probability r c) (target ((c : Int)-r) L) (2*q r + 100*q L) := by
  have h := rectangular (r+L) (c+L) L
  rw [show ((c+L : Nat) : Int) - ((r+L : Nat) : Int) = (c:Int)-r by omega] at h
  have h1 := diagonal r c L
  have h2 := q_mono (show L ≤ r+L by omega)
  have h3 := q_nn (r+L)
  unfold Close at *
  grind

/-- The finite D-truncations approach the rectangular hit probability
with error at most 2·2^{-r} in the limit. -/
theorem rectangular_limit (r c : Nat) (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ L, N ≤ L → Close (probability r c) (target ((c:Int)-r) L) (2*q r + ε) := by
  obtain ⟨N,hN⟩ := q_small (ε / 4) ((Rat.lt_div_iff (by decide +kernel)).mpr (by grind))
  refine ⟨N, fun L hL => (rectangular_sharp r c L).enlarge ?_⟩
  have h := hN L hL
  have := q_nn L
  grind

theorem transfer_prob (r c a b : Nat) (h : c+b = a+r) :
    Close (probability r c) (probability b a) (2*q r + 2*q b) := by
  by_cases h' : r ≤ b
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h'
    have hg := diagonal r c t
    have h1 := q_nn b
    have heq : a = c+t := by omega
    rw [← ht, ← heq] at hg
    unfold Close; grind
  · obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show b ≤ r by omega)
    have hg := diagonal b a t
    have h1 := q_nn r
    have heq : c = a+t := by omega
    rw [← ht, ← heq] at hg
    unfold Close; grind

end Dicyclic.Rectangular

end
section -- Growth

/-!
Two independent growing multiplicities (§6.3).

All estimates concern the actual finite rational sums. The constants are
represented by regular rational sequences, with equality defined by Same.
The two coordinates of the product use the parity of n and of n+m. The
shift-2 endpoint is transported back to parity zero. Rate allows every
nonnegative constant in the internal-pair error.

The only group-specific input to the analytic conclusion is a conditional
event bound and the internal-pair estimate. The finite separation input
is exactly the domain of Dicyclic.Mixed.verified.
-/

namespace Dicyclic.Growth

set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Rectangular

/-- A parity digit or the redundant shift 2 (translation of digit 0). -/
def atom (s : Nat) (i : Int) := gauss (1-(s:Int)) i
def x (s : Nat) (i u : Int) := i+u-s
def integrand (y : Int) (t : Nat) (top : Bool) :=
  piTerm y.natAbs t * (if top then 1-q (t+(-y).toNat) else 1)

def inner (y : Int) (L : Nat) (top : Bool) :=
  sum (unsigned L) fun t => integrand y t top

def part (s L : Nat) (top : Bool) :=
  sum (signed L) fun i => sum (signed L) fun u =>
    atom s i * (atom s u * inner (x s i u) L top)

def center (s L : Nat) := part s L true / part s L false

theorem atom_nn (s : Nat) (i : Int) : 0 ≤ atom s i := q_nn _

theorem int_unit (y : Int) (t : Nat) (top : Bool) :
    0 ≤ integrand y t top ∧ integrand y t top ≤ piTerm y.natAbs t := by
  unfold integrand
  cases top with
  | false => simp only [Bool.false_eq_true,↓reduceIte,Rat.mul_one]; exact ⟨pi_nn _ _,Rat.le_refl⟩
  | true =>
    simp only [↓reduceIte]
    have h := pi_nn y.natAbs t
    have h1 := Rat.mul_le_mul_of_nonneg_left (q_one (t+(-y).toNat)) h
    have h2 := Rat.mul_nonneg h (q_nn (t+(-y).toNat))
    grind

theorem inner_nn (y : Int) (L : Nat) (top : Bool) : 0 ≤ inner y L top :=
  sum_nonneg _ fun t _ => (int_unit y t top).1

theorem inner_den (y : Int) (L : Nat) : inner y L false = piSum y.natAbs L := by
  simp only [inner,integrand,piSum,Bool.false_eq_true,↓reduceIte,Rat.mul_one]

theorem inner_num (y : Int) (L : Nat) :
    P L * inner y L true = P L * piSum y.natAbs L - target y L := by
  rw [target_formula]
  have h (t : Nat) : integrand y t true =
      piTerm y.natAbs t - piTerm y.natAbs t * q (t+(-y).toNat) := by
    simp only [integrand,↓reduceIte];grind
  simp only [inner,h,sum_sub,piSum]
  grind

theorem inner_upper (y : Int) (L : Nat) : inner y L true ≤ inner y L false := by
  rw [inner_den]
  exact sum_mono _ fun t _ => (int_unit y t true).2

theorem part_nn (s L : Nat) (top : Bool) : 0 ≤ part s L top :=
  sum_nonneg _ fun _ _ => sum_nonneg _ fun _ _ =>
    Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))

theorem part_upper (s L : Nat) : part s L true ≤ part s L false :=
  sum_mono _ fun _ _ => sum_mono _ fun _ _ =>
    Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left
      (inner_upper _ _) (atom_nn ..)) (atom_nn ..)

theorem part_mono (s : Nat) (top : Bool) {L J : Nat} (h : L ≤ J) :
    part s L top ≤ part s J top := by
  have hn (i u : Int) : 0 ≤ atom s i * (atom s u * inner (x s i u) L top) :=
    Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))
  unfold part
  apply Rat.le_trans (signed_mono h fun i => sum_nonneg _ fun u _ => hn i u)
  apply sum_mono;intro i _
  apply Rat.le_trans (signed_mono h (hn i))
  apply sum_mono;intro u _
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  exact unsigned_mono h fun t => (int_unit _ t top).1

theorem part_ge (s L : Nat) : 1 ≤ part s L false := by
  apply Rat.le_trans _ (part_mono s false (Nat.zero_le L))
  have h : atom s 0 = 1 := by simp only [atom,gauss,Int.zero_mul,Int.toNat_zero,q_zero]
  simp only [part,signed,sum,Rat.add_zero,h,Rat.one_mul,inner_den,piSum,unsigned,pi_zero]
  exact recip_ge _

theorem part_pos (s L : Nat) : 0 < part s L false := by have := part_ge s L; grind

theorem center_unit (s L : Nat) : 0 ≤ center s L ∧ center s L ≤ 1 := by
  have hp := part_pos s L
  have h := part_nn s L true
  have h' := part_upper s L
  unfold center
  constructor <;> apply Rat.le_of_mul_le_mul_right _ hp <;>
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)] <;> grind

theorem center_mul (s L : Nat) : center s L * part s L false = part s L true :=
  Rat.div_mul_cancel (Rat.ne_of_gt (part_pos s L))


def upar (p : Params) := p.s + p.e

def base (p : Params) : Kernel := fun i j u v t =>
  atom p.s i * (atom p.s u * (atom (upar p) j *
    (atom (upar p) v * piTerm (x (upar p) j v).natAbs t)))

def reference (p : Params) (L : Nat) (top : Bool) : Kernel := fun i j u v t =>
  base p i j u v t * (P L * inner (x p.s i u) L top *
    (if top then 1-q (p.k j v t) else 1))

def actual (p : Params) (top : Bool) : Kernel := fun i j u v t =>
  p.mass i j u v t * (if top then 1-p.F i j u v t else 1)

theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    sum xs (fun i => sum ys (fun j => f i j)) =
    sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [sum]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [sum, Rat.zero_add];exact ih
  | cons x xs ih => simp only [sum,sum_add,ih]

theorem x_upper (p : Params) (j v : Int) : x (upar p) j v = j+v-p.s-p.e := by
  unfold x upar; omega

theorem base_nn (p : Params) (i j u v : Int) (t : Nat) : 0 ≤ base p i j u v t := by
  unfold base
  exact Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (pi_nn ..))))

theorem base_dom (p : Params) (i j u v : Int) (t : Nat) :
    base p i j u v t ≤ major p.A p.C i j u v t := by
  have hg (s : Nat) (a : Int) := atom_nn s a
  have h := pi_le (x (upar p) j v).natAbs t
  have hq := q_mono (Nat.mul_le_mul_left t (Nat.le_add_right t (x (upar p) j v).natAbs))
  have hs := q_nn (t*t)
  have hb : piTerm (x (upar p) j v).natAbs t ≤ 256 * square t := by
    unfold square;grind
  have hx := Rat.mul_le_mul_of_nonneg_left hb
    (Rat.mul_nonneg (hg p.s i) (Rat.mul_nonneg (hg (upar p) j)
      (Rat.mul_nonneg (hg p.s u) (hg (upar p) v))))
  have he : atom (upar p) = gauss p.C := by
    unfold atom Params.C upar
    rw [show (1-(↑(p.s+p.e):Int)) = (1-(p.s:Int)-p.e) by omega]
  have ha : atom p.s = gauss p.A := rfl
  unfold base major
  rw [he,ha] at hx ⊢
  grind

private theorem ref_one (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    reference p L top i j u v t =
    P L * ((atom p.s i * (atom p.s u * inner (x p.s i u) L top)) *
      (atom (upar p) j * (atom (upar p) v * integrand (x (upar p) j v) t top))) := by
  have h : p.k j v t = t + (-(x (upar p) j v)).toNat := by unfold Params.k; rw [x_upper]; omega
  unfold reference base integrand
  rw [h]
  grind

theorem reference_product (p : Params) (L : Nat) (top : Bool) :
    box L (reference p L top) = P L * (part p.s L top * part (upar p) L top) := by
  let f (i u : Int) := atom p.s i * (atom p.s u * inner (x p.s i u) L top)
  let g (j v : Int) := atom (upar p) j * (atom (upar p) v * inner (x (upar p) j v) L top)
  have he (i j u v : Int) :
      (sum (unsigned L) fun t => reference p L top i j u v t) = P L * (f i u * g j v) := by
    simp only [ref_one,sum_left,f,g,inner]
  unfold box
  simp only [he]
  calc
    _ = (sum (signed L) fun i => sum (signed L) fun u => sum (signed L) fun j =>
      sum (signed L) fun v => P L * (f i u * g j v)) := by
      exact congrArg (sum (signed L)) (funext fun i => sum_swap _ _ _)
    _ = _ := by
      simp only [sum_left,sum_right]
      rfl


/-- Summability with exponential slack, uniform over both lattice translates. -/
theorem base_tilted (p : Params) (i j u v : Int) (t : Nat) :
    base p i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by
  apply Rat.le_trans (base_dom p i j u v t)
  have h1 (x : Int) := gaussian_geom (a := p.A)
    (by unfold Params.A; have := p.hs; omega) (by unfold Params.A; omega) x
  have h2 (x : Int) := gaussian_geom (a := p.C)
    (by unfold Params.C; have := p.hs; have := p.he; omega) (by unfold Params.C; omega) x
  have h3 {x y a b : Rat} (hx : 0 ≤ x) (h : x ≤ a) (g : 0 ≤ y ∧ y ≤ b) :
      0 ≤ x*y ∧ x*y ≤ a*b := ⟨Rat.mul_nonneg hx g.1,prod_le hx g.1 h g.2⟩
  have hg (a k : Int) : 0 ≤ gauss a k := q_nn _
  have g1 := h3 (hg _ _) (h2 v) ⟨show 0 ≤ square t from q_nn _,square_geom t⟩
  have g2 := h3 (hg _ _) (h1 u) g1
  have g3 := h3 (hg _ _) (h2 j) g2
  have g4 := h3 (hg _ _) (h1 i) g3
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left g4.2 (by decide +kernel : (0:Rat) ≤ 256))
  unfold D geometric
  rw [q_add, q_add, q_add, q_add, q_add, show q 2 = 1/4 by decide +kernel]
  grind



def err (p : Params) (L t : Nat) := z (2*p.d) t + q L

def joint (p : Params) (L : Nat) (i j u v : Int) :=
  if p.ok i j ∧ p.ok u v then ratio L (p.gap i j) * ratio L (p.gap u v) else 0

theorem err_nn (p : Params) (L t : Nat) : 0 ≤ err p L t :=
  Rat.add_nonneg (Rat.le_of_lt (z_pos ..)) (q_nn _)

theorem joint_est (p : Params) (L : Nat) (i j u v : Int) (t : Nat) :
    Close (joint p L i j u v) 1 (20*err p L (D i j u v t)) := by
  let e := err p L (D i j u v t)
  have h1 : z (2*p.d) (D i j u v t) ≤ e := by unfold e err; have := q_nn L; grind
  have h2 : q L ≤ e := by unfold e err; have := z_pos (2*p.d) (D i j u v t); grind
  have hn : 0 ≤ 4*e := Rat.mul_nonneg (by decide +kernel) (err_nn ..)
  unfold joint
  split
  · have h3 : q (p.gap i j) ≤ e := by
      apply Rat.le_trans _ h1
      apply z_bound
      unfold Params.gap D; omega -splitNatAbs
    have h4 : q (p.gap u v) ≤ e := by
      apply Rat.le_trans _ h1
      apply z_bound
      unfold Params.gap D; omega -splitNatAbs
    have h := (ratio_close h2 h3).product (ratio_close h2 h4) (ratio_nn _ _)
      (by decide +kernel) (ratio_le _ _) (by decide +kernel : (1:Rat) ≤ 1) hn hn
    rw [Rat.one_mul] at h
    exact h.enlarge (show 4*(4*e)+1*(4*e) ≤ 20*e by grind)
  next hx =>
    have hh : 1 ≤ e := by
      apply Rat.le_trans _ h1
      rw [← q_zero]
      apply z_bound
      unfold Params.ok at hx
      unfold D; omega -splitNatAbs
    change Close 0 1 (20*e)
    unfold Close; grind

theorem actual_joint (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    (P L*P L)*actual p top i j u v t =
      base p i j u v t * (joint p L i j u v * (if top then 1-p.F i j u v t else 1)) := by
  unfold actual Params.mass joint
  split
  next h =>
    unfold base
    rw [x_upper, pi_coordinate]
    have h1 : atom p.s = gauss p.A := rfl
    have h2 : atom (upar p) = gauss p.C := by
      unfold atom Params.C upar
      rw [show (1-(↑(p.s+p.e):Int)) = (1-(p.s:Int)-p.e) by omega]
    rw [h1,h2]
    unfold Params.bare ratio
    grind
  next => rw [Rat.zero_mul,Rat.mul_zero,Rat.mul_zero]

theorem actual_close (p : Params) (L : Nat) (i j u v : Int) (t : Nat)
    (hi : p.ok i j) (hu : p.ok u v) :
    Close (1-p.F i j u v t)
      (P L * inner (x p.s i u) L true * (1-q (p.k j v t)))
      (132 * err p L (D i j u v t)) := by
  have hx : (p.cols j v t : Int) - p.rows i j u v t = x p.s i u := by
    unfold Params.rows Params.cols Params.h Params.k Params.gap x
    unfold Params.ok at hi hu
    omega
  have hr : q (p.rows i j u v t) ≤ z (2*p.d) (D i j u v t) := by
    apply z_bound
    unfold Params.rows Params.gap D
    omega -splitNatAbs
  have hp := rectangular_sharp (p.rows i j u v t) (p.cols j v t) L
  rw [hx] at hp
  have hπ := pi_normalized (x p.s i u).natAbs L
  have hδ := z_pos (2*p.d) (D i j u v t)
  have hk : 0 ≤ 1-q (p.k j v t) := by have := q_one (p.k j v t); grind
  have hq := q_nn L
  have he : Close (1-probability (p.rows i j u v t) (p.cols j v t))
      (P L * inner (x p.s i u) L true) (132 * err p L (D i j u v t)) := by
    rw [inner_num]
    unfold Close at *
    unfold err
    grind
  have hi' := he.scale hk
  have he' := Rat.mul_nonneg (q_nn (p.k j v t)) (err_nn p L (D i j u v t))
  unfold Close at *
  unfold Params.F factor
  grind


theorem ref_unit (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    0 ≤ P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ∧
    P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ≤ 33 := by
  have h := Rat.mul_nonneg (P_unit L).1 (inner_nn (x p.s i u) L top)
  have hu : inner (x p.s i u) L top ≤ piSum (x p.s i u).natAbs L :=
    sum_mono _ fun _ _ => (int_unit ..).2
  have hb := Rat.mul_le_mul_of_nonneg_left hu (P_unit L).1
  have hp := (pi_normalized (x p.s i u).natAbs L).1
  have hq := q_one L
  have h1 := Rat.mul_nonneg h (q_nn (p.k j v t))
  have h2 := Rat.mul_le_mul_of_nonneg_left (q_one (p.k j v t)) h
  split <;> grind

theorem discrepancy (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    let a := if top then 1-p.F i j u v t else 1
    let b := P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1)
    Close (joint p L i j u v * a) b (152 * err p L (D i j u v t)) := by
  let e := err p L (D i j u v t)
  have he : 0 ≤ e := err_nn ..
  have hw := joint_est p L i j u v t
  have ht := q_nn L
  have hz := z_pos (2*p.d) (D i j u v t)
  by_cases h : p.ok i j ∧ p.ok u v
  · cases top
    · simp only [Bool.false_eq_true,↓reduceIte,Rat.mul_one,inner_den]
      have hp := pi_normalized (x p.s i u).natAbs L
      apply (hw.trans hp.symm).enlarge
      unfold err; grind
    · simp only [↓reduceIte]
      have h1 : 0 ≤ p.F i j u v t ∧ p.F i j u v t ≤ 1 := factor_unit ..
      have h2 := actual_close p L i j u v t h.1 h.2
      have hh := hw.product h2 (by grind) (by decide +kernel)
        (show 1 - p.F i j u v t ≤ 1 by grind) (show (1:Rat) ≤ 1 by decide +kernel)
        (show 0 ≤ 20*e by grind) (show 0 ≤ 132*e by grind)
      rw [Rat.one_mul,Rat.one_mul] at hh
      exact hh.enlarge (by grind)
  · have hhi : 1 ≤ e := by
      have h1 : 1 ≤ z (2*p.d) (D i j u v t) := by
        rw [← q_zero];apply z_bound
        unfold Params.ok at h
        unfold D;omega -splitNatAbs
      unfold e err; grind
    dsimp only
    rw [joint,ite_eq_right h,Rat.zero_mul]
    have hb := ref_unit p L top i j u v t
    unfold Close
    unfold e at hhi
    grind

def localError (p : Params) (L : Nat) := 134217728 * 152 * (q p.d + q L)
def boxError (p : Params) (L : Nat) := localError p L * 162

theorem point_est (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    Close ((P L * P L) * actual p top i j u v t) (reference p L top i j u v t)
      (localError p L * geometric i j u v t) := by
  rw [actual_joint,reference]
  apply ((discrepancy p L top i j u v t).scale (base_nn p i j u v t)).enlarge
  have hh := Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 152) (err_nn p L (D i j u v t))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (base_tilted p i j u v t) hh)
  have h0 := geom_nn i j u v t
  have h1 := Rat.mul_le_mul_of_nonneg_right (q_one (D i j u v t)) (Rat.mul_nonneg (q_nn L) h0)
  have hz : q (D i j u v t) * z (2*p.d) (D i j u v t) = q p.d := by
    unfold z
    rw [Rat.mul_comm,Rat.div_mul_cancel (Rat.ne_of_gt (q_pos _)), show 2*p.d/2=p.d by omega]
  unfold localError err
  have hh2 := congrArg (fun a => a * geometric i j u v t) hz
  grind

theorem boxes (p : Params) (L : Nat) (top : Bool) :
    Close ((P L * P L) * box L (actual p top))
      (P L * (part p.s L top * part (upar p) L top)) (boxError p L) := by
  have h := sum_close L (g := fun i j u v t => P L*P L*actual p top i j u v t)
    (e := fun i j u v t => localError p L * geometric i j u v t) (point_est p L top)
  rw [box_left,box_left,reference_product] at h
  have he : 0 ≤ localError p L := Rat.mul_nonneg (by decide +kernel) (Rat.add_nonneg (q_nn _) (q_nn _))
  exact h.enlarge (Rat.mul_le_mul_of_nonneg_left (geom_sum L) he)


def approx (p : Params) (L : Nat) := center p.s L * center (upar p) L

theorem approx_unit (p : Params) (L : Nat) : 0 ≤ approx p L ∧ approx p L ≤ 1 := by
  have h := center_unit p.s L
  have g := center_unit (upar p) L
  have h' := prod_le h.1 g.1 h.2 g.2
  rw [Rat.one_mul] at h'
  exact ⟨Rat.mul_nonneg h.1 g.1,h'⟩

private theorem stable {a b c d e x f : Rat} (hu : 0 ≤ x ∧ x ≤ 1)
    (hf : 1/16 ≤ f) (ha : Close (f*a) c e) (hb : Close (f*b) d e) (hx : x*d = c) :
    Close a (x*b) (32*e) := by
  have he : 0 ≤ e := by unfold Close at ha; grind
  have ht := (hb.scale hu.1).enlarge (Rat.mul_le_mul_of_nonneg_right hu.2 he)
  rw [hx,Rat.one_mul] at ht
  have hm := Rat.mul_le_mul_of_nonneg_right hf he
  have hpos : 0 < f := by grind
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_left _ hpos <;> grind

theorem failure_box (p : Params) (L : Nat) :
    Close (p.partialSum false L - p.partialSum true L)
      (approx p L * p.partialSum false L) (32*boxError p L) := by
  have h := boxes p L true
  have g := boxes p L false
  have he : actual p true = fun i j u v t => p.kernel false i j u v t - p.kernel true i j u v t := by
    funext i j u v t
    simp only [actual,Params.kernel,Bool.false_eq_true,↓reduceIte]
    grind
  have hf : actual p false = p.kernel false := by
    funext i j u v t
    simp only [actual,Params.kernel,Bool.false_eq_true,↓reduceIte,Rat.mul_one]
  rw [he,box_sub] at h
  rw [hf] at g
  have hz := prod_le (by decide +kernel : (0:Rat) ≤ 1/4) (by decide +kernel) (P_floor L) (P_floor L)
  rw [show (1:Rat)/4*(1/4) = 1/16 by decide +kernel] at hz
  apply stable (approx_unit p L) hz h g
  unfold approx
  rw [← center_mul p.s L,← center_mul (upar p) L]
  grind

theorem failure_transfer {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (approx p L) (2*summed n + 32*boxError p L) := by
  have hf : Test p.F := fun _ _ _ _ _ => factor_unit ..
  have h := large_box hn hg hf hgf hl
  have he : box L p.mass = p.partialSum false L := rfl
  have hx : box L (weightTest p.mass p.F) = p.partialSum true L := rfl
  rw [he,hx] at h
  have h1 := failure_box p L
  have hm : 1 ≤ p.partialSum false L := mass_lower p L
  have h2 := p.denom_pos L
  have h3 : 0 ≤ 2*summed n + 32*boxError p L := by unfold Close at h h1; grind
  have h4 := Rat.mul_le_mul_of_nonneg_right hm h3
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_left _ h2 <;> grind

theorem joint_rate {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (approx p L)
      (300000000000000 * (q (n/2)+q p.d)) := by
  apply (failure_transfer hn hg hgf hl).enlarge
  rw [geometric_rate]
  have h := q_mono (show p.d ≤ L by unfold r m at hl; omega)
  have := q_nn (n/2)
  have := q_nn p.d
  unfold boxError localError
  grind


private theorem sum_zero (xs : List α) : sum xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sum,ih,Rat.zero_add]

private theorem choose (L : Nat) (a : Rat) :
    sum (signed L) (fun i => if i = 0 then a else 0) = a := by
  induction L with
  | zero => simp only [signed,sum,↓reduceIte,Rat.add_zero]
  | succ L ih =>
    rw [signed,sum,sum,ite_eq_right (by omega),ite_eq_right (by omega),ih,Rat.zero_add,Rat.zero_add]

def embed (s : Nat) (top : Bool) : Kernel := fun i j u v t =>
  if j = 0 then if v = 0 then atom s i * (atom s u * integrand (x s i u) t top)
    else 0 else 0

theorem embed_part (s L : Nat) (top : Bool) : box L (embed s top) = part s L top := by
  have pull {α : Type} (xs : List α) (c : Prop) [Decidable c] (g : α → Rat) :
      sum xs (fun i => if c then g i else 0) = if c then sum xs g else 0 := by
    split
    · rfl
    · exact sum_zero _
  simp only [box,embed,pull,choose,sum_left,part,inner]

theorem embed_dom (s : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    embed s top i j u v t ≤ major (1-(s:Int)) 0 i j u v t := by
  have hz : 0 ≤ major (1-(s:Int)) 0 i j u v t :=
    Rat.mul_nonneg (by decide +kernel) (Rat.mul_nonneg (q_nn _)
      (Rat.mul_nonneg (q_nn _) (Rat.mul_nonneg (q_nn _)
        (Rat.mul_nonneg (q_nn _) (q_nn _)))))
  unfold embed
  split
  next hj =>
    split
    next hv =>
      subst j v
      have h := pi_le (x s i u).natAbs t
      have hq := q_mono (Nat.mul_le_mul_left t (Nat.le_add_right t (x s i u).natAbs))
      have hs := q_nn (t*t)
      have hb : integrand (x s i u) t top ≤ 256 * square t := by
        have := (int_unit (x s i u) t top).2
        unfold square; grind
      have hm := Rat.mul_le_mul_of_nonneg_left hb
        (Rat.mul_nonneg (atom_nn s i) (atom_nn s u))
      unfold atom at hm ⊢
      unfold major
      rw [show gauss 0 0 = 1 by decide +kernel]
      grind
    next => exact hz
  next => exact hz

theorem part_tail {s : Nat} (hs : s ≤ 2) (top : Bool) {L J : Nat} (h : L ≤ J) :
    part s J top ≤ part s L top + tail L := by
  rw [←embed_part,←embed_part]
  exact dominated_tail (by omega) (by omega) (by omega) (by omega) h (embed_dom s top)

theorem center_close {s : Nat} (hs : s ≤ 2) {L J : Nat} (h : L ≤ J) :
    Close (center s J) (center s L) (tail L) := by
  have h1 := part_tail hs true h
  have h2 := part_tail hs false h
  have h3 := part_mono s true h
  have h4 := part_mono s false h
  have h5 := center_mul s J
  have h6 := center_mul s L
  have h7 := Rat.mul_le_mul_of_nonneg_left h2 (center_unit s J).1
  have h8 := Rat.mul_le_mul_of_nonneg_left h4 (center_unit s J).1
  have h9 := Rat.mul_le_mul_of_nonneg_right (center_unit s J).2 (Rat.le_of_lt (tail_pos L))
  have h10 := Rat.mul_le_mul_of_nonneg_right (part_ge s L) (Rat.le_of_lt (tail_pos L))
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos s L) <;> grind


theorem translate (L : Nat) (f : Int → Rat) :
    (sum (signed L) fun i => f (i-1)) + f L =
      sum (signed L) f + f (-(L:Int)-1) := by
  induction L with
  | zero =>
    simp only [signed,sum,Rat.add_zero,Int.natCast_zero,Int.neg_zero]
    grind
  | succ L ih =>
    rw [signed,sum,sum,sum,sum]
    simp only [Int.natCast_add,Int.natCast_one]
    rw [show ((L:Int)+1)-1=L by omega,show -((L:Int)+1)=-(L:Int)-1 by omega]
    grind

theorem shift_right (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) :
    (sum (signed L) fun i => f (i-1)) ≤ sum (signed (L+1)) f := by
  have h := translate L f
  rw [signed,sum,sum]
  have := hn L
  have := hn (L+1)
  rw [show -((L:Int)+1)=-(L:Int)-1 by omega]
  grind

theorem shift_left (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) :
    sum (signed L) f ≤ (sum (signed (L+1)) fun i => f (i-1)) := by
  have h := translate L f
  rw [signed,sum,sum]
  have := hn (-(L:Int)-1)
  have := hn (-((L:Int)+1)-1)
  rw [show ((L:Int)+1)-1=L by omega]
  grind

def row (s L : Nat) (top : Bool) (i u : Int) :=
  atom s i * (atom s u * inner (x s i u) L top)

theorem row_nn (s L : Nat) (top : Bool) (i u : Int) : 0 ≤ row s L top i u :=
  Rat.mul_nonneg (atom_nn ..) (Rat.mul_nonneg (atom_nn ..) (inner_nn ..))

theorem row_mono (s L : Nat) (top : Bool) (i u : Int) :
    row s L top i u ≤ row s (L+1) top i u := by
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
  exact unsigned_mono (Nat.le_succ _) fun t => (int_unit _ t top).1

theorem row_translate (L : Nat) (top : Bool) (i u : Int) :
    row 2 L top i u = row 0 L top (i-1) (u-1) := by
  have ha (j : Int) : atom 2 j = atom 0 (j-1) := by
    unfold atom gauss
    rw [show j*(j+(1-(2:Nat)))=(j-1)*((j-1)+(1-(0:Nat))) by grind]
  have hx : x 2 i u = x 0 (i-1) (u-1) := by unfold x;omega
  unfold row
  rw [ha i,ha u,hx]

theorem shift_part (L : Nat) (top : Bool) :
    part 2 L top ≤ part 0 (L+1) top ∧ part 0 L top ≤ part 2 (L+1) top := by
  have h (j : Nat) : part 2 j top =
      (sum (signed j) fun i => sum (signed j) fun u => row 0 j top (i-1) (u-1)) := by
    change (sum (signed j) fun i => sum (signed j) fun u => row 2 j top i u) = _
    simp only [row_translate]
  rw [h,h]
  constructor
  · apply Rat.le_trans (shift_right L
      (fun i => sum (signed L) fun u => row 0 L top i (u-1))
      (fun i => sum_nonneg _ fun u _ => row_nn ..))
    apply sum_mono;intro i _
    apply Rat.le_trans (shift_right L (row 0 L top i) (row_nn _ _ _ _))
    exact sum_mono _ fun u _ => row_mono ..
  · apply Rat.le_trans (shift_left L
      (fun i => sum (signed L) fun u => row 0 L top i u)
      (fun i => sum_nonneg _ fun u _ => row_nn ..))
    apply sum_mono;intro i _
    apply Rat.le_trans (shift_left L (row 0 L top (i-1)) (row_nn _ _ _ _))
    exact sum_mono _ fun u _ => row_mono ..

theorem shift_center (L : Nat) : Close (center 2 L) (center 0 L) (2*tail L) := by
  have h (top : Bool) : Close (part 2 L top) (part 0 L top) (tail L) :=
    ⟨Rat.le_trans (shift_part L top).1 (part_tail (by decide) top (Nat.le_succ _)),
      Rat.le_trans (shift_part L top).2 (part_tail (by decide) top (Nat.le_succ _))⟩
  have g := (h false).scale (center_unit 2 L).1
  have h1 := Rat.mul_le_mul_of_nonneg_right (center_unit 2 L).2 (Rat.le_of_lt (tail_pos L))
  have h2 := Rat.mul_le_mul_of_nonneg_right (part_ge 0 L) (Rat.le_of_lt (tail_pos L))
  rw [center_mul] at g
  have he := h true
  rw [← center_mul 0 L] at he
  unfold Close at *
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos 0 L) <;> grind


theorem tail_geom (L : Nat) : tail L ≤ 262656*q L := by
  have h1 := q_mono (show L ≤ L*(L+1) by rw [Nat.mul_succ];omega)
  have h2 := q_mono (show L ≤ (L+1)*(L+1) by rw [Nat.succ_mul];omega)
  have := q_nn L
  unfold tail;grind

theorem part_max (s L : Nat) (hs : s ≤ 2) : part s L false ≤ 300000 := by
  have h := part_tail hs false (Nat.zero_le L)
  have hh : part s 0 false ≤ 4 := by
    have : atom s 0 = 1 := by simp only [atom,gauss,Int.zero_mul,Int.toNat_zero,q_zero]
    simp only [part,signed,sum,Rat.add_zero,this,Rat.one_mul,inner_den,piSum,unsigned,pi_zero]
    exact recip_bound _
  have ht := tail_geom 0
  rw [q_zero] at ht
  grind

theorem deficit (s L : Nat) (hs : s ≤ 2) : 1/4 ≤ part s L false - part s L true := by
  have eq (n : Nat) : part s n false - part s n true =
      box n (fun i j u v t => embed s false i j u v t - embed s true i j u v t) := by
    rw [box_sub,embed_part,embed_part]
  rw [eq]
  apply Rat.le_trans _ (box_mono (Nat.zero_le L) _)
  · rw [← eq]
    have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  · intro i j u v t
    apply (Rat.le_iff_sub_nonneg _ _).mp
    unfold embed
    split
    · split
      · apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
        apply Rat.mul_le_mul_of_nonneg_left _ (atom_nn ..)
        simp only [integrand, Bool.false_eq_true, ↓reduceIte, Rat.mul_one]
        exact (int_unit (x s i u) t true).2
      · exact Rat.le_refl
    · exact Rat.le_refl

theorem interior (s L : Nat) (hs : s ≤ 2) (hL : 1 ≤ L) :
    1/1200000 ≤ center s L ∧ center s L ≤ 1 - 1/1200000 := by
  have h : 1/4 ≤ part s 1 true := by
    have h : s = 0 ∨ s = 1 ∨ s = 2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  have hf := part_mono s true hL
  have hd := deficit s L hs
  have hm := part_max s L hs
  have hx := center_mul s L
  constructor <;> apply Rat.le_of_mul_le_mul_right _ (part_pos s L) <;> grind

theorem lower_le {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z) (L : Nat) :
    p.lower L ≤ z := by
  by_cases hc : p.lower L ≤ z
  · exact hc
  · have hh := h z (p.lower_mem (L := L) (Rat.not_le.mp hc))
    exact False.elim (Rat.lt_irrefl hh)

theorem cut_unit {p : Params} {z : Rat} (h : p.meanCut z) : z < 1 := by
  obtain ⟨L,b,hb,hu,hz⟩ := h
  have h1 := hu L
  have h2 := (p.unit L).2
  apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt hb)
  grind

theorem approx_above {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z)
    (hz : z ≤ 1) (L : Nat) :
    1-z ≤ approx p L + (32*boxError p L + tail L) := by
  have h1 := lower_le h L
  have h2 := p.denom_pos L
  have ht := tail_pos L
  have h3 := Rat.mul_le_mul_of_nonneg_right h1
    (show 0 ≤ p.partialSum false L + tail L by grind)
  unfold Params.lower at h3
  rw [Rat.div_mul_cancel (by grind)] at h3
  have h4 := Rat.mul_le_mul_of_nonneg_right hz (Rat.le_of_lt ht)
  have h5 := failure_box p L
  have hm := mass_lower p L
  change 1 ≤ p.partialSum false L at hm
  unfold Close at h5
  have h6 := Rat.mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 32*boxError p L + tail L by grind)
  apply Rat.le_of_mul_le_mul_right _ h2
  grind

theorem approx_below {p : Params} {z : Rat} (h : p.meanCut z) (L : Nat) :
    approx p L ≤ 1-z + (32*boxError p L + tail L) := by
  have h1 := p.upper_bound h L
  have h2 := p.denom_pos L
  have ht := tail_pos L
  have h3 := (Rat.lt_div_iff h2).mp h1
  have h5 := failure_box p L
  have hm := mass_lower p L
  change 1 ≤ p.partialSum false L at hm
  unfold Close at h5
  have h6 := Rat.mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 32*boxError p L + tail L by grind)
  apply Rat.le_of_mul_le_mul_right _ h2
  grind

theorem squares (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (L : Nat) :
    center 0 L * center 0 L + 1/100000 ≤ center 1 L * center 1 L +
      500000000000000 * q L := by
  obtain ⟨z,hz,he⟩ := all_even verified L
  have h1 := approx_above hz (by have := cut_unit he; grind) L
  have h2 := approx_below he L
  have ht := tail_geom L
  have := q_nn L
  change 1-z ≤ center 1 L * center 1 L + (32*(134217728 * 152 * (q L + q L) * 162) + tail L) at h1
  change center 0 L * center 0 L ≤ 1-(z + 1/100000) + (32*(134217728 * 152 * (q L + q L) * 162) + tail L) at h2
  grind


/-- Cauchy representatives for the three failure probabilities. -/
def code (j L : Nat) :=
  if j = 0 then center 0 L * center 0 L
  else if j = 1 then center 0 L * center 1 L
  else center 1 L * center 1 L

def branch (n m : Nat) := n%2 + (n+m)%2

theorem branch_le (n m : Nat) : branch n m ≤ 2 := by unfold branch;omega

theorem geometric_mean (L : Nat) :
    code 1 L * code 1 L = code 0 L * code 2 L := by
  simp only [code, ↓reduceIte]
  grind

theorem separation (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) :
    center 0 L + 1/400000 ≤ center 1 L := by
  have h0 := squares verified L
  have hq := q_mono hL
  have he : 500000000000000*q 100 ≤ 1/200000 := by decide +kernel
  have hu := center_unit 0 L
  have hv := center_unit 1 L
  have h1 : center 0 L ≤ center 1 L := by
    by_cases hx : center 1 L ≤ center 0 L
    · have := prod_le hv.1 hv.1 hx hx
      grind
    · exact (Rat.le_of_lt (Rat.not_le.mp hx))
  have h2 := Rat.mul_le_mul_of_nonneg_right
    (show center 0 L + center 1 L ≤ 2 by grind)
    (show 0 ≤ center 1 L - center 0 L by grind)
  grind

theorem ordered (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) :
    code 0 L + 1/480000000000 ≤ code 1 L ∧
    code 1 L + 1/480000000000 ≤ code 2 L := by
  have h := separation verified hL
  have hh := interior 0 L (by decide) (by omega)
  have h1 := Rat.mul_le_mul_of_nonneg_left h (center_unit 0 L).1
  have h2 := Rat.mul_le_mul_of_nonneg_left h (center_unit 1 L).1
  simp only [code,↓reduceIte]
  grind

theorem product_close {a b c d e : Rat}
    (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1)
    (h : Close a b e) (g : Close c d e) :
    Close (a*c) (b*d) (2*e) := by
  have he : 0 ≤ e := by unfold Close at h; grind
  have hh := g.product h ha.1 hd.1 ha.2 hd.2 he he
  rw [Rat.mul_comm c a,Rat.mul_comm d b] at hh
  exact hh.enlarge (by grind)

theorem code_close (j : Nat) {L J : Nat} (h : L ≤ J) :
    Close (code j J) (code j L) (2*tail L) := by
  unfold code
  split
  · exact product_close (center_unit ..) (center_unit ..) (center_close (by decide) h)
      (center_close (by decide) h)
  · split <;> exact product_close (center_unit ..) (center_unit ..) (center_close (by decide) h)
      (center_close (by decide) h)

theorem shift_equiv (p : Params) (L : Nat) :
    Close (approx p L) (code (p.s + (upar p)%2) L) (2*tail L) := by
  have h := p.hs
  have he := p.he
  have hm := (shift_center L).scale (center_unit 1 L).1
  have ht := tail_pos L
  have hh := Rat.mul_le_mul_of_nonneg_right (center_unit 1 L).2 (Rat.le_of_lt ht)
  obtain ⟨s,e,d,hs,he'⟩ := p
  have h1 : s=0 ∨ s=1 := by omega
  have h2 : e=0 ∨ e=1 := by omega
  rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;>
    simp only [approx,upar,code,Nat.reduceAdd,Nat.reduceMod,↓reduceIte,Close] <;>
    unfold Close at hm <;> grind

theorem two_parameter {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n)
    (hs : (r p n)%2 = p.s) (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) :
    Close (1-finiteMean p n g) (code (branch n (m p)) L)
      (400000000000000 * (q (n/2)+q (m p/2))) := by
  have hx : branch n (m p) = p.s + (upar p)%2 := by
    unfold branch upar m
    unfold r m at hs
    omega
  have hq := q_mono (show p.d ≤ L by unfold r m at hl; omega)
  have ht := tail_geom L
  have := q_nn p.d
  have := q_nn (n/2)
  have he := p.he
  rw [hx,show m p/2=p.d by unfold m;omega]
  exact ((joint_rate hn hg hgf hl).trans (shift_equiv p L)).enlarge (by grind)


/-- Parameters of a concrete instance are
supplied by the group counting theorem. obs is a failure probability. -/
def Rate (obs : Nat → Nat → Rat) :=
  ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
    Close (obs n m) (code (branch n m) L) (K * (q (n/2) + q (m/2)))

def Observation (obs : Nat → Nat → Rat) (K : Rat) :=
  ∀ n m' : Nat, 2 ≤ n →
  ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
    Close (obs n m') (1-finiteMean p n g) (K*q (n/2))

theorem rate {obs : Nat → Nat → Rat} {K : Rat} (hK : 0 ≤ K)
    (h : Observation obs K) : Rate obs := by
  refine ⟨K+400000000000000, by grind, ?_⟩
  intro n m' L hn hL
  obtain ⟨p,g,hm,hs,hg,hgf,hc⟩ := h n m' hn
  subst m'
  have hx := two_parameter (L := L) hn hs hg hgf hL
  have := Rat.mul_nonneg hK (q_nn (m p/2))
  exact (hc.trans hx).enlarge (by grind)

theorem external_rate {obs : Nat → Nat → Rat}
    (h : ∀ n m' : Nat, 2 ≤ n →
      ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
        obs n m' = 1-finiteMean p n g) : Rate obs := by
  apply rate (K := 0) (by decide +kernel)
  intro n m' hn
  obtain ⟨p,g,hm,hs,hg,hgf,hc⟩ := h n m' hn
  exact ⟨p,g,hm,hs,hg,hgf,by unfold Close; rw [hc];grind⟩

/-- Adapter for the two endpoint inequalities of InternalBounds.outside_to_all. -/
theorem outside_error {n : Nat} {o f : Rat} (h : o ≤ f)
    (he : (2:Rat)^(n/2) * (f-o) ≤ 512) :
    Close (1-f) (1-o) (512*q (n/2)) := by
  have hx := Rat.mul_le_mul_of_nonneg_left he (q_nn (n/2))
  have hq := q_clear (n/2)
  rw [Rat.natCast_pow, Rat.natCast_ofNat, Rat.mul_comm] at hq
  rw [← Rat.mul_assoc, hq,Rat.one_mul] at hx
  have := q_nn (n/2)
  unfold Close;grind

theorem all_rate {sd : Nat → Nat → Rat}
    (h : ∀ n m' : Nat, 2 ≤ n →
      ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧
        finiteMean p n g ≤ sd n m' ∧ (2:Rat)^(n/2) * (sd n m' - finiteMean p n g) ≤ 512) :
    Rate (fun n m' => 1-sd n m') := by
  apply rate (K := 512) (by decide +kernel)
  intro n m' hn
  obtain ⟨p,g,hm,hs,hg,hgf,hl,hu⟩ := h n m' hn
  exact ⟨p,g,hm,hs,hg,hgf,outside_error hl hu⟩

def Regular (v : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (v i) (v j) ε

def Same (v w : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ L, N ≤ L → Close (v L) (w L) ε

def Cluster (obs : Nat → Nat → Rat) (v : Nat → Rat) :=
  ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ n m L, N ≤ n ∧ N ≤ m ∧ N ≤ L ∧ Close (obs n m) (v L) ε

theorem center_regular (s : Nat) (hs : s ≤ 2) : Regular (center s) := by
  intro ε he
  obtain ⟨N,hN⟩ := tail_small ε he
  refine ⟨N,fun i j hi hj => ?_⟩
  cases Nat.le_total i j with
  | inl h => exact (center_close hs h).symm.enlarge (Rat.le_of_lt (hN _ hi))
  | inr h => exact (center_close hs h).enlarge (Rat.le_of_lt (hN _ hj))

theorem code_regular (j : Nat) : Regular (code j) := by
  intro ε he
  obtain ⟨N,hN⟩ := tail_small (ε/2) (by grind)
  refine ⟨N,fun i k hi hk => ?_⟩
  cases Nat.le_total i k with
  | inl h => exact (code_close j h).symm.enlarge (by have := hN _ hi;grind)
  | inr h => exact (code_close j h).enlarge (by have := hN _ hk;grind)


theorem near {obs : Nat → Nat → Rat} (h : Rate obs) (ε : Rat) (he : 0 < ε) :
    ∃ N, ∀ n m L, N ≤ n → N ≤ m → n+m ≤ L →
      Close (obs n m) (code (branch n m) L) ε := by
  obtain ⟨K,hK,h⟩ := h
  have hε : 0 < ε / K := (Rat.lt_div_iff hK).mpr (by grind)
  obtain ⟨N,hN⟩ := q_small _ hε
  refine ⟨2*N+2,fun n m L hn hm hL => (h n m L (by omega) hL).enlarge ?_⟩
  have h1 := (Rat.lt_div_iff hK).mp (hN (n/2) (by omega))
  have h2 := (Rat.lt_div_iff hK).mp (hN (m/2) (by omega))
  grind

def Often (v : Nat → Rat) (j : Nat) :=
  ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ L, N ≤ L ∧ Close (v L) (code j L) ε

private theorem bad {v : Nat → Rat} {j : Nat} (h : ¬Often v j) :
    ∃ ε : Rat, 0 < ε ∧ ∃ N : Nat, ∀ L, N ≤ L → ¬Close (v L) (code j L) ε := by
  unfold Often at h
  obtain ⟨ε,h⟩ := Classical.not_forall.mp h
  obtain ⟨he,h⟩ := Classical.not_imp.mp h
  obtain ⟨N,hN⟩ := Classical.not_forall.mp h
  exact ⟨ε,he,N,fun L hL hc => hN ⟨L,hL,hc⟩⟩

theorem pick {obs : Nat → Nat → Rat} {v : Nat → Rat}
    (h : Rate obs) (hv : Regular v) (hc : Cluster obs v) :
    ∃ j, j ≤ 2 ∧ Often v j := by
  apply Classical.byContradiction; intro hf
  obtain ⟨e0,h0,N0,f0⟩ := bad (j := 0) (v := v) (fun h0 => hf ⟨0,by decide,h0⟩)
  obtain ⟨e1,h1,N1,f1⟩ := bad (j := 1) (v := v) (fun h1 => hf ⟨1,by decide,h1⟩)
  obtain ⟨e2,h2,N2,f2⟩ := bad (j := 2) (v := v) (fun h2 => hf ⟨2,by decide,h2⟩)
  let ε := min e0 (min e1 e2) / 3
  have he : 0 < ε ∧ ε+ε+ε ≤ e0 ∧ ε+ε+ε ≤ e1 ∧ ε+ε+ε ≤ e2 := by unfold ε;grind
  obtain ⟨N,hN⟩ := near h ε he.1
  obtain ⟨M,hM⟩ := hv ε he.1
  obtain ⟨n,m,L,hn,hm,hL,hx⟩ := hc ε he.1 (N0+N1+N2+N+M)
  let J := L+n+m
  have hJ : L ≤ J ∧ n+m ≤ J := by unfold J;omega
  have hy := hN n m J (by omega) (by omega) hJ.2
  have hz := hM J L (by omega) (by omega)
  have hg := (hz.trans hx.symm).trans hy
  have hh := branch_le n m
  have hd : branch n m = 0 ∨ branch n m = 1 ∨ branch n m = 2 := by omega
  rcases hd with h'|h'|h' <;> rw [h'] at hg
  · exact f0 J (by omega) (hg.enlarge he.2.1)
  · exact f1 J (by omega) (hg.enlarge he.2.2.1)
  · exact f2 J (by omega) (hg.enlarge he.2.2.2)

theorem often_same {v : Nat → Rat} {j : Nat} (hv : Regular v) (h : Often v j) :
    Same v (code j) := by
  intro ε he
  have hε : 0 < ε/3 := by grind
  obtain ⟨N,hN⟩ := hv _ hε
  obtain ⟨M,hM⟩ := code_regular j _ hε
  obtain ⟨L,hL,hx⟩ := h _ hε (N+M)
  refine ⟨N+M, fun J hJ => ?_⟩
  have h1 := hN J L (by omega) (by omega)
  have h2 := hM L J (by omega) (by omega)
  exact ((h1.trans hx).trans h2).enlarge (by grind)

theorem occurs (j N : Nat) (hj : j ≤ 2) :
    ∃ n m, N ≤ n ∧ N ≤ m ∧ branch n m = j := by
  have h : j=0 ∨ j=1 ∨ j=2 := by omega
  unfold branch
  rcases h with rfl|rfl|rfl
  · exact ⟨2*N,2*N,by omega⟩
  · exact ⟨2*N,2*N+1,by omega⟩
  · exact ⟨2*N+1,2*N,by omega⟩

theorem same_cluster {obs : Nat → Nat → Rat} {v : Nat → Rat} {j : Nat}
    (h : Rate obs) (hj : j ≤ 2) (hc : Same v (code j)) : Cluster obs v := by
  intro ε he N
  have hε : 0 < ε/2 := by grind
  obtain ⟨M,hM⟩ := near h _ hε
  obtain ⟨K,hK⟩ := hc _ hε
  obtain ⟨n,m,hn,hm,hj⟩ := occurs j (N+M+K) hj
  have hx := hM n m (n+m) (by omega) (by omega) (Nat.le_refl _)
  rw [hj] at hx
  exact ⟨n,m,n+m,by omega,by omega,by omega,
    (hx.trans (hK _ (by omega)).symm).enlarge (by grind)⟩

/-- Every limit point of any regular rational representative is one
of the three products. Each of the products occurs at arbitrarily
large n and m. -/
theorem cluster_iff {obs : Nat → Nat → Rat} {v : Nat → Rat} (h : Rate obs) (hv : Regular v) :
    Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j) := by
  constructor
  · intro hc
    obtain ⟨j,hj,hj'⟩ := pick h hv hc
    exact ⟨j,hj,often_same hv hj'⟩
  · rintro ⟨j,hj,hc⟩
    exact same_cluster h hj hc


theorem code_different (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j) :
    ¬Same (code i) (code j) := by
  intro he
  obtain ⟨N,hN⟩ := he (1/960000000000) (by decide +kernel)
  have hx := hN (N+100) (by omega)
  have ht := ordered verified (L := N+100) (by omega)
  have h1 : i=0 ∨ i=1 ∨ i=2 := by omega
  have h2 : j=0 ∨ j=1 ∨ j=2 := by omega
  unfold Close at hx
  rcases h1 with rfl|rfl|rfl <;> rcases h2 with rfl|rfl|rfl <;> grind

theorem cluster_all {obs : Nat → Nat → Rat} (h : Rate obs) (j : Nat) (hj : j ≤ 2) :
    Cluster obs (code j) :=
  same_cluster h hj (by
    intro ε he
    exact ⟨0,fun _ _ => by unfold Close;grind⟩)

/-- In the Cauchy presentation, exactly three distinct limits.
Regular representatives model a real number up to Same, and the
middle value satisfies the geometric-mean identity pointwise. -/
theorem exactly_three (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d)
    {obs : Nat → Nat → Rat} (h : Rate obs) :
    (∀ v, Regular v → (Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j))) ∧
    (∀ j, j ≤ 2 → Regular (code j) ∧ Cluster obs (code j)) ∧
    (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Same (code i) (code j)) ∧
    (∀ L, code 1 L * code 1 L = code 0 L * code 2 L) :=
  ⟨fun _ hv => cluster_iff h hv,fun j hj => ⟨code_regular j,cluster_all h j hj⟩,
    fun _ _ hi hj hne => code_different verified hi hj hne,geometric_mean⟩

theorem parity_formula (n m L : Nat) :
    code (branch n m) L = center (n%2) L * center ((n+m)%2) L := by
  have h1 : n%2=0 ∨ n%2=1 := by omega
  have h2 : (n+m)%2=0 ∨ (n+m)%2=1 := by omega
  unfold branch
  rcases h1 with h|h <;> rcases h2 with g|g <;> rw [h,g] <;>
    first | rfl | exact Rat.mul_comm _ _

theorem rate_formula {obs : Nat → Nat → Rat} (h : Rate obs) :
    ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L →
      Close (obs n m) (center (n%2) L * center ((n+m)%2) L)
        (K * (q (n/2)+q (m/2))) := by
  obtain ⟨K,hK,h⟩ := h
  exact ⟨K,hK,fun n m L hn hL => by rw [← parity_formula]; exact h n m L hn hL⟩

end Dicyclic.Growth

end
section -- Mixed0

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap00 : gap 0 := by unfold gap; decide +kernel
theorem gap08 : gap 8 := by unfold gap; decide +kernel
theorem gap16 : gap 16 := by unfold gap; decide +kernel
theorem gap24 : gap 24 := by unfold gap; decide +kernel
theorem gap32 : gap 32 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed1

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap01 : gap 1 := by unfold gap; decide +kernel
theorem gap09 : gap 9 := by unfold gap; decide +kernel
theorem gap17 : gap 17 := by unfold gap; decide +kernel
theorem gap25 : gap 25 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed2

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap02 : gap 2 := by unfold gap; decide +kernel
theorem gap10 : gap 10 := by unfold gap; decide +kernel
theorem gap18 : gap 18 := by unfold gap; decide +kernel
theorem gap26 : gap 26 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed3

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap03 : gap 3 := by unfold gap; decide +kernel
theorem gap11 : gap 11 := by unfold gap; decide +kernel
theorem gap19 : gap 19 := by unfold gap; decide +kernel
theorem gap27 : gap 27 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed4

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap04 : gap 4 := by unfold gap; decide +kernel
theorem gap12 : gap 12 := by unfold gap; decide +kernel
theorem gap20 : gap 20 := by unfold gap; decide +kernel
theorem gap28 : gap 28 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed5

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap05 : gap 5 := by unfold gap; decide +kernel
theorem gap13 : gap 13 := by unfold gap; decide +kernel
theorem gap21 : gap 21 := by unfold gap; decide +kernel
theorem gap29 : gap 29 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed6

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap06 : gap 6 := by unfold gap; decide +kernel
theorem gap14 : gap 14 := by unfold gap; decide +kernel
theorem gap22 : gap 22 := by unfold gap; decide +kernel
theorem gap30 : gap 30 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed7

namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem gap07 : gap 7 := by unfold gap; decide +kernel
theorem gap15 : gap 15 := by unfold gap; decide +kernel
theorem gap23 : gap 23 := by unfold gap; decide +kernel
theorem gap31 : gap 31 := by unfold gap; decide +kernel

end Dicyclic.Mixed

end
section -- Mixed

namespace Dicyclic.Mixed

theorem verified (d : Nat) (h : d ≤ 32) : gap d := by
  by_cases h0 : d = 0
  · subst d; exact gap00
  by_cases h1 : d = 1
  · subst d; exact gap01
  by_cases h2 : d = 2
  · subst d; exact gap02
  by_cases h3 : d = 3
  · subst d; exact gap03
  by_cases h4 : d = 4
  · subst d; exact gap04
  by_cases h5 : d = 5
  · subst d; exact gap05
  by_cases h6 : d = 6
  · subst d; exact gap06
  by_cases h7 : d = 7
  · subst d; exact gap07
  by_cases h8 : d = 8
  · subst d; exact gap08
  by_cases h9 : d = 9
  · subst d; exact gap09
  by_cases h10 : d = 10
  · subst d; exact gap10
  by_cases h11 : d = 11
  · subst d; exact gap11
  by_cases h12 : d = 12
  · subst d; exact gap12
  by_cases h13 : d = 13
  · subst d; exact gap13
  by_cases h14 : d = 14
  · subst d; exact gap14
  by_cases h15 : d = 15
  · subst d; exact gap15
  by_cases h16 : d = 16
  · subst d; exact gap16
  by_cases h17 : d = 17
  · subst d; exact gap17
  by_cases h18 : d = 18
  · subst d; exact gap18
  by_cases h19 : d = 19
  · subst d; exact gap19
  by_cases h20 : d = 20
  · subst d; exact gap20
  by_cases h21 : d = 21
  · subst d; exact gap21
  by_cases h22 : d = 22
  · subst d; exact gap22
  by_cases h23 : d = 23
  · subst d; exact gap23
  by_cases h24 : d = 24
  · subst d; exact gap24
  by_cases h25 : d = 25
  · subst d; exact gap25
  by_cases h26 : d = 26
  · subst d; exact gap26
  by_cases h27 : d = 27
  · subst d; exact gap27
  by_cases h28 : d = 28
  · subst d; exact gap28
  by_cases h29 : d = 29
  · subst d; exact gap29
  by_cases h30 : d = 30
  · subst d; exact gap30
  by_cases h31 : d = 31
  · subst d; exact gap31
  by_cases h32 : d = 32
  · subst d; exact gap32
  omega

/-- Exact loss comparison with delta = (1-2^-20)^(-2)-1+2^-50. -/
theorem margin : 2 * ( (2^40 - (2^20-1)^2)*2^50 + (2^20-1)^2 ) * 10^6 <
    7 * (2^20-1)^2 * 2^50 := by decide +kernel

end Dicyclic.Mixed

end
section -- Consequences

namespace Dicyclic

theorem even_separated (d : Nat) :
    ∃ x : Rat, (∀ y, (Tails.odd d).meanCut y → y < x) ∧
      (Tails.even d).meanCut (x + 1/100000) :=
  Tails.all_even Mixed.verified d

open Growth

theorem three_limits {obs : Nat → Nat → Rat} (h : Rate obs) :
    (∀ v, Regular v → (Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j))) ∧
    (∀ j, j ≤ 2 → Regular (code j) ∧ Cluster obs (code j)) ∧
    (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Same (code i) (code j)) ∧
    (∀ L, code 1 L * code 1 L = code 0 L * code 2 L) :=
  exactly_three Mixed.verified h

end Dicyclic

end
