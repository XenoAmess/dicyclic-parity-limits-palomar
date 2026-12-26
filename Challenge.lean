module

public import Std

@[expose] public section
section -- Bounds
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
def weight (s e j a : Nat) : Nat := 2^(112 + tri a - exponent s e j a) * (odd 14 / odd a)
def mass (s e p l : Nat) : Nat := sigma (p+1) fun j => if j ≤ 14 ∧ p-j ≤ 14 then sigma (l+1) fun a => if a ≤ j ∧ l-a ≤ p-j then weight s e j a * weight s e (p-j) (l-a) else 0 else 0
def summand (s e p l t : Nat) (top : Bool) : Nat :=
  let h := t + (p - (14+s+e))
  let k := t + (14+s+e-p)
  let r := k+l
  let c := h+e
  let q := 2^(r*c)
  let b := if top then q + (2^k-1)*hit r c else 2^k*q
  (odd 23 / odd h) * (odd 23 / odd k) * b * 2^(1500 + tri h + tri k - (h*k+k+r*c))
def subtotal (s e p : Nat) (top : Bool) : Nat := sigma (p+1) fun l => mass s e p l * sigma 8 (fun t => summand s e p l t top)
def truncated (s e : Nat) (top : Bool) := sigma 29 (fun p => subtotal s e p top)
def tail := 512 * (432 * (scale / 2^56) + 81 * (scale / 2^64))
def bracket (s e target : Nat) : Prop := target * (truncated s e false + tail) < truncated s e true * 10^12 ∧ (truncated s e true + tail) * 10^12 < (target+1) * truncated s e false
private def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => allBelow n f && f n
def signed (s e j a : Nat) : Int :=
  let y := (j:Int)-7
  let x := y-a
  x*(x+1-s) + y*(y+1-e-s)
def window (target a b : Nat) := target * b < a * 10^12 ∧ a * 10^12 < (target+1) * b
end Dicyclic.Bounds
end
section -- MixedBase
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
def block (s d p v : Nat) : Nat := sigma (p+1) fun i => if i ≤ 12 ∧ p-i ≤ 12 then sigma (v+1) fun j => if j ≤ 12 ∧ v-j ≤ 12 ∧ i ≤ d+j ∧ p-i ≤ d+(v-j) then wt s d i j * wt s d (p-i) (v-j) else 0 else 0
def term (s d p v t : Nat) (top : Bool) : Nat :=
  let h := t + (v - (12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  let a := (odd 19 / odd h) * (odd 19 / odd k)
  if top then
    a * (2^(r*c)+(2^k-1)*hit r c) * 2^(power d+tri h+tri k-(h*k+k+r*c))
  else a * 2^(power d+tri h+tri k-h*k)
def series (s d : Nat) (top : Bool) := sigma 25 fun p => sigma 25 fun v => block s d p v * sigma 7 (fun t => term s d p v t top)
def errorD (d : Nat) := 512 * (432 * (scaleD d / 2^42) + 81 * (scaleD d / 2^49))
def gap (d : Nat) : Prop :=
  let a := series 0 d true
  let b := series 0 d false + errorD d
  let c := series 1 d true + errorD d
  let f := series 1 d false
  10^6 * (c*b) + 17 * (b*f) < 10^6 * (a*f)
end Dicyclic.Mixed
end
section -- MixedScale
namespace Dicyclic.Mixed
open Dicyclic.Bounds
end Dicyclic.Mixed
end
section -- Tails
namespace Dicyclic.Tails
set_option maxHeartbeats 600000
def q (n : Nat) : Rat := (1/2 : Rat)^n
theorem q_pos (n : Nat) : 0 < q n := by sorry
def P : Nat → Rat
  | 0 => 1
  | n+1 => P n * (1 - q (n+1))
theorem P_pos (a : Nat) : 0 < P a := by sorry
def recip (a : Nat) := (P a)⁻¹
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
def probability : Nat → Nat → Rat
  | 0, _ => 0
  | _+1, 0 => 0
  | r+1, c+1 => q (r+1) * (probability (r+1) c + 1) + (1 - q r) * probability r c
termination_by structural _ c => c
def factor (k r c : Nat) := q k + (1 - q k) * probability r c
def eps := q 50
def slack := 1 - q 20
variable {α : Type}
abbrev Kernel := Int → Int → Int → Int → Nat → Rat
def box (n : Nat) (f : Kernel) := sum (signed n) fun i => sum (signed n) fun j => sum (signed n) fun u => sum (signed n) fun v => sum (unsigned n) fun b => f i j u v b
def major (a c : Int) : Kernel := fun i j u v b => 256 * (gauss a i * (gauss c j * (gauss a u * (gauss c v * square b))))
def tail (L : Nat) := 512 * (432*q (L*(L+1)) + 81*q ((L+1)*(L+1)))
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
def F (i j u v : Int) (b : Nat) := factor (p.k j v b) (p.rows i j u v b) (p.cols j v b)
def bare (i j u v : Int) (b : Nat) := gauss p.A i * (gauss p.C j * (gauss p.A u * (gauss p.C v * (q (p.h j v b * p.k j v b) * (recip (p.h j v b) * recip (p.k j v b))))))
def mass (i j u v : Int) (b : Nat) := if p.ok i j ∧ p.ok u v then p.bare i j u v b * (recip (p.gap i j) * recip (p.gap u v)) else 0
def kernel (top : Bool) : Kernel := fun i j u v b => if top then p.mass i j u v b * p.F i j u v b else p.mass i j u v b
def partialSum (top : Bool) (n : Nat) := box n (p.kernel top)
end Params
namespace Params
variable (p : Params)
def meanCut (x : Rat) : Prop := ∃ n : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, p.partialSum false j ≤ b) ∧ x * b < p.partialSum true n
def lower (L : Nat) := p.partialSum true L / (p.partialSum false L + tail L)
def upper (L : Nat) := (p.partialSum true L + tail L) / p.partialSum false L
end Params
def rho := (slack*slack)⁻¹
def loss := rho - 1 + eps
structure Shift (a b a' b' : Rat) : Prop where
  bd : b ≤ b'
  bu : b' ≤ rho * b
  ad : a - eps * b ≤ a'
  au : a' - eps * b' ≤ rho * a
def centered (s d : Nat) (hs : s ≤ 1) : Params := ⟨s,0,d,hs,Nat.zero_le _⟩
def even (d : Nat) := centered 0 d (by decide)
def odd (d : Nat) := centered 1 d (by decide)
open Dicyclic.Bounds
open Dicyclic.Bounds Dicyclic.Mixed
def cell (s d p v t : Nat) (top : Bool) : Rat :=
  let h := t + (v-(12+s))
  let k := t + (12+s-v)
  let c := h+2*d
  let r := c+12+s-p
  q (h*k) * (recip h * recip k) * (if top then factor k r c else 1)
def offset (i : Nat) := (i : Int) - 6
def flag (s d i j : Nat) : Rat := gauss (1-(s : Int)) (offset i) * gauss (1-(s : Int)) (offset j) * recip (d+j-i)
open Dicyclic.Bounds
def R (n : Nat) (f : Nat → Rat) := sum (List.range n) f
def pair (p : Nat) (f : Nat → Nat → Rat) := R (p+1) (fun i => if i ≤ 12 ∧ p-i ≤ 12 then f i (p-i) else 0)
open Dicyclic.Mixed
def admissible (d i j u w : Nat) := i ≤ d+j ∧ u ≤ d+w
instance (d i j u w : Nat) : Decidable (admissible d i j u w) := by
  unfold admissible; infer_instance
def unitCell (s d p v i j u w : Nat) (top : Bool) := if admissible d i j u w then flag s d i j * flag s d u w * R 7 (fun b => cell s d p v b top) else 0
open Dicyclic.Mixed Dicyclic.Bounds
open Dicyclic.Mixed
end Dicyclic.Tails
end
section -- Variation
namespace Dicyclic.Variation
set_option maxHeartbeats 600000
open Dicyclic.Tails
def Close (a b e : Rat) := a ≤ b+e ∧ b ≤ a+e
def ratio (i j : Nat) := P i * recip j
def D (i j u v : Int) (t : Nat) := 2 + 2*i.natAbs + 2*j.natAbs + 2*u.natAbs + 2*v.natAbs + t
def z (n d : Nat) := q (n/2) / q d
def m (p : Params) := 2*p.d + p.e
def r (p : Params) (n : Nat) := n + m p
def B (p : Params) (n : Nat) (i : Int) : Int := ((r p n / 2 : Nat) : Int) + i
def C (p : Params) (n : Nat) (j : Int) : Int := ((r p n / 2 : Nat) : Int) + p.d + j
def valid (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := 0 ≤ B p n i ∧ 0 ≤ B p n u ∧ (m p : Int) + p.h j v t ≤ C p n j ∧ (m p : Int) + p.h j v t ≤ C p n v ∧ C p n j ≤ r p n ∧ C p n v ≤ r p n
instance (p : Params) (n : Nat) (i j u v : Int) (t : Nat) :
    Decidable (valid p n i j u v t) := by unfold valid; infer_instance
def residual (p : Params) (n : Nat) (j v : Int) (t : Nat) := (C p n j - m p - p.h j v t).toNat
def correction (p : Params) (n : Nat) (i j u v : Int) (t : Nat) := ratio n (B p n i).toNat * (ratio n (B p n u).toNat * (ratio (C p n j).toNat (residual p n j v t) * ratio (C p n v).toNat (residual p n v j t)))
def G (i : Int) := q i.natAbs
def geometric : Kernel := fun i j u v t => G i * (G j * (G u * (G v * q t)))
def finiteWeight (p : Params) (n : Nat) : Kernel := fun i j u v t => if valid p n i j u v t then p.mass i j u v t * correction p n i j u v t else 0
def Test (g : Kernel) := ∀ i j u v t, 0 ≤ g i j u v t ∧ g i j u v t ≤ 1
def Coupled (p : Params) (n : Nat) (g f : Kernel) : Prop := ∀ i j u v t, valid p n i j u v t → p.ok i j → p.ok u v → Close (g i j u v t) (f i j u v t) (q (B p n i).toNat + q (B p n u).toNat)
def weightTest (w g : Kernel) : Kernel := fun i j u v t => w i j u v t * g i j u v t
def pointBound (n : Nat) := 134217728 * 342 * q (n/2)
def summed (n : Nat) := pointBound n * 162
def one : Kernel := fun _ _ _ _ _ => 1
def mask (R : Nat) (f : Kernel) : Kernel := fun i j u v t => if i.natAbs ≤ R then if j.natAbs ≤ R then if u.natAbs ≤ R then if v.natAbs ≤ R then if t ≤ R then f i j u v t else 0 else 0 else 0 else 0 else 0
def finiteMean (p : Params) (n : Nat) (g : Kernel) := box (r p n) (weightTest (finiteWeight p n) g) / box (r p n) (finiteWeight p n)
def limitCut (p : Params) (f : Kernel) (y : Rat) := ∃ L : Nat, ∃ b : Rat, 0 < b ∧ (∀ j, box j p.mass ≤ b) ∧ y*b < box L (weightTest p.mass f)
def Within (cut : Rat → Prop) (x e : Rat) := (∀ y, cut y → y < x + e) ∧ (∀ y, y < x-e → cut y)
def flagFactor (n b c a : Nat) := P n * P c * recip a * recip (n-a) * recip b
def interFactor (n a a' h : Nat) := P a * P (n-a) * P a' * P (n-a') * recip (a-h) * recip (a'-h) * recip n
def a (p : Params) (n : Nat) (j : Int) := (C p n j - m p).toNat
def piTerm (d t : Nat) := q (t*(t+d)) * (recip t * recip (t+d))
def piSum (d L : Nat) := sum (unsigned L) (piTerm d)
end Dicyclic.Variation
end
section -- Rectangular
namespace Dicyclic.Rectangular
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation
def U (r c : Nat) := q r + (1-q r)*probability r c
def W (d L : Nat) := sum (unsigned L) (fun t => piTerm d t * q t)
def posD (d L : Nat) := P L * W d L
def negD (d L : Nat) := q d * posD d L
def target (x : Int) (L : Nat) := q (-x).toNat * posD x.natAbs L
end Dicyclic.Rectangular
end
section -- Growth
namespace Dicyclic.Growth
set_option maxHeartbeats 600000
open Dicyclic.Tails Dicyclic.Variation Dicyclic.Rectangular
def atom (s : Nat) (i : Int) := gauss (1-(s:Int)) i
def x (s : Nat) (i u : Int) := i+u-s
def integrand (y : Int) (t : Nat) (top : Bool) := piTerm y.natAbs t * (if top then 1-q (t+(-y).toNat) else 1)
def inner (y : Int) (L : Nat) (top : Bool) := sum (unsigned L) fun t => integrand y t top
def part (s L : Nat) (top : Bool) := sum (signed L) fun i => sum (signed L) fun u => atom s i * (atom s u * inner (x s i u) L top)
def center (s L : Nat) := part s L true / part s L false
theorem atom_nn (s : Nat) (i : Int) : 0 ≤ atom s i := by sorry
theorem int_unit (y : Int) (t : Nat) (top : Bool) : 0 ≤ integrand y t top ∧ integrand y t top ≤ piTerm y.natAbs t := by sorry
theorem inner_nn (y : Int) (L : Nat) (top : Bool) : 0 ≤ inner y L top := by sorry
theorem inner_den (y : Int) (L : Nat) : inner y L false = piSum y.natAbs L := by sorry
theorem inner_num (y : Int) (L : Nat) : P L * inner y L true = P L * piSum y.natAbs L - target y L := by sorry
theorem inner_upper (y : Int) (L : Nat) : inner y L true ≤ inner y L false := by sorry
theorem part_nn (s L : Nat) (top : Bool) : 0 ≤ part s L top := by sorry
theorem part_upper (s L : Nat) : part s L true ≤ part s L false := by sorry
theorem part_mono (s : Nat) (top : Bool) {L J : Nat} (h : L ≤ J) : part s L top ≤ part s J top := by sorry
theorem part_ge (s L : Nat) : 1 ≤ part s L false := by sorry
theorem part_pos (s L : Nat) : 0 < part s L false := by sorry
theorem center_unit (s L : Nat) : 0 ≤ center s L ∧ center s L ≤ 1 := by sorry
theorem center_mul (s L : Nat) : center s L * part s L false = part s L true := by sorry
def upar (p : Params) := p.s + p.e
def base (p : Params) : Kernel := fun i j u v t => atom p.s i * (atom p.s u * (atom (upar p) j * (atom (upar p) v * piTerm (x (upar p) j v).natAbs t)))
def reference (p : Params) (L : Nat) (top : Bool) : Kernel := fun i j u v t => base p i j u v t * (P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1))
def actual (p : Params) (top : Bool) : Kernel := fun i j u v t => p.mass i j u v t * (if top then 1-p.F i j u v t else 1)
theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) : sum xs (fun i => sum ys (fun j => f i j)) = sum ys (fun j => sum xs (fun i => f i j)) := by sorry
theorem x_upper (p : Params) (j v : Int) : x (upar p) j v = j+v-p.s-p.e := by sorry
theorem base_nn (p : Params) (i j u v : Int) (t : Nat) : 0 ≤ base p i j u v t := by sorry
theorem base_dom (p : Params) (i j u v : Int) (t : Nat) : base p i j u v t ≤ major p.A p.C i j u v t := by sorry
theorem reference_product (p : Params) (L : Nat) (top : Bool) : box L (reference p L top) = P L * (part p.s L top * part (upar p) L top) := by sorry
theorem base_tilted (p : Params) (i j u v : Int) (t : Nat) : base p i j u v t ≤ 134217728 * q (D i j u v t) * geometric i j u v t := by sorry
def err (p : Params) (L t : Nat) := z (2*p.d) t + q L
def joint (p : Params) (L : Nat) (i j u v : Int) := if p.ok i j ∧ p.ok u v then ratio L (p.gap i j) * ratio L (p.gap u v) else 0
theorem err_nn (p : Params) (L t : Nat) : 0 ≤ err p L t := by sorry
theorem joint_est (p : Params) (L : Nat) (i j u v : Int) (t : Nat) : Close (joint p L i j u v) 1 (20*err p L (D i j u v t)) := by sorry
theorem actual_joint (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) : (P L*P L)*actual p top i j u v t = base p i j u v t * (joint p L i j u v * (if top then 1-p.F i j u v t else 1)) := by sorry
theorem actual_close (p : Params) (L : Nat) (i j u v : Int) (t : Nat) (hi : p.ok i j) (hu : p.ok u v) : Close (1-p.F i j u v t) (P L * inner (x p.s i u) L true * (1-q (p.k j v t))) (132 * err p L (D i j u v t)) := by sorry
theorem ref_unit (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) : 0 ≤ P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ∧ P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1) ≤ 33 := by sorry
theorem discrepancy (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) :
    let a := if top then 1-p.F i j u v t else 1
    let b := P L * inner (x p.s i u) L top * (if top then 1-q (p.k j v t) else 1)
    Close (joint p L i j u v * a) b (152 * err p L (D i j u v t)) := by sorry
def localError (p : Params) (L : Nat) := 134217728 * 152 * (q p.d + q L)
def boxError (p : Params) (L : Nat) := localError p L * 162
theorem point_est (p : Params) (L : Nat) (top : Bool) (i j u v : Int) (t : Nat) : Close ((P L * P L) * actual p top i j u v t) (reference p L top i j u v t) (localError p L * geometric i j u v t) := by sorry
theorem boxes (p : Params) (L : Nat) (top : Bool) : Close ((P L * P L) * box L (actual p top)) (P L * (part p.s L top * part (upar p) L top)) (boxError p L) := by sorry
def approx (p : Params) (L : Nat) := center p.s L * center (upar p) L
theorem approx_unit (p : Params) (L : Nat) : 0 ≤ approx p L ∧ approx p L ≤ 1 := by sorry
theorem failure_box (p : Params) (L : Nat) : Close (p.partialSum false L - p.partialSum true L) (approx p L * p.partialSum false L) (32*boxError p L) := by sorry
theorem failure_transfer {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) : Close (1-finiteMean p n g) (approx p L) (2*summed n + 32*boxError p L) := by sorry
theorem joint_rate {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n) (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) : Close (1-finiteMean p n g) (approx p L) (300000000000000 * (q (n/2)+q p.d)) := by sorry
def embed (s : Nat) (top : Bool) : Kernel := fun i j u v t => if j = 0 then if v = 0 then atom s i * (atom s u * integrand (x s i u) t top) else 0 else 0
theorem embed_part (s L : Nat) (top : Bool) : box L (embed s top) = part s L top := by sorry
theorem embed_dom (s : Nat) (top : Bool) (i j u v : Int) (t : Nat) : embed s top i j u v t ≤ major (1-(s:Int)) 0 i j u v t := by sorry
theorem part_tail {s : Nat} (hs : s ≤ 2) (top : Bool) {L J : Nat} (h : L ≤ J) : part s J top ≤ part s L top + tail L := by sorry
theorem center_close {s : Nat} (hs : s ≤ 2) {L J : Nat} (h : L ≤ J) : Close (center s J) (center s L) (tail L) := by sorry
theorem translate (L : Nat) (f : Int → Rat) : (sum (signed L) fun i => f (i-1)) + f L = sum (signed L) f + f (-(L:Int)-1) := by sorry
theorem shift_right (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) : (sum (signed L) fun i => f (i-1)) ≤ sum (signed (L+1)) f := by sorry
theorem shift_left (L : Nat) (f : Int → Rat) (hn : ∀ i, 0 ≤ f i) : sum (signed L) f ≤ (sum (signed (L+1)) fun i => f (i-1)) := by sorry
def row (s L : Nat) (top : Bool) (i u : Int) := atom s i * (atom s u * inner (x s i u) L top)
theorem row_nn (s L : Nat) (top : Bool) (i u : Int) : 0 ≤ row s L top i u := by sorry
theorem row_mono (s L : Nat) (top : Bool) (i u : Int) : row s L top i u ≤ row s (L+1) top i u := by sorry
theorem row_translate (L : Nat) (top : Bool) (i u : Int) : row 2 L top i u = row 0 L top (i-1) (u-1) := by sorry
theorem shift_part (L : Nat) (top : Bool) : part 2 L top ≤ part 0 (L+1) top ∧ part 0 L top ≤ part 2 (L+1) top := by sorry
theorem shift_center (L : Nat) : Close (center 2 L) (center 0 L) (2*tail L) := by sorry
theorem tail_geom (L : Nat) : tail L ≤ 262656*q L := by sorry
theorem part_max (s L : Nat) (hs : s ≤ 2) : part s L false ≤ 300000 := by sorry
theorem deficit (s L : Nat) (hs : s ≤ 2) : 1/4 ≤ part s L false - part s L true := by sorry
theorem interior (s L : Nat) (hs : s ≤ 2) (hL : 1 ≤ L) : 1/1200000 ≤ center s L ∧ center s L ≤ 1 - 1/1200000 := by sorry
theorem lower_le {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z) (L : Nat) : p.lower L ≤ z := by sorry
theorem cut_unit {p : Params} {z : Rat} (h : p.meanCut z) : z < 1 := by sorry
theorem approx_above {p : Params} {z : Rat} (h : ∀ y, p.meanCut y → y < z) (hz : z ≤ 1) (L : Nat) : 1-z ≤ approx p L + (32*boxError p L + tail L) := by sorry
theorem approx_below {p : Params} {z : Rat} (h : p.meanCut z) (L : Nat) : approx p L ≤ 1-z + (32*boxError p L + tail L) := by sorry
theorem squares (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) (L : Nat) : center 0 L * center 0 L + 1/100000 ≤ center 1 L * center 1 L + 500000000000000 * q L := by sorry
def code (j L : Nat) := if j = 0 then center 0 L * center 0 L else if j = 1 then center 0 L * center 1 L else center 1 L * center 1 L
def branch (n m : Nat) := n%2 + (n+m)%2
theorem branch_le (n m : Nat) : branch n m ≤ 2 := by sorry
theorem geometric_mean (L : Nat) : code 1 L * code 1 L = code 0 L * code 2 L := by sorry
theorem separation (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) : center 0 L + 1/400000 ≤ center 1 L := by sorry
theorem ordered (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {L : Nat} (hL : 100 ≤ L) : code 0 L + 1/480000000000 ≤ code 1 L ∧ code 1 L + 1/480000000000 ≤ code 2 L := by sorry
theorem product_close {a b c d e : Rat} (ha : 0 ≤ a ∧ a ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (h : Close a b e) (g : Close c d e) : Close (a*c) (b*d) (2*e) := by sorry
theorem code_close (j : Nat) {L J : Nat} (h : L ≤ J) : Close (code j J) (code j L) (2*tail L) := by sorry
theorem shift_equiv (p : Params) (L : Nat) : Close (approx p L) (code (p.s + (upar p)%2) L) (2*tail L) := by sorry
theorem two_parameter {p : Params} {n L : Nat} {g : Kernel} (hn : 2 ≤ n) (hs : (r p n)%2 = p.s) (hg : Test g) (hgf : Coupled p n g p.F) (hl : r p n ≤ L) : Close (1-finiteMean p n g) (code (branch n (m p)) L) (400000000000000 * (q (n/2)+q (m p/2))) := by sorry
def Rate (obs : Nat → Nat → Rat) := ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L → Close (obs n m) (code (branch n m) L) (K * (q (n/2) + q (m/2)))
def Observation (obs : Nat → Nat → Rat) (K : Rat) := ∀ n m' : Nat, 2 ≤ n → ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧ Close (obs n m') (1-finiteMean p n g) (K*q (n/2))
theorem rate {obs : Nat → Nat → Rat} {K : Rat} (hK : 0 ≤ K) (h : Observation obs K) : Rate obs := by sorry
theorem external_rate {obs : Nat → Nat → Rat} (h : ∀ n m' : Nat, 2 ≤ n → ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧ obs n m' = 1-finiteMean p n g) : Rate obs := by sorry
theorem outside_error {n : Nat} {o f : Rat} (h : o ≤ f) (he : (2:Rat)^(n/2) * (f-o) ≤ 512) : Close (1-f) (1-o) (512*q (n/2)) := by sorry
theorem all_rate {sd : Nat → Nat → Rat} (h : ∀ n m' : Nat, 2 ≤ n → ∃ (p : Params) (g : Kernel), m p = m' ∧ (r p n)%2 = p.s ∧ Test g ∧ Coupled p n g p.F ∧ finiteMean p n g ≤ sd n m' ∧ (2:Rat)^(n/2) * (sd n m' - finiteMean p n g) ≤ 512) : Rate (fun n m' => 1-sd n m') := by sorry
def Regular (v : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ i j, N ≤ i → N ≤ j → Close (v i) (v j) ε
def Same (v w : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∃ N : Nat, ∀ L, N ≤ L → Close (v L) (w L) ε
def Cluster (obs : Nat → Nat → Rat) (v : Nat → Rat) := ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ n m L, N ≤ n ∧ N ≤ m ∧ N ≤ L ∧ Close (obs n m) (v L) ε
theorem center_regular (s : Nat) (hs : s ≤ 2) : Regular (center s) := by sorry
theorem code_regular (j : Nat) : Regular (code j) := by sorry
theorem near {obs : Nat → Nat → Rat} (h : Rate obs) (ε : Rat) (he : 0 < ε) : ∃ N, ∀ n m L, N ≤ n → N ≤ m → n+m ≤ L → Close (obs n m) (code (branch n m) L) ε := by sorry
def Often (v : Nat → Rat) (j : Nat) := ∀ ε : Rat, 0 < ε → ∀ N : Nat, ∃ L, N ≤ L ∧ Close (v L) (code j L) ε
theorem pick {obs : Nat → Nat → Rat} {v : Nat → Rat} (h : Rate obs) (hv : Regular v) (hc : Cluster obs v) : ∃ j, j ≤ 2 ∧ Often v j := by sorry
theorem often_same {v : Nat → Rat} {j : Nat} (hv : Regular v) (h : Often v j) : Same v (code j) := by sorry
theorem occurs (j N : Nat) (hj : j ≤ 2) : ∃ n m, N ≤ n ∧ N ≤ m ∧ branch n m = j := by sorry
theorem same_cluster {obs : Nat → Nat → Rat} {v : Nat → Rat} {j : Nat} (h : Rate obs) (hj : j ≤ 2) (hc : Same v (code j)) : Cluster obs v := by sorry
theorem cluster_iff {obs : Nat → Nat → Rat} {v : Nat → Rat} (h : Rate obs) (hv : Regular v) : Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j) := by sorry
theorem code_different (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {i j : Nat} (hi : i ≤ 2) (hj : j ≤ 2) (hne : i ≠ j) : ¬Same (code i) (code j) := by sorry
theorem cluster_all {obs : Nat → Nat → Rat} (h : Rate obs) (j : Nat) (hj : j ≤ 2) : Cluster obs (code j) := by sorry
theorem exactly_three (verified : ∀ d : Nat, d ≤ 32 → Mixed.gap d) {obs : Nat → Nat → Rat} (h : Rate obs) : (∀ v, Regular v → (Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j))) ∧ (∀ j, j ≤ 2 → Regular (code j) ∧ Cluster obs (code j)) ∧ (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Same (code i) (code j)) ∧ (∀ L, code 1 L * code 1 L = code 0 L * code 2 L) := by sorry
theorem parity_formula (n m L : Nat) : code (branch n m) L = center (n%2) L * center ((n+m)%2) L := by sorry
theorem rate_formula {obs : Nat → Nat → Rat} (h : Rate obs) : ∃ K : Rat, 0 < K ∧ ∀ n m L, 2 ≤ n → n+m ≤ L → Close (obs n m) (center (n%2) L * center ((n+m)%2) L) (K * (q (n/2)+q (m/2))) := by sorry
end Dicyclic.Growth
end
section -- Mixed0
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed1
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed2
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed3
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed4
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed5
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed6
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed7
namespace Dicyclic.Mixed
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
end Dicyclic.Mixed
end
section -- Mixed
namespace Dicyclic.Mixed
end Dicyclic.Mixed
end
section -- Consequences
namespace Dicyclic
theorem even_separated (d : Nat) : ∃ x : Rat, (∀ y, (Tails.odd d).meanCut y → y < x) ∧ (Tails.even d).meanCut (x + 1/100000) := by sorry
open Growth
theorem three_limits {obs : Nat → Nat → Rat} (h : Rate obs) : (∀ v, Regular v → (Cluster obs v ↔ ∃ j, j ≤ 2 ∧ Same v (code j))) ∧ (∀ j, j ≤ 2 → Regular (code j) ∧ Cluster obs (code j)) ∧ (∀ i j, i ≤ 2 → j ≤ 2 → i ≠ j → ¬Same (code i) (code j)) ∧ (∀ L, code 1 L * code 1 L = code 0 L * code 2 L) := by sorry
end Dicyclic
end
