import Frame
import Mathlib.Order.Monotone.Union

/- A direct proof of the disk-strip perimeter bound.  We compare each
   change in tangent projection with an explicit primitive of the support
   of the disk cut by the strip, then telescope. No regularity of a
   polygonal boundary, or positivity of individual turns, is needed. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

private lemma strip_ends {x d v : ℝ} {z : ℂ} (hd : 0 < d) (hd' : d < π)
    (hz : ‖z‖ ≤ 1) (h : -cos d ≤ Y x z) (hv : 0 ≤ v) (hv' : v ≤ d) :
    -cos (d-v) ≤ Y (x+v) z ∧ -cos (d-v) ≤ Y (x-v) z := by
  have h1 := sin_pos_of_pos_of_lt_pi hd hd'
  have h2 := sin_nonneg_of_nonneg_of_le_pi hv (by linarith)
  have h3 := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hv') (by linarith)
  have h4 := mul_nonneg (show 0 ≤ Y x z + cos d by linarith) h3
  have aux (r : ℝ) := mul_nonneg
    (show 0 ≤ Y r z + 1 by linarith [(abs_le.mp ((Y_bound r z).trans hz)).1]) h2
  constructor
  · have h5 := aux (x+d)
    apply (mul_le_mul_iff_right₀ h1).mp
    rw [Y_inc] at h5 ⊢
    rw [sin_sub] at h4
    rw [cos_sub]
    linear_combination h4 + h5 - sin v*(sin_sq_add_cos_sq d)
  · have h5 := aux (x-d)
    apply (mul_le_mul_iff_right₀ h1).mp
    rw [sub_eq_add_neg x,Y_inc,cos_neg,sin_neg] at h5 ⊢
    rw [sin_sub] at h4
    rw [cos_sub]
    linear_combination h4 + h5 - sin v*(sin_sq_add_cos_sq d)

private lemma piece {f g : ℝ → ℝ} {a b : ℝ} (h : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t ∈ Set.Icc a b, 0 ≤ g t) : MonotoneOn f (Set.Icc a b) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
    (fun t _ => (h t).continuousAt.continuousWithinAt)
    (fun t _ => (h t).hasDerivWithinAt) (fun _ ht => hg _ (interior_subset ht))

def stripPrimitive (d v : ℝ) : ℝ :=
  if v ≤ d then sin d - sin (d-v)
  else if v ≤ π-d then sin d + (v-d)
  else sin d + (π-2*d) + sin (v-(π-d))

theorem strip_mono {x d : ℝ} {z : ℂ} (hd : 0 < d) (hd' : 2*d < π)
    (hz : ‖z‖ ≤ 1) (h : |Y x z| ≤ cos d) :
    MonotoneOn (fun v => stripPrimitive d v + X (x+v) z) (Set.Icc 0 π) := by
  let F (v : ℝ) := stripPrimitive d v + X (x+v) z
  have l : d ≤ π-d := by linarith
  have u : π-d ≤ π := by linarith
  have h₀ : MonotoneOn F (Set.Icc 0 d) := by
    have deriv (v : ℝ) : HasDerivAt (fun t => sin d-sin (d-t)+X (x+t) z)
        (cos (d-v)+Y (x+v) z) v := by
      simpa only [mul_neg,mul_one,neg_neg] using!
        ((((hasDerivAt_id' v).const_sub d).sin.const_sub (sin d)).add (deriv_X x v z))
    have g := piece (a:=0) (b:=d) deriv (fun v hv =>
      by linarith [(strip_ends hd (by linarith) hz (abs_le.mp h).1 hv.1 hv.2).1])
    exact g.congr (fun v hv => by simp [F,stripPrimitive,hv.2])
  have h₁ : MonotoneOn F (Set.Icc d (π-d)) := by
    have deriv (v : ℝ) : HasDerivAt (fun t => sin d+(t-d)+X (x+t) z)
        (1+Y (x+v) z) v :=
      (((hasDerivAt_id' v).sub_const d).const_add (sin d)).add (deriv_X x v z)
    have g := piece (a:=d) (b:=π-d) deriv (fun v _ => by
      linarith [(abs_le.mp ((Y_bound (x+v) z).trans hz)).1])
    apply g.congr
    intro v hv
    rcases hv.1.eq_or_lt with rfl|hh
    · simp [F,stripPrimitive]
    · simp [F,stripPrimitive,not_le.mpr hh,hv.2]
  have h₂ : MonotoneOn F (Set.Icc (π-d) π) := by
    have deriv (v : ℝ) : HasDerivAt (fun t => sin d+(π-2*d)+sin (t-(π-d))+X (x+t) z)
        (cos (v-(π-d))+Y (x+v) z) v := by
      simpa only [mul_one] using! ((((hasDerivAt_id' v).sub_const (π-d)).sin.const_add
        (sin d+(π-2*d))).add (deriv_X x v z))
    have g := piece (a:=π-d) (b:=π) deriv (fun v hv => by
      have hx : -cos d ≤ Y (x+π) z := by rw [Y_flip]; linarith [(abs_le.mp h).2]
      have hh := (strip_ends hd (by linarith) hz hx (sub_nonneg.mpr hv.2)
        (show π-v ≤ d by linarith [hv.1])).2
      rw [show x+π-(π-v)=x+v by ring,show d-(π-v)=v-(π-d) by ring] at hh
      linarith)
    apply g.congr
    intro v hv
    have hv' : ¬ v ≤ d := by linarith [hv.1]
    simp only [F,stripPrimitive,hv',ite_false]
    split
    · have eq : v=π-d := by linarith [hv.1]
      rw [eq,sub_self,sin_zero]; ring
    · rfl
  rw [← Set.Icc_union_Icc_eq_Icc (show 0 ≤ π-d by linarith) u,
      ← Set.Icc_union_Icc_eq_Icc hd.le l]
  exact ((h₀.union_right h₁ (isGreatest_Icc hd.le) (isLeast_Icc l))).union_right h₂
    (by rw [Set.Icc_union_Icc_eq_Icc hd.le l]; exact isGreatest_Icc (by linarith))
    (isLeast_Icc u)

/-- Tangent directions and endpoints of a centrally symmetric half-boundary.
    Neither strict turns nor an assumption of extreme vertices occurs here. -/
structure Tangent (b : ℤ → ℝ) (q : ℤ → ℂ) : Prop where
  ordered : Monotone b
  turn : ∀ i, b (i+16) = b i+π
  anti : ∀ i, q (i+16) = -q i
  step : ∀ i, q (i+1)-q i = (side:ℂ)*unit (b i)
  disk : ∀ i, ‖q i‖ ≤ 1

variable {b : ℤ → ℝ} {q : ℤ → ℂ}

lemma Tangent.project (H : Tangent b q) (k : ℤ) :
    MonotoneOn (fun j => Y (b k) (q j)) (Set.Icc k (k+16)) := by
  intro i hi j hj hij
  have aux (n : ℕ) (hn : i+(n:ℤ) ≤ k+16) : Y (b k) (q i) ≤ Y (b k) (q (i+n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc] at hn ⊢
      apply (ih (by omega)).trans
      rw [← sub_nonneg,← Y_sub,H.step,Y_scale,Y_unit]
      have hi' := hi.1
      have h₁ := H.ordered (show k ≤ i+(n:ℤ) by omega)
      have h₂ := H.ordered (show i+(n:ℤ) ≤ k+16 by omega)
      rw [H.turn] at h₂
      exact mul_nonneg (by linarith [side_pos])
        (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  have h := aux (j-i).toNat (by have := hj.2; omega)
  rwa [show i+((j-i).toNat:ℤ)=j by omega] at h

lemma Tangent.strip (H : Tangent b q) (k j : ℤ)
    (hl : k ≤ j) (hu : j ≤ k+16) : |Y (b k) (q j)| ≤ -Y (b k) (q k) := by
  have h₁ : Y (b k) (q k) ≤ Y (b k) (q j) := H.project k ⟨le_rfl,by omega⟩ ⟨hl,hu⟩ hl
  have h₂ : Y (b k) (q j) ≤ Y (b k) (q (k+16)) := H.project k ⟨hl,hu⟩ ⟨by omega,le_rfl⟩ hu
  rw [H.anti,Y_neg] at h₂
  exact abs_le.mpr ⟨by linarith,h₂⟩

theorem Tangent.strip_bound (H : Tangent b q) (k : ℤ) {d : ℝ}
    (hd : 0 < d) (hd' : 2*d < π) (hs : -Y (b k) (q k) ≤ cos d) :
    16*side ≤ π-2*(d-sin d) := by
  let L (j : ℤ) := stripPrimitive d (b j-b k) + X (b j) (q j)
  have hangle (j : ℤ) (hl : k ≤ j) (hu : j ≤ k+16) : b j-b k ∈ Set.Icc (0:ℝ) π := by
    have h := H.ordered hu
    rw [H.turn] at h
    exact ⟨sub_nonneg.mpr (H.ordered hl),by linarith⟩
  have hstep (j : ℤ) (hl : k ≤ j) (hu : j < k+16) : side ≤ L (j+1)-L j := by
    have h := strip_mono hd hd' (H.disk (j+1)) ((H.strip k (j+1) (by omega)
      (by omega)).trans hs) (hangle j hl hu.le) (hangle (j+1) (by omega) (by omega))
        (sub_le_sub (H.ordered (show j ≤ j+1 by omega)) le_rfl)
    simp only [add_sub_cancel] at h
    have he : X (b j) (q (j+1)) - X (b j) (q j) = side := by
      rw [← X_sub,H.step,X_scale,X_unit,sub_self,cos_zero,mul_one]
    unfold L
    linarith
  have hsum := sum_le_sum (s:=range 16) (fun n hn =>
    hstep (k+n) (by omega) (by have := mem_range.mp hn; omega))
  rw [sum_diff,sum_const,card_range,nsmul_eq_mul] at hsum
  norm_num only [Nat.cast_ofNat] at hsum
  unfold L at hsum
  rw [H.turn,H.anti,X_flip,X_neg,neg_neg,add_sub_cancel_left,sub_self] at hsum
  have h0 : stripPrimitive d 0 = 0 := by simp [stripPrimitive,hd.le]
  have hπ : stripPrimitive d π = π-2*(d-sin d) := by
    simp [stripPrimitive,show ¬π ≤ d by linarith,show ¬π ≤ π-d by linarith]
    ring
  linarith

theorem Tangent.support (H : Tangent b q) (k : ℤ) :
    0.963 < -Y (b k) (q k) := by
  by_contra! h
  have hcos : (0.963:ℝ) ≤ cos 0.27 := by
    linarith [one_sub_sq_div_two_le_cos (x:=0.27)]
  have hm := H.strip_bound k (by norm_num) (by linarith [pi_gt_three]) (h.trans hcos)
  have hs := abs_sin_sub_sum_range_le (by norm_num : |(0.27:ℝ)| ≤ 1) 3
  norm_num [sum_range_succ,abs_le] at hs
  linarith [side_pos,pi_lt_d6]

theorem Tangent.radius (H : Tangent b q) (k : ℤ) : 0.963 < ‖q k‖ :=
  (H.support k).trans_le ((neg_le_abs _).trans (Y_bound _ _))

#print axioms Tangent.strip_bound
#print axioms Tangent.support
end
end A16
