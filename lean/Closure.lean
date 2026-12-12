import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- A finite-sum proof of the closing projection. Off-vertex indices are
   1,...,15. The last angle change used is the one between 14 and 15. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def tail (f : ℕ → ℝ → ℝ) (k : ℕ) (v : ℝ) : ℝ := ∑ i ∈ Ico k 16, f i v

lemma tail_identity (f : ℕ → ℝ → ℝ) (h : ℕ → ℝ) :
    ∑ i ∈ Ico 1 16, f i (h i) =
      tail f 1 (h 1) +
      ∑ j ∈ Ico 1 15, (tail f (j+1) (h (j+1)) - tail f (j+1) (h j)) := by
  let w (j : ℕ) := tail f j (h j)
  let g (j : ℕ) := tail f (j+1) (h (j+1)) - tail f (j+1) (h j)
  have split (i : ℕ) (hi : i ∈ Ico 1 16) :
      f i (h i) = g i - (w (i+1) - w i) := by
    have htop := (mem_Ico.mp hi).2
    have hw : w i = f i (h i) + tail f (i+1) (h i) :=
      sum_eq_sum_Ico_succ_bot htop (fun k => f k (h i))
    rw [hw]
    unfold g w
    ring
  have hlast : w 16 = 0 := by simp [w, tail]
  have hg : g 15 = 0 := by simp [g, tail]
  rw [sum_congr rfl split,sum_sub_distrib,sum_Ico_sub w (by decide),
    hlast,sum_Ico_succ_top (show 1 ≤ 15 by decide) g,hg]
  change _ = w 1 + ∑ j ∈ Ico 1 15, g j
  ring

lemma sine_tail {b ψ : ℕ → ℝ} {j : ℕ}
    (hb : ∀ i ∈ Ico 1 16, |b i| ≤ 1) (hj : j ∈ Ico 1 15)
    (hs : |∑ i ∈ Ico (j+1) 16, b i*sin (ψ i)| ≤ 0.5)
    {v : ℝ} (hv : |v| ≤ 0.000635) :
    |∑ i ∈ Ico (j+1) 16, b i*sin (ψ i+v)| ≤ 0.52 := by
  let g (i : ℕ) := b i*sin (ψ i+v) - b i*sin (ψ i)
  have hsub : Ico (j+1) 16 ⊆ (Ico 1 16 : Finset ℕ) := Ico_subset_Ico (by omega) le_rfl
  have he (i) (hi : i ∈ Ico (j+1) 16) : |g i| ≤ 0.000635 := by
    unfold g
    rw [← mul_sub, abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hb i (hsub hi))).trans
    simpa only [add_sub_cancel_left] using (abs_sin_sub_sin_le (ψ i+v) (ψ i)).trans
      (show |ψ i+v-ψ i| ≤ 0.000635 by rwa [add_sub_cancel_left])
  have hnum : ((Ico (j+1) 16).card:ℝ) ≤ 14 := by
    have hh := (mem_Ico.mp hj).1
    rw [Nat.card_Ico]
    exact_mod_cast (show 16-(j+1) ≤ 14 by omega)
  have hstep := (abs_sum_le_sum_abs g (Ico (j+1) 16)).trans
    (sum_le_card_nsmul _ _ _ he)
  rw [nsmul_eq_mul] at hstep
  unfold g at hstep
  rw [sum_sub_distrib] at hstep
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hstep).1,(abs_le.mp hstep).2,
    (abs_le.mp hs).1,(abs_le.mp hs).2])

/-- Exact cos-difference identity, so no differentiability assumption on
    the list or the perturbation is needed. -/
lemma tail_change {b ψ : ℕ → ℝ} {j : ℕ}
    (hb : ∀ i ∈ Ico 1 16, |b i| ≤ 1) (hj : j ∈ Ico 1 15)
    (hs : |∑ i ∈ Ico (j+1) 16, b i*sin (ψ i)| ≤ 0.5)
    {x y : ℝ} (hx : |x| ≤ 0.000635) (hy : |y| ≤ 0.000635) (hxy : x ≤ y) :
    -0.52*(y-x) ≤ tail (fun i v => b i*cos (ψ i+v)) (j+1) y -
      tail (fun i v => b i*cos (ψ i+v)) (j+1) x := by
  have hm : |(y+x)/2| ≤ 0.000635 := by
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  have hs' := sine_tail hb hj hs hm
  have htrig : tail (fun i v => b i*cos (ψ i+v)) (j+1) y -
      tail (fun i v => b i*cos (ψ i+v)) (j+1) x =
      (-2*sin ((y-x)/2)) * ∑ i ∈ Ico (j+1) 16, b i*sin (ψ i+(y+x)/2) := by
    unfold tail
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← mul_sub,cos_sub_cos,show (ψ i+y+(ψ i+x))/2 = ψ i+(y+x)/2 by ring,
      show (ψ i+y-(ψ i+x))/2 = (y-x)/2 by ring]
    ring
  rw [htrig]
  have hsin : |-2*sin ((y-x)/2)| ≤ y-x := by
    have h := abs_sin_le_abs (x:=(y-x)/2)
    rw [abs_of_nonneg (show 0 ≤ (y-x)/2 by linarith)] at h
    rw [abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith
  have hprod := mul_le_mul hsin hs' (abs_nonneg _) (sub_nonneg.mpr hxy)
  rw [← abs_mul] at hprod
  linarith [(abs_le.mp hprod).1]

/-- A real projection of closure suffices for uniqueness. Only the two
    scalar estimates on the fixed reference angles and the total budget
    are needed in addition to the angle and closure hypotheses. -/
theorem projection_rigidity {a b ψ h : ℕ → ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (ha : ∀ i ∈ Ico 1 16, 0 ≤ a i)
    (hb : ∀ i ∈ Ico 1 16, |b i| ≤ 1)
    (hh : ∀ i ∈ Ico 1 16, |h i| ≤ 0.000635)
    (hcos : ∀ i ∈ Ico 1 16, b i*cos (ψ i) ≤ 0.832)
    (hsin : ∀ j ∈ Ico 1 15, |∑ i ∈ Ico (j+1) 16, b i*sin (ψ i)| ≤ 0.5)
    (hreal : ∑ i ∈ Ico 1 16, b i*cos (ψ i) = -R)
    (him : ∑ i ∈ Ico 1 16, b i*sin (ψ i) = 0)
    (hinc : ∀ j ∈ Ico 1 15, h j ≤ h (j+1) ∧ h (j+1)-h j ≤ 0.11*(a j+a (j+1)))
    (hbudget : a 0 + ∑ i ∈ Ico 1 16, a i ≤ 1-R)
    (hclose : 1-a 0 + ∑ i ∈ Ico 1 16, b i*(1-a i)*cos (ψ i+h i) = 0) :
    a 0 = 1-R ∧ ∀ i ∈ Ico 1 16, a i = 0 := by
  let f (i : ℕ) (v : ℝ) := b i*cos (ψ i+v)
  let B := ∑ i ∈ Ico 1 16, a i
  have hB : 0 ≤ B := sum_nonneg ha
  have hinit : tail f 1 (h 1) = -R*cos (h 1) := by
    unfold tail f
    simp_rw [cos_add,mul_sub,← mul_assoc]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,hreal,him]
    ring
  have hrad : ∑ i ∈ Ico 1 16, a i*f i (h i) ≤ 0.84*B := by
    unfold B
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h1 := abs_cos_sub_cos_le (ψ i + h i) (ψ i)
    rw [add_sub_cancel_left] at h1
    have h2 := (mul_le_of_le_one_left (abs_nonneg _) (hb i hi)).trans (h1.trans (hh i hi))
    rw [← abs_mul, mul_sub] at h2
    have hc : f i (h i) ≤ 0.84 := by
      unfold f
      linarith [(abs_le.mp h2).2,hcos i hi]
    rw [mul_comm (a i)]
    exact mul_le_mul_of_nonneg_right hc (ha i hi)
  have hmain : ∑ i ∈ Ico 1 15, (a i+a (i+1)) ≤ 2*B := by
    have h1 : ∑ i ∈ Ico 1 15, a i ≤ B := by
      apply sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by decide : 15 ≤ 16))
      exact fun i hi _ => ha i hi
    have h2 : ∑ i ∈ Ico 1 15, a (i+1) ≤ B := by
      rw [sum_Ico_add']
      apply sum_le_sum_of_subset_of_nonneg
        (Ico_subset_Ico (by decide : 1 ≤ 1+(1:ℕ)) (by decide : 15+1 ≤ 16))
      exact fun i hi _ => ha i hi
    rw [sum_add_distrib]
    linarith
  have hang : (-0.52*0.11)*(2*B) ≤
      ∑ j ∈ Ico 1 15, (tail f (j+1) (h (j+1)) - tail f (j+1) (h j)) := by
    apply (mul_le_mul_of_nonpos_left hmain (by norm_num : (-0.52:ℝ)*0.11 ≤ 0)).trans
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hi1,hi2⟩ := mem_Ico.mp hi
    have h0 := hh i (mem_Ico.mpr ⟨hi1,by omega⟩)
    have h1 := hh (i+1) (mem_Ico.mpr ⟨by omega,by omega⟩)
    apply le_trans _ (tail_change hb hi (hsin i hi) h0 h1 (hinc i hi).1)
    linarith [(hinc i hi).2]
  have whole : ∑ i ∈ Ico 1 16, b i*(1-a i)*cos (ψ i+h i) =
      (∑ i ∈ Ico 1 16, f i (h i)) - ∑ i ∈ Ico 1 16, a i*f i (h i) := by
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f
    ring
  rw [whole,tail_identity f h,hinit] at hclose
  have hcos1 := mul_le_of_le_one_right hR (Real.cos_le_one (h 1))
  change a 0 + B ≤ 1-R at hbudget
  have hsep : 1-a 0-R-(0.84+0.52*0.22)*B ≤ 0 := by
    linarith only [hclose,hcos1,hang,hrad]
  have hstrict : 0.0456*B ≤ 0 := by linarith only [hsep,hbudget]
  have hb0 : B = 0 := by linarith only [hstrict,hB]
  exact ⟨by linarith,(sum_eq_zero_iff_of_nonneg ha).mp hb0⟩

#print axioms projection_rigidity
end
end A16
