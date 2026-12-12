import Angles
import Congruence

/- Upper bound from the original vertices. Scaling is retained explicitly
   in the norm bound on the difference polygon. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def tangentStep (b : ℤ → ℝ) (j : ℤ) : ℂ := (side:ℂ)*unit (b j)
def difference (b : ℤ → ℝ) (k : ℤ) : ℂ :=
  -(∑ i ∈ range 16, tangentStep b (k+i))/2

lemma tangent_flip {b : ℤ → ℝ} (h : ∀ i, b (i+16) = b i+π) (j : ℤ) :
    tangentStep b (j+16) = -tangentStep b j := by
  rw [tangentStep,h,unit_pi_add,mul_neg]; rfl

lemma difference_flip {b : ℤ → ℝ} (h : ∀ i, b (i+16) = b i+π) (k : ℤ) :
    difference b (k+16) = -difference b k := by
  have each (i : ℕ) : tangentStep b (k+16+i) = -tangentStep b (k+i) := by
    rw [show k+16+(i:ℤ)=k+i+16 by ring,tangent_flip h]
  unfold difference
  simp only [each,sum_neg_distrib,neg_neg,neg_div]

lemma difference_step {b : ℤ → ℝ} (h : ∀ i, b (i+16) = b i+π) (k : ℤ) :
    difference b (k+1) - difference b k = tangentStep b k := by
  let f (i : ℕ) := tangentStep b (k+i)
  have he : f 16 = -f 0 := by
    simpa only [f,Nat.cast_zero,Nat.cast_ofNat,add_zero] using tangent_flip h k
  have hs := sum_range_succ' f 16
  rw [sum_range_succ,he] at hs
  have eq : ∑ i ∈ range 16, tangentStep b (k+1+i) = ∑ i ∈ range 16, f (i+1) := by
    refine sum_congr rfl fun i _ => ?_
    unfold f; push_cast; ring_nf
  unfold difference
  rw [eq]
  have h0 : f 0=tangentStep b k := by simp [f]
  change -(∑ i ∈ range 16, f (i+1))/2 - (-(∑ i ∈ range 16, f i)/2) = tangentStep b k
  rw [h0] at hs
  linear_combination hs/2

/-- Identification of all the signed steps with the original edges, at
    every cut k. The permutation is allowed to depend on k. -/
def Lifted (p : ℤ → ℂ) (r : ℝ) (b e : ℤ → ℝ) : Prop :=
  ∀ k : ℤ, ∃ σ : Equiv.Perm (Fin 16), ∀ i : Fin 16,
    (e (k+i.val):ℂ)*tangentStep b (k+i.val) = (r:ℂ)*edge p (σ i).val

lemma make_lift {p : ℤ → ℂ} {s : ℝ} {a : ℤ → ℝ} (H : Traversal p s a)
    {r : ℝ} (hr : r*s=side) :
    ∃ b e, Monotone b ∧ (∀ i, b (i+16)=b i+π) ∧ (∀ i, |e i|=1) ∧
      (∀ i, e (i+16) = -e i) ∧ Lifted p r b e := by
  obtain ⟨σ,b,e,hm,ht,hs,hf,he⟩ := arrange a
  refine ⟨b,e,hm,ht,hs,hf,fun k => ⟨(shiftIndex k).trans σ,fun i => ?_⟩⟩
  unfold tangentStep
  rw [mul_left_comm,he,H.step,← mul_assoc (r:ℂ),← Complex.ofReal_mul,hr,
    Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self]
  rfl

variable {p : ℤ → ℂ} {s r : ℝ} {a b e : ℤ → ℝ}

lemma Lifted.closed (H : Lifted p r b e) (ht : ∀ i, b (i+16)=b i+π)
    (hc : ∀ i, p (i+16)=p i) :
    ∑ i ∈ range 16, (e (i:ℤ):ℂ)*(difference b (i+1)-difference b i) = 0 := by
  obtain ⟨σ,hσ⟩ := H 0
  simp only [zero_add] at hσ
  have sum : ∑ i : Fin 16, edge p i.val = 0 := by
    have h := edge_sum p 0 16
    rw [sum_range] at h
    simpa only [zero_add,Nat.cast_ofNat,show p 16=p 0 by simpa using hc 0,sub_self] using h
  rw [sum_range]
  simp_rw [difference_step ht,hσ]
  rw [← mul_sum,Equiv.sum_comp σ (fun i : Fin 16 => edge p i.val),sum,mul_zero]

lemma Lifted.disk (H : Lifted p r b e) (hs : ∀ i, |e i|=1) (hr : 0 ≤ r)
    (hv : ∀ x, variation p x ≤ 2) (k : ℤ) : ‖difference b k‖ ≤ r := by
  obtain ⟨σ,hσ⟩ := H k
  let x := (difference b k).arg-π/2
  have equal (i : Fin 16) :
      |Y x (tangentStep b (k+i.val))| = r*|Y x (edge p (σ i).val)| := by
    have he := congrArg (fun z => |Y x z|) (hσ i)
    simpa only [Y_scale,abs_mul,hs,one_mul,abs_of_nonneg hr] using he
  have var : ∑ i ∈ range 16, |Y x (tangentStep b (k+i))| = r*variation p x := by
    unfold variation
    rw [sum_range,sum_range]
    simp_rw [equal]
    rw [← mul_sum,Equiv.sum_comp σ (fun i : Fin 16 => |Y x (edge p i.val)|)]
  have hv' := abs_sum_le_sum_abs (fun i : ℕ => Y x (tangentStep b (k+i))) (range 16)
  rw [var,← Y_sum] at hv'
  have hq : ∑ i ∈ range 16, tangentStep b (k+i) = ((-2:ℝ):ℂ)*difference b k := by
    unfold difference
    push_cast
    ring
  rw [hq,Y_scale] at hv'
  have hx : Y x (difference b k) = ‖difference b k‖ := Y_norm _
  rw [hx] at hv'
  linarith only [(abs_le.mp hv').1,mul_le_mul_of_nonneg_left (hv x) hr]

/-- A global implication from ordinary small polygon hypotheses. The
    conclusion fixes both the length and the rotated edge multiset. -/
theorem maximal_forces_reference (hp : Convex16 p s) (hd : Small p) (h : side ≤ s) :
    s = side ∧ ∃ v, Matches p v := by
  obtain ⟨hs,a,A⟩ := hp
  let r := side/s
  have hr : 0 ≤ r := div_nonneg (by linarith [side_pos]) hs.le
  have hr' : r ≤ 1 := (div_le_one hs).mpr h
  have hrs : r*s = side := div_mul_cancel₀ _ hs.ne'
  obtain ⟨b,e,hm,ht,he,hf,H⟩ := make_lift A hrs
  have hn := H.disk he hr (A.variation_bound hs hd)
  have T : Tangent b (difference b) :=
    ⟨hm,ht,difference_flip ht,difference_step ht,fun i => (hn i).trans hr'⟩
  obtain ⟨k,v,hk,hw⟩ := T.identify e he hf (H.closed ht A.closed)
  have hreq : r=1 := le_antisymm hr' (hk ▸ hn (k+1))
  obtain ⟨σ,hσ⟩ := H k
  refine ⟨by rwa [hreq,one_mul] at hrs,v,σ,fun i => ?_⟩
  have heq := hw i.val i.isLt
  rw [difference_step ht,hσ,hreq,Complex.ofReal_one,one_mul] at heq
  exact heq

theorem side_bound (hp : Convex16 p s) (hd : Small p) : s ≤ side := by
  rcases le_total s side with h|h
  · exact h
  · exact (maximal_forces_reference hp hd h).1.le

#print axioms maximal_forces_reference
#print axioms side_bound
end
end A16
