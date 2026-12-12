import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- The continuous estimate behind the finite sign test. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def unit (x : ℝ) : ℂ := Complex.exp ((x:ℂ) * Complex.I)
def gridStep : ℝ := π/16
def gridWord (e : ℕ → ℝ) : ℂ := ∑ i ∈ range 16, (e i:ℂ)*unit (i*gridStep)

@[simp] lemma norm_unit (x : ℝ) : ‖unit x‖ = 1 := Complex.norm_exp_ofReal_mul_I x
lemma unit_add (x y : ℝ) : unit (x+y) = unit x * unit y := by
  unfold unit
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]

lemma unit_chord (x : ℝ) : ‖unit x-1‖ = |2 * Real.sin (x/2)| := by
  unfold unit
  rw [mul_comm,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs]

lemma unit_lip (x y : ℝ) : ‖unit x-unit y‖ ≤ |x-y| := by
  have he : unit x-unit y = (unit (x-y)-1)*unit y := by
    rw [sub_mul,one_mul,← unit_add,sub_add_cancel]
  rw [he,norm_mul,norm_unit,mul_one,unit_chord,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := Real.abs_sin_le_abs (x:=(x-y)/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  linarith

lemma grid_trig : 0.098 < sin (gridStep/2) ∧ gridStep ≤ 0.197 ∧ 0 < gridStep := by
  have h1 : (0.09817:ℝ) ≤ gridStep/2 := by unfold gridStep; linarith [Real.pi_gt_d6]
  have h2 : gridStep/2 ≤ 0.099 := by unfold gridStep; linarith [Real.pi_lt_d6]
  have h3 := Real.sin_ge_sub_cube (show 0 ≤ gridStep/2 by linarith)
  have h4 : (gridStep/2)^3 ≤ (0.099:ℝ)^3 := by gcongr
  exact ⟨by linarith, by unfold gridStep; linarith [Real.pi_lt_d6],by linarith⟩

lemma centered_variation {d E : ℕ → ℝ} {S : ℝ}
    (hs : 0 ≤ S)
    (hn : ∀ i ∈ range 16, 0 ≤ E i) (ht : ∑ i ∈ range 16, E i = S)
    (hd : ∀ i ∈ range 16, d (i+1)-d i = E i-S/16) :
    (∑ i ∈ range 16, |d (i+1)-d i|) ≤ 2*S ∧
    ∃ μ : ℝ, ∀ i ∈ range 17, |d i-μ| ≤ S/2 := by
  have hsub {m n : ℕ} (h : m ≤ n) (htop : n ≤ 16) : Ico m n ⊆ range 16 := by
    intro i hi
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 htop)
  have hv : ∑ i ∈ range 16, |d (i+1)-d i| ≤ ∑ i ∈ range 16, (E i+S/16) := by
    refine sum_le_sum fun i hi => ?_
    rw [hd _ hi,abs_le]
    constructor <;> linarith [hn i hi]
  rw [sum_add_distrib,ht,sum_const,card_range,nsmul_eq_mul] at hv
  norm_num at hv
  refine ⟨by linarith,?_⟩
  have hne : (range 17).Nonempty := ⟨0,by simp⟩
  obtain ⟨m,hm,hmin⟩ := exists_min_image (range 17) d hne
  obtain ⟨n,hn',hmax⟩ := exists_max_image (range 17) d hne
  have hm' := mem_range.mp hm
  have hn'' := mem_range.mp hn'
  have spread : d n-d m ≤ S := by
    rcases le_total m n with h|h
    · have sub := hsub h (by omega)
      have hle : ∑ i ∈ Ico m n, (d (i+1)-d i) ≤ ∑ i ∈ Ico m n, E i :=
        sum_le_sum fun i hi => by rw [hd i (sub hi)]; linarith
      have hsum := sum_le_sum_of_subset_of_nonneg (f:=E) sub (fun i hi _ => hn i hi)
      rw [sum_Ico_sub d h] at hle
      exact hle.trans (hsum.trans ht.le)
    · have sub := hsub h (by omega)
      have hle : ∑ i ∈ Ico n m, (-S/16) ≤ ∑ i ∈ Ico n m, (d (i+1)-d i) :=
        sum_le_sum fun i hi => by rw [hd i (sub hi)]; linarith [hn i (sub hi)]
      rw [sum_Ico_sub d h,sum_const,Nat.card_Ico,nsmul_eq_mul] at hle
      have hcard : ((m-n:ℕ):ℝ) ≤ 16 := by exact_mod_cast (show m-n ≤ 16 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hcard hs]
  exact ⟨(d m+d n)/2, fun i hi => abs_le.mpr (by
    constructor <;> linarith [hmin i hi,hmax i hi])⟩
lemma edge_error {a a' d d' μ : ℝ} {z z' : ℂ}
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hz : ‖z‖=1) (hz' : ‖z'‖=1)
    (hstep : ‖z'-z‖ ≤ 0.197) (hδ : |d-μ| ≤ 0.000635) :
    ‖z'-z - ( (1-(a':ℂ))*z'*unit (d'-μ) - (1-(a:ℂ))*z*unit (d-μ))‖ ≤
      0.197*0.000635 + |d'-d| + (a'+a) := by
  have h0 : unit 0 = 1 := by simp [unit]
  have h1 : ‖1-unit (d-μ)‖ ≤ 0.000635 := by
    rw [norm_sub_rev]
    simpa only [h0,sub_zero] using (unit_lip (d-μ) 0).trans
      (show |d-μ-0| ≤ 0.000635 by simpa)
  have h2 : ‖unit (d-μ)-unit (d'-μ)‖ ≤ |d'-d| := by
    rw [norm_sub_rev]
    simpa using unit_lip (d'-μ) (d-μ)
  rw [show z'-z - ((1-(a':ℂ))*z'*unit (d'-μ) - (1-(a:ℂ))*z*unit (d-μ)) =
      (z'-z)*(1-unit (d-μ)) + z'*(unit (d-μ)-unit (d'-μ)) +
      ((a':ℂ)*z'*unit (d'-μ) - (a:ℂ)*z*unit (d-μ)) by ring]
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_sub_le _ _).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul hstep h1 (norm_nonneg _) (by norm_num)
  · simpa only [norm_mul,hz',one_mul] using
      (show ‖z'‖ * ‖unit (d-μ)-unit (d'-μ)‖ ≤ |d'-d| by rwa [hz',one_mul])
  · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,hz,hz',norm_unit,
      abs_of_nonneg ha,abs_of_nonneg ha',mul_one,le_refl]

theorem grid_bound (e a d E : ℕ → ℝ) {S : ℝ}
    (he : ∀ i ∈ range 16, |e i|=1)
    (ha : ∀ i ∈ range 17, 0 ≤ a i) (ha' : a 16 = a 0)
    (hbudget : ∑ i ∈ range 16, a i ≤ 0.0081)
    (hs : 0 ≤ S) (hs' : S ≤ 0.00127)
    (hn : ∀ i ∈ range 16, 0 ≤ E i) (ht : ∑ i ∈ range 16, E i = S)
    (hd : ∀ i ∈ range 16, d (i+1)-d i = E i-S/16)
    (hclose : ∑ i ∈ range 16, (e i:ℂ)*
      ((1-(a (i+1):ℂ))*unit (((i+1:ℕ):ℝ)*gridStep+d (i+1)) -
        (1-(a i:ℂ))*unit (i*gridStep+d i)) = 0) :
    sin (gridStep/2)*‖gridWord e‖ < 0.0104 ∧ ‖gridWord e‖ < 0.107 := by
  obtain ⟨hvar,μ,hμ⟩ := centered_variation hs hn ht hd
  let z (i : ℕ) := unit (i*gridStep)
  let q (i : ℕ) := (1-(a i:ℂ))*unit (i*gridStep+d i)
  have step (i : ℕ) : z (i+1)-z i = (unit gridStep-1)*z i := by
    unfold z
    rw [sub_mul,one_mul,← unit_add]
    push_cast
    ring_nf
  have short (i : ℕ) : ‖z (i+1)-z i‖ ≤ 0.197 := by
    unfold z
    apply (unit_lip _ _).trans
    push_cast
    rw [show ((i:ℝ)+1)*gridStep-i*gridStep=gridStep by ring,abs_of_pos grid_trig.2.2]
    exact grid_trig.2.1
  have close : ∑ i ∈ range 16, (e i:ℂ)*(q (i+1)-q i) = 0 := hclose
  have qrot (i) : q i*unit (-μ) = (1-(a i:ℂ))*z i*unit (d i-μ) := by
    unfold q z
    rw [unit_add,sub_eq_add_neg (d i),unit_add]
    ring
  have bound (i : ℕ) (hi : i ∈ range 16) :
      ‖(e i:ℂ)*(z (i+1)-z i) - (e i:ℂ)*(q (i+1)-q i)*unit (-μ)‖ ≤
        0.197*0.000635 + |d (i+1)-d i| + (a (i+1)+a i) := by
    have hi0 := mem_range.mp hi
    have hi1 : i ∈ range 17 := mem_range.mpr (by omega)
    have hi2 : i+1 ∈ range 17 := mem_range.mpr (by omega)
    rw [mul_assoc (e i:ℂ),← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,
       he i hi,one_mul,sub_mul (q (i+1)),qrot,qrot]
    exact edge_error (ha i hi1) (ha (i+1) hi2) (norm_unit _) (norm_unit _) (short i)
      ((hμ i hi1).trans (by linarith))
  have h := norm_sum_le_of_le (range 16) bound
  rw [sum_sub_distrib,← sum_mul,close,zero_mul,sub_zero] at h
  have htotal : ∑ i ∈ range 16, (e i:ℂ)*(z (i+1)-z i) =
      (unit gridStep-1)*gridWord e := by
    unfold gridWord
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [step]
    unfold z
    ring
  have perm : ∑ i ∈ range 16, a (i+1) = ∑ i ∈ range 16, a i := by
    have h0 := sum_range_succ' a 16
    rw [sum_range_succ,ha'] at h0
    linarith
  rw [htotal,norm_mul,unit_chord,abs_of_pos (by linarith [grid_trig.1] :
      0 < 2*sin (gridStep/2)),sum_add_distrib,sum_add_distrib,sum_add_distrib,
      sum_const,card_range,nsmul_eq_mul,perm] at h
  norm_num at h
  have hD : sin (gridStep/2)*‖gridWord e‖ < 0.0104 := by linarith
  exact ⟨hD,by nlinarith [grid_trig.1,norm_nonneg (gridWord e)]⟩


lemma cut_choice (W : ℂ) (hD : sin (gridStep/2)*‖W‖ < 0.0104) (hW : ‖W‖ < 0.107) :
    ∃ k : ℤ, |(W*unit (-(k:ℝ)*gridStep)).im| < 0.0104 ∧
      |(W*unit (-(k:ℝ)*gridStep)).re| < 0.107 := by
  let k : ℤ := round (W.arg/gridStep)
  have hu := grid_trig.2.2
  have hround : |W.arg/gridStep-(k:ℝ)| ≤ 1/2 := abs_sub_round _
  have hsmall : |W.arg + -(k:ℝ)*gridStep| ≤ gridStep/2 := by
    rw [show W.arg + -(k:ℝ)*gridStep = (W.arg/gridStep-k)*gridStep by field_simp; ring,
      abs_mul,abs_of_pos hu]
    linarith [mul_le_mul_of_nonneg_right hround hu.le]
  have hsine : |sin (W.arg + -(k:ℝ)*gridStep)| ≤ sin (gridStep/2) := by
    have hpi : gridStep/2 ≤ π/2 := by unfold gridStep; linarith [Real.pi_gt_three]
    rw [abs_le] at hsmall ⊢
    have hl := Real.sin_le_sin_of_le_of_le_pi_div_two (neg_le_neg hpi)
      (hsmall.2.trans hpi) hsmall.1
    rw [Real.sin_neg] at hl
    exact ⟨hl, Real.sin_le_sin_of_le_of_le_pi_div_two
      ((neg_le_neg hpi).trans hsmall.1) hpi hsmall.2⟩
  refine ⟨k,?_,(Complex.abs_re_le_norm _).trans_lt (by rwa [norm_mul,norm_unit,mul_one])⟩
  have hi : W*unit (-(k:ℝ)*gridStep) =
      (‖W‖:ℂ)*unit (W.arg + -(k:ℝ)*gridStep) := by
    rw [unit_add, ← mul_assoc,show (‖W‖:ℂ)*unit W.arg = W by
      exact Complex.norm_mul_exp_arg_mul_I W]
  rw [hi,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
    show (unit (W.arg + -(k:ℝ)*gridStep)).im = sin (W.arg + -(k:ℝ)*gridStep)
      from Complex.exp_ofReal_mul_I_im _, abs_mul,abs_of_nonneg (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hsine (norm_nonneg _)).trans_lt (by rwa [mul_comm])

#print axioms grid_bound
#print axioms cut_choice
end
end A16
