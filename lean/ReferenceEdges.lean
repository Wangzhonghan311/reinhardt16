import Upper

/- Tangents to the reference list.  The exceptional endpoint directions
   are derived from the actual chords, including their quadrants. -/
namespace A16
open Real Finset
open scoped ComplexConjugate Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

lemma unit_re (x : ℝ) : (unit x).re = cos x := Complex.exp_ofReal_mul_I_re x
lemma unit_im (x : ℝ) : (unit x).im = sin x := Complex.exp_ofReal_mul_I_im x

lemma unit_conj (x : ℝ) : conj (unit x) = unit (-x) := by
  unfold unit
  rw [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_neg,
    neg_mul,mul_neg]

lemma unit_quarter : unit (π/2) = Complex.I := by
  unfold unit
  push_cast
  exact Complex.exp_pi_div_two_mul_I

lemma secant (x t : ℝ) : unit (x+t)-unit x =
    ((2*sin (t/2):ℝ):ℂ)*unit (π/2+x+t/2) := by
  have h : unit (t/2)-unit (-(t/2)) = ((2*sin (t/2):ℝ):ℂ)*Complex.I := by
    apply Complex.ext
    · rw [Complex.sub_re,unit_re,unit_re,cos_neg,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re]; ring
    · rw [Complex.sub_im,unit_im,unit_im,sin_neg,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.I_im]; ring
  calc
    _ = (unit (t/2)-unit (-(t/2)))*unit (x+t/2) := by
      rw [sub_mul,← unit_add,← unit_add,show t/2+(x+t/2)=x+t by ring,
        show -(t/2)+(x+t/2)=x by ring]
    _ = _ := by rw [h,add_assoc,unit_add (π/2),unit_quarter,mul_assoc]

lemma side_sine : 2*sin (tStar/2) = side := by
  have hh := cos_two_mul' (tStar/2)
  rw [show 2*(tStar/2)=tStar by ring] at hh
  have h := side_sq
  unfold chord at h
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < tStar/2 by linarith [reference.low])
    (by linarith [pi_gt_three,angle_bracket.2])
  nlinarith [sin_sq_add_cos_sq (tStar/2),side_pos]

def initial : ℂ := unit (u tStar)-(rStar:ℂ)
def beta : ℝ := initial.arg

lemma initial_norm : ‖initial‖ = side := by
  have h := euclidean_law rStar 1 0 (u tStar)
  rw [Complex.ofReal_one,one_mul,unit_zero,mul_one,sub_self,sub_zero,sub_zero,
    mul_one,sub_zero] at h
  have h₁ : ‖initial‖^2 = side^2 := by
    unfold initial
    rw [h,side_sq,reference.endStep]
    ring
  nlinarith [norm_nonneg initial,side_pos]

lemma initial_dir : initial = (side:ℂ)*unit beta := by
  have h := unit_arg initial
  rw [initial_norm] at h
  exact h.symm

lemma beta_bounds : π/2 < beta ∧ beta < π-13*tStar/2 := by
  have hb : 0 ≤ beta := by
    apply Complex.arg_nonneg_iff.mpr
    rw [initial,Complex.sub_im,Complex.ofReal_im,unit_im,u,sin_pi_div_two_sub]
    linarith [(abs_le.mp trig7.2).1]
  have hc : side*cos beta = sin (7*tStar)-rStar := by
    have h := congrArg Complex.re initial_dir
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,unit_re,
      initial,Complex.sub_re,Complex.ofReal_re,unit_re,u,cos_pi_div_two_sub] at h
    exact h.symm
  have h₀ : cos beta < 0 := by
    by_contra! h
    linarith [mul_nonneg (show 0 ≤ side by linarith [side_pos]) h,radius_extreme]
  have h₁ : -0.1 < cos beta := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ side by linarith [side_pos]),
      (abs_le.mp trig7.1).1,radius_bounds.2,side_pos]
  constructor
  · by_contra! h
    linarith [cos_le_cos_of_nonneg_of_le_pi hb (show π/2 ≤ π by linarith [pi_pos]) h,
      cos_pi_div_two]
  · by_contra! h
    have ha := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π-13*tStar/2 by
      linarith [angle_bracket.2,pi_gt_three]) (show beta ≤ π from Complex.arg_le_pi _) h
    rw [cos_pi_sub] at ha
    have hm := cos_le_cos_of_nonneg_of_le_pi
      (show 0 ≤ 13*tStar/2 by linarith [reference.low])
      (show 7*tStar ≤ π by linarith [angle_bracket.2,pi_gt_three])
      (by linarith [reference.low])
    linarith [(abs_le.mp trig7.2).1]

def refDir (i : ℕ) : ℝ :=
  if i=0 then beta else if i=15 then 2*π-beta else π+((i:ℝ)-15/2)*tStar

lemma qRef_step (i : ℕ) (hi : i < 16) :
    qRef (i+1)-qRef i = (side:ℂ)*unit (refDir i) := by
  by_cases h0 : i=0
  · subst i
    have h : psi tStar 1 = u tStar := by unfold psi u; norm_num; ring
    simpa [qRef,refDir,h,initial] using initial_dir
  by_cases h15 : i=15
  · subst i
    have h : psi tStar 15 = -(u tStar)+π := by unfold psi u; norm_num; ring
    have he := congrArg (starRingEnd ℂ) initial_dir
    rw [initial,map_sub,unit_conj,Complex.conj_ofReal,map_mul,Complex.conj_ofReal,unit_conj] at he
    norm_num [qRef,refDir,h,unit_pi_add,show 2*π-beta= -beta+2*π by ring,unit_full]
    linear_combination he
  · have hip : i+1 ≠ 16 := by omega
    have hit : i ≠ 16 := by omega
    have hs : psi tStar (i+1) = psi tStar i+tStar := by unfold psi; push_cast; ring
    have hd : π/2+psi tStar i+tStar/2 = π+((i:ℝ)-15/2)*tStar := by unfold psi; ring
    simp only [qRef,refDir,h0,h15,Nat.succ_ne_zero,hip,hit,ite_false,hs]
    rw [secant,side_sine,hd]

lemma refDir_strict : StrictMono (fun i : Fin 16 => refDir i.val) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  simp only [Fin.val_castSucc,Fin.val_succ]
  by_cases h0 : i.val = 0
  · norm_num [h0,refDir]
    linarith [beta_bounds.2]
  by_cases h14 : i.val = 14
  · norm_num [h14,refDir]
    linarith [beta_bounds.2]
  have h1 : i.val+1 ≠ 15 := by omega
  have h2 : i.val ≠ 15 := by omega
  simp [refDir,h0,h1,h2]
  linarith [reference.low]

lemma qRef_disk (i : ℕ) : ‖qRef i‖ ≤ 1 := by
  unfold qRef
  split_ifs <;> simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,norm_unit] <;>
    first | exact le_rfl | exact abs_le.mpr (by constructor <;> linarith [radius_bounds.1,radius_bounds.2])

lemma label_abs (i : ℕ) (hi : i < 16) : |label i| = 1 := by
  interval_cases i <;> norm_num [label,WordCheck.base]

#print axioms qRef_step
#print axioms refDir_strict
end
end A16
