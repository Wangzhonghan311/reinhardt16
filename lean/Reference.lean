import Root

/- Closing identities and all fixed-angle tests needed by polar_rigidity.
   In particular there are no numerical or root-finding oracles. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

def radius (t : ℝ) : ℝ :=
  2*(sin (7*t)-sin (5*t)+sin (4*t)-sin (3*t)+sin t)

def rStar := radius tStar

lemma cos_psi (t : ℝ) (i : ℕ) : cos (psi t i) = sin ((8-(i:ℝ))*t) := by
  rw [show psi t i = π/2 - (8-(i:ℝ))*t by unfold psi; ring,cos_pi_div_two_sub]

lemma sin_psi (t : ℝ) (i : ℕ) : sin (psi t i) = cos ((8-(i:ℝ))*t) := by
  rw [show psi t i = π/2 - (8-(i:ℝ))*t by unfold psi; ring,sin_pi_div_two_sub]

lemma ref_real (t : ℝ) : ∑ i ∈ Ico 1 16, coeff i*cos (psi t i) = -radius t := by
  rw [sum_Ico_eq_sub _ (show 1 ≤ 16 by decide)]
  norm_num [sum_range_succ,coeff,cos_psi,radius,neg_mul]
  ring

lemma ref_imag (t : ℝ) : ∑ i ∈ Ico 1 16, coeff i*sin (psi t i) = 0 := by
  rw [sum_Ico_eq_sub _ (show 1 ≤ 16 by decide)]
  norm_num [sum_range_succ,coeff,sin_psi,neg_mul]

lemma sin_rec (m t : ℝ) :
    sin ((m+2)*t) = 2*sin ((m+1)*t)*cos t - sin (m*t) := by
  rw [eq_sub_iff_add_eq,sin_add_sin,show ((m+2)*t+m*t)/2 = (m+1)*t by ring,
    show ((m+2)*t-m*t)/2 = t by ring]

theorem constructor_identity (t : ℝ) :
    (1-(1-radius t))*chord (u t) + (1-radius t)^2 - chord t = poly (cos t) := by
  have recur (m : ℝ) := sin_rec m t
  have h2 := recur 0
  have h3 := recur 1
  have h4 := recur 2
  have h5 := recur 3
  have h6 := recur 4
  have h7 := recur 5
  norm_num at h2 h3 h4 h5 h6 h7
  have r : radius t =
      2*sin t*(64*cos t^6 - 80*cos t^4 + 24*cos t^2 - 1 +
        (1-(2*cos t-1)*(8*cos t^3-4*cos t))) := by
    unfold radius
    rw [h7,h6,h5,h4,h3,h2]
    ring
  have s : sin (7*t) = sin t*(64*cos t^6-80*cos t^4+24*cos t^2-1) := by
    rw [h7,h6,h5,h4,h3,h2]
    ring
  unfold u chord poly
  rw [cos_pi_div_two_sub,r,s]
  ring_nf
  rw [show sin t^2 = 1-cos t^2 by linarith [sin_sq_add_cos_sq t]]
  ring

/-- Taylor remainders and displacement from a rational sample. -/
private lemma sample {x z s c : ℝ}
    (hz : |z| ≤ 1) (hd : |x-z| ≤ 0.000000000001)
    (hs : |(∑ m ∈ range 8, (-1:ℝ)^m*z^(2*m+1)/(2*m+1).factorial) - s| +
      |z|^17/↑(17:ℕ).factorial ≤ 0.000000000009)
    (hc : |(∑ m ∈ range 8, (-1:ℝ)^m*z^(2*m)/(2*m).factorial) - c| +
      |z|^16/↑(16:ℕ).factorial ≤ 0.000000000009) :
    |sin x-s| ≤ 0.00000000001 ∧ |cos x-c| ≤ 0.00000000001 := by
  have s1 := (abs_sin_sub_sin_le x z).trans hd
  have c1 := (abs_cos_sub_cos_le x z).trans hd
  have s2 := abs_sin_sub_sum_range_le hz 8
  have c2 := abs_cos_sub_sum_range_le hz 8
  norm_num only [show (2*8+1:ℕ)=17 from rfl,show (2*8:ℕ)=16 from rfl] at s2 c2
  constructor
  · apply (abs_sub_le _ (sin z) _).trans
    have hh := abs_sub_le (sin z) (∑ m ∈ range 8, (-1:ℝ)^m*z^(2*m+1)/(2*m+1).factorial) s
    linarith only [hs,s1,s2,hh]
  · apply (abs_sub_le _ (cos z) _).trans
    have hh := abs_sub_le (cos z) (∑ m ∈ range 8, (-1:ℝ)^m*z^(2*m)/(2*m).factorial) c
    linarith only [hc,c1,c2,hh]

lemma trig1 : |sin (tStar)-0.195012673891| ≤ 0.00000000001 ∧
    |cos (tStar)-0.98080072238| ≤ 0.00000000001 := by
  have h := sample (x:=tStar) (z:=0.19627037213032)
    (s:=0.195012673891) (c:=0.98080072238) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  exact h

lemma trig2 : |sin (2*tStar)-0.38253714285| ≤ 0.00000000001 ∧
    |cos (2*tStar)-0.923940114044| ≤ 0.00000000001 := by
  have h := sample (x:=2*tStar) (z:=0.39254074426065)
    (s:=0.38253714285) (c:=0.923940114044) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  exact h

lemma trig3 : |sin (3*tStar)-0.555372738199| ≤ 0.00000000001 ∧
    |cos (3*tStar)-0.831601540201| ≤ 0.00000000001 := by
  have h := sample (x:=3*tStar) (z:=0.58881111639097)
    (s:=0.555372738199) (c:=0.831601540201) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  exact h

lemma trig4 : |sin (4*tStar)-0.706882822783| ≤ 0.00000000001 ∧
    |cos (4*tStar)-0.70733066868| ≤ 0.00000000001 := by
  have h := sample (x:=4*tStar) (z:=0.78508148852129)
    (s:=0.706882822783) (c:=0.70733066868) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  exact h

lemma trig5 : |sin (5*tStar)-0.831249628247| ≤ 0.00000000001 ∧
    |cos (5*tStar)-0.555899321405| ≤ 0.00000000001 := by
  have h := sample (x:=π/2-5*tStar) (z:=0.58944446614328)
    (s:=0.555899321405) (c:=0.831249628247) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2,pi_gt_d20,pi_lt_d20])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  rw [sin_pi_div_two_sub,cos_pi_div_two_sub] at h
  exact h.symm

lemma trig6 : |sin (6*tStar)-0.923697648945| ≤ 0.00000000001 ∧
    |cos (6*tStar)-0.38312224333| ≤ 0.00000000001 := by
  have h := sample (x:=π/2-6*tStar) (z:=0.39317409401296)
    (s:=0.38312224333) (c:=0.923697648945) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2,pi_gt_d20,pi_lt_d20])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  rw [sin_pi_div_two_sub,cos_pi_div_two_sub] at h
  exact h.symm

lemma trig7 : |sin (7*tStar)-0.980677014445| ≤ 0.00000000001 ∧
    |cos (7*tStar)-0.195633824631| ≤ 0.00000000001 := by
  have h := sample (x:=π/2-7*tStar) (z:=0.19690372188264)
    (s:=0.195633824631) (c:=0.980677014445) (by norm_num)
    (by rw [abs_le]; constructor <;> linarith only [angle_bracket.1,angle_bracket.2,pi_gt_d20,pi_lt_d20])
    (by norm_num [sum_range_succ]) (by norm_num [sum_range_succ])
  rw [sin_pi_div_two_sub,cos_pi_div_two_sub] at h
  exact h.symm

lemma radius_bounds : 0.991900289 < rStar ∧ rStar < 0.991900291 := by
  unfold rStar radius
  constructor <;> linarith only [abs_le.mp trig1.1,abs_le.mp trig3.1,abs_le.mp trig4.1,
    abs_le.mp trig5.1,abs_le.mp trig7.1]

lemma radius_extreme : sin (7*tStar) < rStar := by
  linarith only [radius_bounds.1,(abs_le.mp trig7.1).2]

lemma reference_x (i : ℕ) (hi : i ∈ Ico 1 16) :
    coeff i*cos (psi tStar i) ≤ 0.832 := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  interval_cases i <;> norm_num [cos_psi,coeff,neg_mul] <;>
    linarith only [abs_le.mp trig1.1,abs_le.mp trig3.1,abs_le.mp trig4.1,
      abs_le.mp trig5.1,abs_le.mp trig7.1]

lemma reference_tail (j : ℕ) (hj : j ∈ Ico 1 15) :
    |∑ i ∈ Ico (j+1) 16, coeff i*sin (psi tStar i)| ≤ 0.5 := by
  obtain ⟨hl,hr⟩ := mem_Ico.mp hj
  rw [sum_Ico_eq_sub _ (show j+1 ≤ 16 by omega)]
  interval_cases j <;> norm_num [sum_range_succ,sin_psi,coeff,neg_mul,abs_le] <;>
    constructor <;> linarith only [abs_le.mp trig1.2,abs_le.mp trig3.2,abs_le.mp trig4.2,
      abs_le.mp trig5.2,abs_le.mp trig7.2]

theorem reference : Reference tStar rStar := by
  have ht := angle_bracket
  have hq : chord tStar = 2-2*cStar := by rw [chord,cos_tStar]
  have hr := radius_bounds
  have h₁ := pi_gt_d20
  have h₂ := pi_lt_d20
  refine ⟨by linarith,by unfold u; linarith,by unfold u; linarith,by unfold u; linarith,
    by linarith [(abs_le.mp trig1.1).1],by linarith [root_isolate.2],
    by linarith [root_isolate.1],by linarith,by linarith,?_,
    reference_x,reference_tail,ref_real _,ref_imag _⟩
  have h := constructor_identity tStar
  rw [cos_tStar,root_spec.2] at h
  exact (sub_eq_zero.mp h).symm

/-- No reference hypotheses remain. -/
theorem polar_unique {e a φ : ℤ → ℝ} (H : Polar tStar e a φ) :
    ∃ k : ℤ, block (window e k) = WordCheck.base.map Int.cast ∧ a k = 1-rStar ∧
      ∀ i ∈ Ico 1 16, a (k+(i:ℕ)) = 0 ∧ φ (k+i)-φ k = psi tStar i :=
  polar_rigidity reference H

#print axioms constructor_identity
#print axioms reference
#print axioms polar_unique
end
end A16
