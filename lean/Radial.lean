import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Proof of the radial budget. The input is a cyclic list of 16 polar
   vertices with the cosine-law and neighboring projection properties. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def chord (x : ℝ) : ℝ := 2 - 2 * cos x
def loss (p a b : ℝ) : ℝ := p * (a + b - a*b) - (a-b)^2

lemma chord_le {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (h : x ≤ y) :
    chord x ≤ chord y := by
  unfold chord
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi hx hy h]

lemma chord_lt {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (h : x < y) :
    chord x < chord y := by
  unfold chord
  linarith [Real.strictAntiOn_cos (show x ∈ Set.Icc (0:ℝ) π from ⟨hx, h.le.trans hy⟩)
    (show y ∈ Set.Icc (0:ℝ) π from ⟨hx.trans h.le,hy⟩) h]

lemma chord_interpolation {t u w : ℝ} (ht : 0 ≤ t) (hu : u ≤ π/2) (htu : t ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    chord (t+w*(u-t)) ≤ chord t + w*(chord u-chord t) := by
  have h := strictConcaveOn_cos_Icc.concaveOn.2
    (show t ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith, by linarith⟩)
    (show u ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith,hu⟩)
    (sub_nonneg.mpr hw') hw (sub_add_cancel 1 w)
  simp only [smul_eq_mul] at h
  rw [show (1-w)*t + w*u = t+w*(u-t) from by ring] at h
  unfold chord
  linarith

/-- Algebraic form of the strict secant comparison when T exceeds the
    exceptional radius deficit A. It also accounts for the product ab. -/
lemma secant_gap {p q A T a b : ℝ}
    (hp : 0.0383 < p) (hq : p ≤ q) (hq' : q < 1)
    (hA : 0 ≤ A) (hAT : A < T) (hT : T < 0.017)
    (href : p = (1-A)*q + A^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a+b ≤ T) (hx' : 0 < a+b) :
    (1-a)*(1-b)*(p+(a+b)/T*(q-p)) < p-(a-b)^2 := by
  have hpos : 0 < T := by linarith
  have h1 : 0 < q-T-A := by linarith
  have h2 : 0 < T-(q-p) := by
    nlinarith [mul_le_of_le_one_right hA hq'.le, sq_nonneg A]
  have h3 : 0 ≤ (T-(a+b))*(T-(q-p)) := mul_nonneg (by linarith) h2.le
  have h4 : 0 < (T-A)*(q-T-A) := mul_pos (by linarith) h1
  have h5 : (a+b)/T*(q-p) ≤ q-p :=
    mul_le_of_le_one_left (by linarith) ((div_le_one hpos).mpr hx)
  have h6 : 0 ≤ a*b*(4-(p+(a+b)/T*(q-p))) :=
    mul_nonneg (mul_nonneg ha hb) (by linarith)
  have hid : p-(a-b)^2 - (1-a)*(1-b)*(p+(a+b)/T*(q-p)) =
      (a+b)/T*((T-A)*(q-T-A)+(T-(a+b))*(T-(q-p))) +
      a*b*(4-(p+(a+b)/T*(q-p))) := by
    rw [href]
    field_simp
    ring
  apply sub_pos.mp
  rw [hid]
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hx' hpos) (add_pos_of_pos_of_nonneg h4 h3)) h6

lemma edge_strict {t u A T a b α : ℝ}
    (ht : 0 ≤ t) (hu : u ≤ π/2) (htu : t ≤ u)
    (hp : 0.0383 < chord t) (hq : chord u < 1)
    (hA : 0 ≤ A) (hAT : A < T) (hT : T < 0.017)
    (href : chord t = (1-A)*chord u + A^2)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : a+b ≤ T) (hx' : 0 < a+b)
    (hα : 0 ≤ α)
    (he : chord t = (a-b)^2 + (1-a)*(1-b)*chord α) :
    ((u-t)/T)*(a+b) < α - t := by
  have hpos : 0 < T := by linarith
  have hw : 0 < (a+b)/T := div_pos hx' hpos
  have hw' := (div_le_one hpos).mpr hx
  have hpq := chord_le ht (show u ≤ π by linarith) htu
  have h := secant_gap hp hpq hq hA hAT hT href ha hb hx hx'
  have hprod : 0 < (1-a)*(1-b) := mul_pos (by linarith) (by linarith)
  have hcomp : chord t + (a+b)/T*(chord u-chord t) < chord α := by
    apply (mul_lt_mul_iff_right₀ hprod).mp
    linarith
  have hlt := (chord_interpolation ht hu htu hw.le hw').trans_lt hcomp
  have hz : t+(a+b)/T*(u-t) ≤ π := by
    linarith [mul_le_of_le_one_left (sub_nonneg.mpr htu) hw']
  have hbnd : t+(a+b)/T*(u-t) < α := lt_of_not_ge fun hle =>
    (not_le_of_gt hlt) (chord_le hα hz hle)
  rw [show (u-t)/T*(a+b) = (a+b)/T*(u-t) from by ring]
  linarith

/-- Sharp budget derived from the coarse bound, step conditions and half-turn
    sum. This version works for any finite family with paired incident mass. -/
theorem sharp_budget {ι : Type} [Fintype ι] {t u A T : ℝ}
    (a b α : ι → ℝ) (ht : 0 ≤ t) (hu : u ≤ π/2) (htu : t ≤ u)
    (hp : 0.0383 < chord t) (hq : chord u < 1)
    (hA : 0 ≤ A) (hT : T < 0.017)
    (href : chord t = (1-A)*chord u + A^2)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, a i + b i ≤ T)
    (hmass : ∑ i, (a i+b i) = 2*T)
    (hsum : ∑ i, (α i-t) = 2*(u-t))
    (hα : ∀ i, t ≤ α i)
    (he : ∀ i, chord t = (a i-b i)^2 + (1-a i)*(1-b i)*chord (α i)) :
    T ≤ A := by
  by_contra! hAT
  have hpos : 0 < T := by linarith
  have pos (i : ι) (hi : 0 < a i+b i) : (u-t)/T*(a i+b i) < α i - t :=
    edge_strict ht hu htu hp hq hA hAT hT href (ha i) (hb i) (hx i) hi
      (ht.trans (hα i)) (he i)
  have weak (i : ι) (_ : i ∈ (univ : Finset ι)) :
      (u-t)/T*(a i+b i) ≤ α i - t := by
    rcases (add_nonneg (ha i) (hb i)).eq_or_lt with h|h
    · rw [← h, mul_zero]
      exact sub_nonneg.mpr (hα i)
    · exact (pos i h).le
  have hne : ∑ i, (a i+b i) ≠ 0 := by rw [hmass]; positivity
  obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hlt := sum_lt_sum weak ⟨j,hj,pos j (lt_of_le_of_ne (add_nonneg (ha j) (hb j)) (Ne.symm hj'))⟩
  rw [← mul_sum,hmass,hsum] at hlt
  field_simp at hlt
  linarith


lemma loss_lb {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ c)
    (hb' : b ≤ c) (hc : c < 1) (hp : 0.0383 < p) :
    (0.0383*(1-c/2)-c)*(a+b) ≤ loss p a b := by
  have h1 := mul_le_mul_of_nonneg_right ha' hb
  have h2 := mul_le_mul_of_nonneg_left hb' ha
  have h3 : (a-b)^2 ≤ c*(a+b) := by
    nlinarith [mul_le_mul_of_nonneg_right ha' ha, mul_le_mul_of_nonneg_right hb' hb,
      mul_nonneg ha hb]
  have h4 : 0 ≤ a+b-a*b := by nlinarith [mul_le_of_le_one_left hb (ha'.trans hc.le)]
  have h5 := mul_le_mul_of_nonneg_right hp.le h4
  unfold loss
  linarith only [h1,h2,h3,h5]

lemma loss_eq {a b t α : ℝ}
    (he : chord t = (a-b)^2+(1-a)*(1-b)*chord α) :
    loss (chord t) a b = (1-a)*(1-b)*(chord α-chord t) := by
  unfold loss
  linear_combination he

lemma angle_floor {a b t α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 0.037)
    (hb' : b ≤ 0.037) (ht : t ≤ π) (hα : 0 ≤ α) (hp : 0.0383 < chord t)
    (he : chord t = (a-b)^2+(1-a)*(1-b)*chord α) : t ≤ α := by
  have h := loss_lb ha hb ha' hb' (by norm_num) hp
  rw [loss_eq he] at h
  by_contra! hx
  have hn := mul_neg_of_pos_of_neg (show 0 < (1-a)*(1-b) from
    mul_pos (by linarith) (by linarith)) (sub_neg.mpr (chord_lt hα ht hx))
  linarith

lemma chord_slope {α t : ℝ} (ht : 0 ≤ t) (hl : t ≤ α) (hu : α ≤ 0.198)
    (hs : 0.195 ≤ sin t) :
    0.39*(α-t) ≤ chord α-chord t ∧ chord α-chord t ≤ 0.396*(α-t) := by
  rcases hl.eq_or_lt with h|h
  · subst α
    simp
  have hd (x : ℝ) : HasDerivAt chord (2*sin x) x := by
    have hh := ((hasDerivAt_cos x).const_mul 2).const_sub 2
    rw [show -(2 * -sin x) = 2 * sin x by ring] at hh
    exact hh
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope chord (fun x => 2*sin x) h
    (fun x _ => (hd x).continuousAt.continuousWithinAt) (fun x _ => hd x)
  have hdiff := (eq_div_iff (sub_pos.mpr h).ne').mp hc'
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ t by linarith [Real.pi_gt_three])
    (show c ≤ π/2 by linarith [hc.2,Real.pi_gt_three]) hc.1.le
  have h2 := Real.sin_le (ht.trans hc.1.le)
  rw [← hdiff]
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hl),
    mul_le_mul_of_nonneg_right (by linarith [hc.2]) (sub_nonneg.mpr hl)⟩

lemma cos_near {α : ℝ} (hl : 0 ≤ α) (hu : α ≤ 0.198) : 0.98 < cos α := by
  have h1 := Real.abs_sin_le_abs (x:=α/2)
  rw [abs_of_nonneg (show 0 ≤ α/2 by linarith)] at h1
  have h2 : sin (α/2)^2 ≤ (0.099:ℝ)^2 := by
    have h3 : |sin (α/2)| ≤ 0.099 := by linarith
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (show (0:ℝ) ≤ 0.099 by norm_num)])
  have h4 := Real.cos_two_mul' (α/2)
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)] at h4
  nlinarith [Real.sin_sq_add_cos_sq (α/2)]

lemma adjacent_cap {a b α p : ℝ}
    (ha : a ≤ 0.037) (hb : 0 ≤ b) (hb' : b ≤ a) (hp : 0.0383 < p)
    (hl : 0 ≤ α) (hu : α ≤ 0.198) (hneigh : (1-b)*cos α ≤ 1-a)
    (hg : loss p a b < 0.000503) : a < 0.023 := by
  have hd := mul_lt_mul_of_pos_left (cos_near hl hu) (show 0 < 1-b by linarith)
  have hd' : a-b < 0.02 := by linarith
  by_contra! h
  have hb0 : 0.003 ≤ b := by linarith
  have hsum : 0.023+0.003-0.023*0.003 ≤ a+b-a*b := by
    nlinarith [mul_le_mul_of_nonneg_right hb0 (show 0 ≤ 1-a by linarith)]
  have hsq : (a-b)^2 ≤ (0.02:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ 0.02-(a-b) by linarith) (show 0 ≤ 0.02+(a-b) by linarith)]
  have hcmp := mul_le_mul hp.le hsum (by norm_num) (by linarith)
  unfold loss at hg
  linarith

lemma small_incursion {a b t α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ 0.0081) (hb' : b ≤ 0.0081)
    (ht : 0 ≤ t) (hl : t ≤ α) (hu : α ≤ 0.198) (hs : 0.195 ≤ sin t)
    (hp : chord t ≤ 0.0385)
    (he : chord t = (a-b)^2+(1-a)*(1-b)*chord α) :
    α-t ≤ 0.11*(a+b) := by
  have hslope := (chord_slope ht hl hu hs).1
  have hprod : (1-0.0081:ℝ)^2 ≤ (1-a)*(1-b) := by
    rw [pow_two]
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have h := mul_le_mul hprod hslope (by linarith) (by linarith)
  rw [← loss_eq he] at h
  unfold loss at h
  have hk := mul_le_mul hp (show a+b-a*b ≤ a+b by nlinarith) (by
    nlinarith [mul_le_of_le_one_left hb (show a ≤ 1 by linarith)]) (by norm_num)
  linarith [sq_nonneg (a-b)]


/-- Full polar estimate, on an indexed half-boundary including subdivisions.
    The neighboring disjunction is the radial projection of the chord test.
    The reference angle u is t+S/2, not the upper bound t+S. -/
theorem radial_concentration (a α : Fin 16 → ℝ) {t u A : ℝ}
    (ht : 0 ≤ t) (htu : t ≤ u) (htop : t+2*(u-t) ≤ 0.198)
    (hsum0 : 2*(u-t) < 0.00127) (hs : 0.195 ≤ sin t)
    (hp : 0.0383 < chord t) (hp' : chord t < 0.0385)
    (hA : 0 ≤ A) (hA' : A < 0.0081)
    (href : chord t = (1-A)*chord u + A^2)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 0.037)
    (hα : ∀ i, 0 ≤ α i)
    (hsum : ∑ i, (α i-t) = 2*(u-t))
    (he : ∀ i, chord t = (a i-a (i+1))^2 + (1-a i)*(1-a (i+1))*chord (α i))
    (hneigh : ∀ i, (1-a (i+1))*cos (α i) ≤ 1-a i ∨
      (1-a (i-1))*cos (α (i-1)) ≤ 1-a i) :
    (∑ i, a i) ≤ A ∧ ∀ i, t ≤ α i ∧ α i-t ≤ 0.11*(a i+a (i+1)) := by
  have low (i) := angle_floor (ha i) (ha (i+1)) (ha' i) (ha' (i+1))
    (show t ≤ π by linarith [Real.pi_gt_three]) (hα i) hp (he i)
  have excess (i) : α i-t ≤ 2*(u-t) := by
    rw [← hsum]
    exact single_le_sum (f:=fun j => α j-t) (fun j _ => sub_nonneg.mpr (low j)) (mem_univ i)
  have high (i) : α i ≤ 0.198 := by linarith [excess i]
  have g (i) : loss (chord t) (a i) (a (i+1)) ≤ 0.396*(α i-t) := by
    rw [loss_eq (he i)]
    have hh := chord_slope ht (low i) (high i) hs
    have hmul : (1-a i)*(1-a (i+1)) ≤ 1 := by
      apply (mul_le_of_le_one_left (by linarith [ha' (i+1)]) (by linarith [ha i])).trans
      linarith [ha (i+1)]
    exact (mul_le_of_le_one_left (by linarith [hh.1,low i]) hmul).trans hh.2
  have g' (i) : loss (chord t) (a i) (a (i+1)) < 0.000503 := by
    linarith [g i,excess i]
  obtain ⟨m,_,hmax⟩ := exists_max_image univ a univ_nonempty
  have cap : a m < 0.023 := by
    rcases hneigh m with hn|hn
    · exact adjacent_cap (ha' m) (ha _) (hmax _ (mem_univ _)) hp (hα _) (high _) hn (g' m)
    · have hm := g' (m-1)
      rw [sub_add_cancel,show loss (chord t) (a (m-1)) (a m) =
          loss (chord t) (a m) (a (m-1)) from by unfold loss; ring] at hm
      exact adjacent_cap (ha' m) (ha _) (hmax _ (mem_univ _)) hp (hα _) (high _) hn hm
  have small (i) := ((hmax i (mem_univ i)).trans cap.le)
  have hmass : ∑ i, (a i+a (i+1)) = 2*∑ i, a i := by
    have perm : ∑ i, a (i+1) = ∑ i, a i := Equiv.sum_comp (Equiv.addRight (1 : Fin 16)) a
    rw [sum_add_distrib,perm,two_mul]
  have coarse : ∑ i, a i < 0.017 := by
    have h := sum_le_sum (s:=univ) (fun i _ =>
      (loss_lb (ha i) (ha (i+1)) (small i) (small (i+1)) (by norm_num) hp).trans (g i))
    rw [← mul_sum, ← mul_sum, hsum, hmass] at h
    linarith
  have pair (i : Fin 16) : a i + a (i+1) ≤ ∑ j, a j := by
    have h := sum_le_sum_of_subset_of_nonneg (f:=a) (subset_univ ({i,i+1}:Finset (Fin 16)))
      (fun j _ _ => ha j)
    rwa [sum_pair (by simp : i ≠ i+1)] at h
  have hq : chord u < 1 := by
    by_contra! hq'
    have hm := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 1-A by linarith)
    linarith [sq_nonneg A]
  have budget := sharp_budget a (fun i => a (i+1)) α ht
    (show u ≤ π/2 by linarith [Real.pi_gt_three]) htu hp hq hA coarse href ha
    (fun i => ha (i+1)) pair hmass hsum low he
  have eqcap (i) : a i ≤ 0.0081 :=
    ((single_le_sum (f:=a) (fun j _ => ha j) (mem_univ i)).trans budget).trans hA'.le
  exact ⟨budget, fun i => ⟨low i,small_incursion (ha i) (ha _) (eqcap i) (eqcap _)
    ht (low i) (high i) hs hp'.le (he i)⟩⟩

#print axioms sharp_budget
#print axioms radial_concentration
end
end A16
