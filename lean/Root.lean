import Polar

/- Exact isolation of the algebraic parameter, including an enclosure
   of the perimeter. All decimals below are real rational literals. -/
namespace A16
open Real
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

def poly (c : ℝ) : ℝ :=
  4096*c^12 - 2048*c^11 - 12288*c^10 + 6656*c^9 + 12800*c^8 - 7680*c^7
  - 4992*c^6 + 3680*c^5 + 192*c^4 - 592*c^3 + 192*c^2 - 14*c - 1

private def shifted (x : ℝ) : ℝ :=
  1378.09497698728687960064*x^2 + 20524.39148442608992256*x^3 +
  130163.845704724774912*x^4 + 446634.50923425071104*x^5 +
  929985.220843667456*x^6 + 1243929.8239102976*x^7 +
  1092515.4271232*x^8 + 626181.07904*x^9 + 225265.2544*x^10 +
  46120.96*x^11 + 4096*x^12

lemma poly_strict : StrictMonoOn poly (Set.Ici 0.98) := by
  have ident (c : ℝ) : poly c = -0.011868830781626577321984 +
      13.7059561396686557282304*(c-0.98) + shifted (c-0.98) := by
    unfold poly shifted
    ring
  intro x hx y _ h
  have h₁ : 0 ≤ x-0.98 := sub_nonneg.mpr hx
  have h₂ : 0 ≤ y-0.98 := by linarith
  have h₃ : x-0.98 < y-0.98 := by linarith
  have h₄ : shifted (x-0.98) ≤ shifted (y-0.98) := by
    unfold shifted
    gcongr
  rw [ident,ident]
  linarith

theorem root_exists : ∃! c, c ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧ poly c = 0 := by
  have hlo : poly 0.9808 < 0 := by norm_num [poly]
  have hhi : 0 < poly 0.9809 := by norm_num [poly]
  have hc : Continuous poly := by unfold poly; fun_prop
  obtain ⟨c,⟨hl,hu⟩,he⟩ := intermediate_value_Icc (by norm_num : (0.9808:ℝ) ≤ 0.9809)
    hc.continuousOn (show 0 ∈ Set.Icc (poly 0.9808) (poly 0.9809) from ⟨hlo.le,hhi.le⟩)
  have hc₁ : 0.9808 < c := hl.lt_of_ne (by intro h; rw [h,he] at hlo; exact lt_irrefl _ hlo)
  have hc₂ : c < 0.9809 := hu.lt_of_ne (by intro h; rw [← h,he] at hhi; exact lt_irrefl _ hhi)
  refine ⟨c,⟨⟨hc₁,hc₂⟩,he⟩,?_⟩
  rintro d ⟨⟨hd,_⟩,hd0⟩
  exact poly_strict.injOn (show 0.98 ≤ d by linarith) (show 0.98 ≤ c by linarith)
    (hd0.trans he.symm)

def cStar : ℝ := root_exists.exists.choose
def tStar : ℝ := arccos cStar
def side : ℝ := √(2-2*cStar)

lemma root_spec : cStar ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧ poly cStar = 0 :=
  root_exists.exists.choose_spec

lemma root_isolate :
    0.9808007223804781715147000791153606763431923196236560386965962158846959634666345255644523593842420117570605185826569271477755991576 < cStar ∧
    cStar < 0.9808007223804781715147000791153606763431923196236560386965962158846959634666345255644523593842420117570605185826569271477755991577 := by
  have hc : cStar ∈ Set.Ici (0.98:ℝ) := show 0.98 ≤ cStar by linarith [root_spec.1.1]
  constructor
  · apply (poly_strict.lt_iff_lt (by norm_num : _ ∈ Set.Ici _) hc).mp
    rw [root_spec.2]
    norm_num [poly]
  · apply (poly_strict.lt_iff_lt hc (by norm_num : _ ∈ Set.Ici _)).mp
    rw [root_spec.2]
    norm_num [poly]

theorem perimeter_bracket :
    3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997858 < 16 * side ∧
    16 * side < 3.135287888088616366393736828122257700373794430424413848424528355330621292721269389513997859 := by
  unfold side
  constructor
  · rw [← div_lt_iff₀' (by norm_num : (0:ℝ) < 16), Real.lt_sqrt (by norm_num)]
    linarith only [root_isolate.2]
  · rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 16), Real.sqrt_lt' (by norm_num)]
    linarith only [root_isolate.1]

lemma cos_tStar : cos tStar = cStar := Real.cos_arccos
  (by linarith [root_spec.1.1]) (by linarith [root_spec.1.2])

lemma side_pos : 0.19595 < side := by
  unfold side
  rw [Real.lt_sqrt (by norm_num)]
  linarith only [root_isolate.2]

lemma side_sq : side^2 = chord tStar := by
  unfold side chord
  rw [cos_tStar, Real.sq_sqrt (by linarith [root_spec.1.2])]

lemma angle_bracket :
    0.19627037213032 < tStar ∧ tStar < 0.19627037213033 := by
  have ha := Real.abs_cos_sub_sum_range_le (by norm_num : |(0.19627037213032:ℝ)| ≤ 1) 7
  have hb := Real.abs_cos_sub_sum_range_le (by norm_num : |(0.19627037213033:ℝ)| ≤ 1) 7
  norm_num [Finset.sum_range_succ,abs_le] at ha hb
  have ht : tStar ∈ Set.Icc (0:ℝ) π := ⟨arccos_nonneg _,arccos_le_pi _⟩
  constructor
  · apply (Real.strictAntiOn_cos.lt_iff_gt ht
      (show (0.19627037213032:ℝ) ∈ Set.Icc 0 π from ⟨by norm_num,by linarith [pi_gt_three]⟩)).mp
    rw [cos_tStar]; linarith only [ha.1,root_isolate.2]
  · apply (Real.strictAntiOn_cos.lt_iff_gt
      (show (0.19627037213033:ℝ) ∈ Set.Icc 0 π from ⟨by norm_num,by linarith [pi_gt_three]⟩) ht).mp
    rw [cos_tStar]; linarith only [hb.2,root_isolate.1]

#print axioms root_exists
#print axioms perimeter_bracket
#print axioms angle_bracket
end
end A16
