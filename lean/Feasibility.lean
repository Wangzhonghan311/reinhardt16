import ReferenceEdges

/- Feasibility in every direction from the sorted half-boundary of the
   reference. In particular, no list of numerical distances is assumed. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def refBoundary (k : ℤ) : ℂ := (pm (k/16):ℂ)*qRef (k:Fin 16).val
def refTangent := turns π (fun i : Fin 16 => refDir i.val)

lemma refBoundary_anti (k : ℤ) : refBoundary (k+16) = -refBoundary k := by
  unfold refBoundary
  rw [cast16,show (k+16)/16=k/16+1 by omega,pm_next,Complex.ofReal_neg,neg_mul]

lemma refBoundary_first (j : ℕ) (hj : j ≤ 16) : refBoundary j = qRef j := by
  rcases hj.eq_or_lt with rfl|h
  · norm_num [refBoundary,pm,qRef,Fin.val_intCast]
  · unfold refBoundary
    rw [show (j:ℤ)/16=0 by omega,Int.cast_natCast,Fin.val_natCast,Nat.mod_eq_of_lt h]
    simp [pm]

theorem reference_tangent : Tangent refTangent refBoundary := by
  have h₁ : refDir 15 ≤ refDir 0+π := by
    norm_num [refDir]
    linarith [beta_bounds.1]
  have ht : ∀ i, refTangent (i+16) = refTangent i + π := turns_shift _ _
  refine ⟨turns_mono pi_pos refDir_strict.monotone h₁,
    ht,refBoundary_anti,?_,fun k => ?_⟩
  · let P (i : ℤ) := refBoundary (i+1)-refBoundary i = (side:ℂ)*unit (refTangent i)
    have hp (i : ℤ) : P (i+16)=P i := by
      unfold P
      rw [show i+16+1=i+1+16 by ring,refBoundary_anti,refBoundary_anti,ht,unit_pi_add,
        mul_neg,← neg_sub',neg_inj]
    intro i
    change P i
    rw [← per_val hp i]
    let j := (i:Fin 16)
    change refBoundary ((j.val:ℤ)+1)-refBoundary j.val = (side:ℂ)*unit (refTangent j.val)
    rw [← Nat.cast_succ,refBoundary_first _ (by omega),refBoundary_first _ (by omega),
      refTangent,turns_first]
    exact qRef_step _ j.isLt
  · rw [refBoundary,norm_mul,Complex.norm_real,Real.norm_eq_abs,pm_abs,one_mul]
    exact qRef_disk _

lemma Tangent.half_variation {b : ℤ → ℝ} {q : ℤ → ℂ}
    (H : Tangent b q) (x : ℝ) :
    ∑ i ∈ range 16, |Y x (q (i+1)-q i)| ≤ 2 := by
  let f (i : ℤ) := |Y x (q (i+1)-q i)|
  have hp (i : ℤ) : f (i+16)=f i := by
    unfold f
    rw [show i+16+1=i+1+16 by ring,H.anti,H.anti,← neg_sub',Y_neg,abs_neg]
  obtain ⟨k,hk,hl⟩ := cut_at H.ordered H.turn pi_pos x
  have hpos (i : ℕ) (hi : i ∈ range 16) : 0 ≤ Y x (q (k+i+1)-q (k+i)) := by
    rw [H.step,Y_scale,Y_unit]
    have hn := mem_range.mp hi
    have hlo := H.ordered (show k ≤ k+(i:ℤ) by omega)
    have hup := H.ordered (show k+(i:ℤ) ≤ k-1+16 by omega)
    rw [H.turn] at hup
    exact mul_nonneg (by linarith [side_pos])
      (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  change ∑ i ∈ range 16, f i ≤ 2
  rw [← periodic_sum f hp k]
  have he : ∑ i ∈ range 16, f (k+i) = ∑ i ∈ range 16, Y x (q (k+i+1)-q (k+i)) :=
    sum_congr rfl (fun i hi => abs_of_nonneg (hpos i hi))
  rw [he,← Y_sum,sum_diff,Nat.cast_ofNat,H.anti,Y_sub,Y_neg]
  linarith [(abs_le.mp ((Y_bound x (q k)).trans (H.disk k))).1]

theorem reference_small {p : ℤ → ℂ} (hc : ∀ i, p (i+16)=p i) (hm : Matches p 0) :
    Small p := by
  obtain ⟨σ,hσ⟩ := hm
  apply small_of_variation hc
  intro x
  have h := reference_tangent.half_variation x
  unfold variation
  rw [sum_range,← Equiv.sum_comp σ (fun i : Fin 16 => |Y x (edge p i.val)|)]
  rw [sum_range] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [hσ,unit_zero,one_mul,signedRef,Y_scale,abs_mul,label_abs _ i.isLt,one_mul,
    ← Nat.cast_succ,refBoundary_first _ (by omega),refBoundary_first _ (by omega)]

#print axioms reference_tangent
#print axioms reference_small
end
end A16
