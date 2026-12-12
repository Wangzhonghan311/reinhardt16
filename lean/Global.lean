import BinganeAudet

namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def perimeter (p : ℤ → ℂ) : ℝ := ∑ i ∈ range 16, ‖p (i+1)-p i‖

theorem Convex16.length {p : ℤ → ℂ} {s : ℝ} (H : Convex16 p s) :
    perimeter p = 16*s := by
  obtain ⟨hs,a,h⟩ := H
  change (∑ i ∈ range 16, ‖edge p i‖) = 16*s
  simp only [h.step,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_unit,
    abs_of_pos hs,mul_one,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]

theorem Congruent.length {p q : ℤ → ℂ} (H : Congruent p q)
    (hc : ∀ i, p (i+16)=p i) : perimeter p = perimeter q := by
  obtain ⟨k,v,z,h⟩ := H
  have he (i : ℤ) : ‖edge p (k+i)‖ = ‖edge q i‖ := by
    unfold edge
    rw [add_assoc,h,h,add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_unit,one_mul]
  change (∑ i ∈ range 16, ‖edge p i‖) = ∑ i ∈ range 16, ‖edge q i‖
  rw [← periodic_sum (fun i => ‖edge p i‖) (fun i => by rw [edge_per hc]) k]
  exact sum_congr rfl fun i _ => he i

theorem maximum_and_equality {p : ℤ → ℂ} {s : ℝ} (hp : Convex16 p s) (hd : Small p) :
    perimeter p ≤ 16*side ∧ (perimeter p = 16*side ↔ Congruent p binganeAudet) := by
  constructor
  · rw [hp.length]
    exact mul_le_mul_of_nonneg_left (side_bound hp hd) (by norm_num)
  constructor
  · intro he
    rw [hp.length] at he
    have hs : s=side := by linarith
    subst s
    obtain ⟨v,hm⟩ := (maximal_forces_reference hp hd le_rfl).2
    exact congruent_of_matches hp ba_convex hm ba_matches
  · intro he
    obtain ⟨_,a,h⟩ := hp
    exact (he.length h.closed).trans ba_convex.length

/-- The complete theorem for periodic vertices with a nondecreasing
    tangent lift, including all ties. The diameter is tested on vertices. -/
theorem global_optimality :
    Convex16 binganeAudet side ∧ Small binganeAudet ∧
    ‖binganeAudet 8-binganeAudet 0‖ = 1 ∧ perimeter binganeAudet = 16*side ∧
    ∀ (p : ℤ → ℂ) (s : ℝ), Convex16 p s → Small p →
      perimeter p ≤ 16*side ∧ (perimeter p = 16*side ↔ Congruent p binganeAudet) :=
  ⟨ba_convex,ba_small,ba_unit,ba_convex.length,fun _ _ => maximum_and_equality⟩

#print axioms global_optimality
end
end A16
