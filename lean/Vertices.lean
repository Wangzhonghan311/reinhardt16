import Strict
import Mathlib.Analysis.Normed.Module.Convex

/- Main entry point.  The hypotheses use only 16 distinct vertices,
   equal lengths, supporting half-planes and the metric diameter of the
   convex hull. The labeling can run in either direction. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def reverse16 (P : Fin 16 → ℂ) (i : Fin 16) := P (-i)

def Equilateral16 (P : Fin 16 → ℂ) (s : ℝ) : Prop :=
  Left16 P s ∨ Left16 (reverse16 P) s

def diameter16 (P : Fin 16 → ℂ) := Metric.diam (convexHull ℝ (Set.range P))
def perimeter16 (P : Fin 16 → ℂ) := ∑ i, ‖P (i+1)-P i‖

def Direct (P Q : Fin 16 → ℂ) : Prop :=
  ∃ (k : Fin 16) (v : ℝ) (z : ℂ), ∀ i, P (k+i) = z + unit v*Q i

def Copy (P Q : Fin 16 → ℂ) : Prop := Direct P Q ∨ Direct (reverse16 P) Q

variable {P Q : Fin 16 → ℂ} {s : ℝ}

lemma diameter_vertices : diameter16 P = Metric.diam (Set.range P) :=
  convexHull_diam _

lemma vertices_small : diameter16 P ≤ 1 ↔ Small (repeat16 P) := by
  rw [diameter_vertices]
  constructor
  · intro h i j
    rw [← dist_eq_norm]
    exact (Metric.dist_le_diam_of_mem (Set.finite_range P).isBounded
      ⟨(i:Fin 16),rfl⟩ ⟨(j:Fin 16),rfl⟩).trans h
  · intro h
    apply Metric.diam_le_of_forall_dist_le zero_le_one
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [dist_eq_norm,← repeat_val P i,← repeat_val P j]
    exact h _ _

lemma perimeter_vertices (P : Fin 16 → ℂ) : perimeter16 P = perimeter (repeat16 P) := by
  change ∑ i, ‖step16 P i‖ = ∑ i ∈ range 16, ‖edge (repeat16 P) i‖
  rw [sum_range]
  simp only [repeat_step,Int.cast_natCast,Fin.cast_val_eq_self]

lemma rev_diameter (P : Fin 16 → ℂ) : diameter16 (reverse16 P) = diameter16 P := by
  have hr : Set.range (reverse16 P) = Set.range P := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨-i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨-i,by simp [reverse16]⟩
  rw [diameter16,hr]; rfl

lemma rev_perimeter (P : Fin 16 → ℂ) : perimeter16 (reverse16 P) = perimeter16 P := by
  let σ : Equiv.Perm (Fin 16) :=
    ⟨(fun i => -i-1),(fun i => -i-1),fun i => by dsimp; ring,fun i => by dsimp; ring⟩
  have h (i : Fin 16) : ‖reverse16 P (i+1)-reverse16 P i‖ = ‖P (σ i+1)-P (σ i)‖ := by
    change ‖P (-(i+1))-P (-i)‖ = ‖P (-i-1+1)-P (-i-1)‖
    rw [sub_add_cancel,show -(i+1) = -i-1 by ring,norm_sub_rev]
  exact (sum_congr rfl fun i _ => h i).trans (Equiv.sum_comp σ (fun i => ‖P (i+1)-P i‖))

lemma Direct.length (H : Direct P Q) : perimeter16 P = perimeter16 Q := by
  obtain ⟨k,v,z,h⟩ := H
  unfold perimeter16
  rw [← Equiv.sum_comp (Equiv.addLeft k) (fun i => ‖P (i+1)-P i‖)]
  refine sum_congr rfl fun i _ => ?_
  change ‖P (k+i+1)-P (k+i)‖ = _
  rw [add_assoc,h,h,add_sub_add_left_eq_sub,← mul_sub,norm_mul,norm_unit,one_mul]

lemma Copy.length (H : Copy P Q) : perimeter16 P = perimeter16 Q := by
  rcases H with h|h
  · exact h.length
  · exact (rev_perimeter P).symm.trans h.length

lemma direct_of_repeat (H : Congruent (repeat16 P) (repeat16 Q)) : Direct P Q := by
  obtain ⟨k,v,z,h⟩ := H
  refine ⟨(k:Fin 16),v,z,fun i => ?_⟩
  have hh := h i.val
  rwa [repeat_val,repeat16,Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self] at hh

theorem diameter_BA : diameter16 BA = 1 := by
  apply le_antisymm
  · rw [vertices_small,ba_repeat]; exact ba_small
  · rw [diameter_vertices]
    have h : dist (BA 8) (BA 0) ≤ Metric.diam (Set.range BA) :=
      Metric.dist_le_diam_of_mem (Set.finite_range BA).isBounded ⟨8,rfl⟩ ⟨0,rfl⟩
    rw [dist_eq_norm] at h
    change ‖binganeAudet 8-binganeAudet 0‖ ≤ _ at h
    rwa [ba_unit] at h

theorem perimeter_BA : perimeter16 BA = 16*side := by
  rw [perimeter_vertices,ba_repeat,ba_convex.length]

theorem Left16.maximum (H : Left16 P s) (h : diameter16 P ≤ 1) :
    perimeter16 P ≤ 16*side ∧ (perimeter16 P = 16*side → Direct P BA) := by
  have hm := maximum_and_equality H.traversal (vertices_small.mp h)
  rw [perimeter_vertices]
  refine ⟨hm.1,fun he => direct_of_repeat ?_⟩
  rw [ba_repeat]
  exact hm.2.mp he

theorem Equilateral16.maximum (H : Equilateral16 P s) (h : diameter16 P ≤ 1) :
    perimeter16 P ≤ 16*side ∧ (perimeter16 P = 16*side ↔ Copy P BA) := by
  have aux : perimeter16 P ≤ 16*side ∧ (perimeter16 P = 16*side → Copy P BA) := by
    rcases H with hl|hr
    · have a := hl.maximum h
      exact ⟨a.1,fun he => Or.inl (a.2 he)⟩
    · have a := hr.maximum (by rwa [rev_diameter])
      rw [rev_perimeter] at a
      exact ⟨a.1,fun he => Or.inr (a.2 he)⟩
  exact ⟨aux.1,aux.2,fun hc => hc.length.trans perimeter_BA⟩

/-- Finite vertices, either orientation. This is the main theorem. -/
theorem reinhardt16 :
    Equilateral16 BA side ∧ diameter16 BA = 1 ∧ perimeter16 BA = 16*side ∧
    ∀ (P : Fin 16 → ℂ) (s : ℝ), Equilateral16 P s → diameter16 P ≤ 1 →
      perimeter16 P ≤ 16*side ∧ (perimeter16 P = 16*side ↔ Copy P BA) :=
  ⟨Or.inl ba_left,diameter_BA,perimeter_BA,fun _ _ => Equilateral16.maximum⟩

theorem greatest_perimeter :
    IsGreatest {L : ℝ | ∃ (P : Fin 16 → ℂ) (s : ℝ), Equilateral16 P s ∧
      diameter16 P ≤ 1 ∧ perimeter16 P = L} (16*√(2-2*cStar)) := by
  refine ⟨⟨BA,side,Or.inl ba_left,diameter_BA.le,perimeter_BA⟩,?_⟩
  rintro _ ⟨P,s,h,hd,rfl⟩
  exact (h.maximum hd).1

#print axioms reinhardt16
#print axioms greatest_perimeter
end
end A16
