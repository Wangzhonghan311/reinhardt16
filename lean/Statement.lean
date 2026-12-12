import Vertices

/- Standalone statement. Its type uses only Lean and Mathlib notions.
   The plane is ℂ, indices are cyclic, and both orientations are allowed. -/
namespace A16
open Real Finset
open scoped Fin.CommRing ComplexConjugate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

private lemma right_to_left {P : Fin 16 → ℂ} {s : ℝ}
    (hinj : Function.Injective P) (hs : ∀ i, ‖step16 P i‖=s)
    (hr : ∀ i j, det (step16 P i) (P j-P i) ≤ 0) :
    Left16 (reverse16 P) s := by
  have step (i : Fin 16) : step16 (reverse16 P) i = -step16 P (-i-1) := by
    unfold step16 reverse16
    rw [sub_add_cancel,neg_sub,show -(i+1) = -i-1 by ring]
  refine ⟨fun i j he => neg_injective (hinj he),fun i => ?_,fun i j => ?_⟩
  · rw [step,norm_neg,hs]
  · have hh := hr (-i-1) (-j)
    unfold step16 at hh
    rw [det_head,sub_add_cancel] at hh
    rw [step,step16,sub_add_cancel]
    unfold reverse16 det
    rw [Complex.neg_re,Complex.neg_im]
    unfold det at hh
    linarith

private lemma written_vec (j : ℕ) :
    (sin (j*tStar):ℂ)+(cos (j*tStar):ℂ)*Complex.I = vec j := by
  apply Complex.ext
  · rw [Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,Complex.I_re,
      vec_re]
    ring
  · rw [Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im,Complex.I_im,vec_im]
    ring

/-- A self-contained statement of the global result.  Reading the type
    requires no definitions introduced by this project. -/
theorem reinhardt_explicit :
    let root := fun c : ℝ => c ∈ Set.Ioo (0.9808:ℝ) 0.9809 ∧
      4096*c^12 - 2048*c^11 - 12288*c^10 + 6656*c^9 + 12800*c^8 - 7680*c^7
      - 4992*c^6 + 3680*c^5 + 192*c^4 - 592*c^3 + 192*c^2 - 14*c - 1 = 0
    (∃! c, root c) ∧ ∀ c, root c →
    let t := arccos c
    let s := √(2-2*c)
    let V := fun j : ℕ => (sin (j*t):ℂ)+(cos (j*t):ℂ)*Complex.I
    let J := fun z : ℂ => -conj z
    let w := V 1 - V 3 + V 4 - V 5
    let B : Fin 16 → ℂ :=
      ![0, J (V 1-V 2), J (V 1-V 3), J w, w+V 7, w+V 6, w+V 5, V 1,
        V 0, J (V 1), J (w+V 5), J (w+V 6), J (w+V 7), w, V 1-V 3, V 1-V 2]
    let D := fun P : Fin 16 → ℂ => Metric.diam (convexHull ℝ (Set.range P))
    let L := fun P : Fin 16 → ℂ => ∑ i, ‖P (i+1)-P i‖
    let area := fun (P : Fin 16 → ℂ) (i j : Fin 16) =>
      (P (i+1)-P i).re * (P j-P i).im - (P (i+1)-P i).im * (P j-P i).re
    Function.Injective B ∧ (∀ i, ‖B (i+1)-B i‖ = s) ∧
    (∀ i j, j ≠ i → j ≠ i+1 → 0 < area B i j) ∧
    D B = 1 ∧ L B = 16*s ∧
    ∀ P : Fin 16 → ℂ, Function.Injective P →
      (∃ d : ℝ, ∀ i, ‖P (i+1)-P i‖ = d) →
      ((∀ i j, 0 ≤ area P i j) ∨ (∀ i j, area P i j ≤ 0)) →
      D P ≤ 1 →
      L P ≤ 16*s ∧ (L P = 16*s ↔
        ∃ (k : Fin 16) (v : ℝ) (z : ℂ),
          (∀ i, P (k+i) = z+Complex.exp ((v:ℂ)*Complex.I)*B i) ∨
          (∀ i, P (k-i) = z+Complex.exp ((v:ℂ)*Complex.I)*B i)) := by
  intro root
  refine ⟨root_exists,?_⟩
  intro c hc
  have he : c=cStar := root_exists.unique hc root_spec
  subst c
  intro t s V J w B D L area
  have hV : V=vec := funext written_vec
  have hB : B=BA := by
    unfold B w
    rw [hV]
    funext i
    fin_cases i <;> rfl
  rw [hB]
  refine ⟨ba_left.distinct,ba_equal,fun i j h h' => ba_strict_support h h',
    diameter_BA,perimeter_BA,?_⟩
  rintro P hi ⟨d,hd⟩ ho hD
  have hp : Equilateral16 P d := by
    rcases ho with h|h
    · exact Or.inl ⟨hi,hd,h⟩
    · exact Or.inr (right_to_left hi hd h)
  obtain ⟨hle,heq⟩ := hp.maximum hD
  refine ⟨hle,fun h => ?_,fun h => ?_⟩
  · rcases heq.mp h with ⟨k,v,z,hk⟩|⟨k,v,z,hk⟩
    · exact ⟨k,v,z,Or.inl hk⟩
    · refine ⟨-k,v,z,Or.inr (fun i => ?_)⟩
      rw [show -k-i= -(k+i) by ring]
      exact hk i
  · obtain ⟨k,v,z,hk|hk⟩ := h
    · exact heq.mpr (Or.inl ⟨k,v,z,hk⟩)
    · apply heq.mpr
      refine Or.inr ⟨-k,v,z,fun i => ?_⟩
      rw [reverse16,show -(-k+i) = k-i by ring]
      exact hk i

#print axioms reinhardt_explicit
end
end A16
