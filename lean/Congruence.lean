import Polygon

/- For a convex traversal the edge multiset determines the vertices
   up to a translation and choice of the first vertex, including ties. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def Matches (p : ℤ → ℂ) (v : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 16), ∀ i : Fin 16, edge p (σ i).val = unit v*signedRef i.val

lemma unit_inj_window {x y d : ℝ} (hx : x ∈ Set.Ico d (d+2*π))
    (hy : y ∈ Set.Ico d (d+2*π)) (he : unit x = unit y) : x=y := by
  have h : unit (x-y) = 1 := by
    rw [sub_eq_add_neg,unit_add,he,← unit_add,add_neg_cancel,unit_zero]
  have hh := unit_chord (x-y)
  rw [h,sub_self,norm_zero,eq_comm,abs_eq_zero] at hh
  have hs : sin ((x-y)/2) = 0 := by linarith
  have hzero := (sin_eq_zero_iff_of_lt_of_lt
    (show -π < (x-y)/2 by linarith [hx.1,hy.2]) (by linarith [hy.1,hx.2])).mp hs
  linarith

lemma sorted_cut {a : ℤ → ℝ} (ha : Monotone a) (h : ∀ i, a (i+16) = a i+2*π)
    (x : ℝ) : ∃ k : ℤ, ∀ i : Fin 16, a (k+i.val) ∈ Set.Ico x (x+2*π) := by
  obtain ⟨k,hk,hk'⟩ := cut_at ha h (by linarith [pi_gt_three]) x
  refine ⟨k,fun i => ⟨hk.trans (ha (by omega)),?_⟩⟩
  have hh := ha (show k+(i.val:ℤ) ≤ k-1+16 by omega)
  rw [h] at hh
  linarith

lemma vertices_of_edges {p q : ℤ → ℂ} {k l : ℤ} {v : ℝ}
    (h : ∀ i : ℤ, edge p (k+i) = unit v*edge q (l+i)) :
    Congruent p q := by
  let D (i : ℤ) := p (k+i)-unit v*q (l+i)
  have he (i : ℤ) : D (i+1) = D i := by
    have hi := h i
    unfold edge at hi
    unfold D
    rw [← add_assoc,← add_assoc l]
    linear_combination hi
  have hd (i : ℤ) : D i = D 0 := by
    induction i using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [he,ih]
    | pred i ih => rw [← he (-(i:ℤ)-1),sub_add_cancel,ih]
  refine ⟨k-l,v,D 0,fun i => ?_⟩
  rw [← hd (i-l)]
  unfold D
  rw [add_sub_cancel,sub_add_cancel,show k-l+i=k+(i-l) by ring]

theorem Traversal.congruent {p q : ℤ → ℂ} {s : ℝ} {a b : ℤ → ℝ}
    (H : Traversal p s a) (J : Traversal q s b) (hs : 0 < s) (v : ℝ)
    (σ : Equiv.Perm (Fin 16)) (h : ∀ i : Fin 16, edge p i.val = unit v*edge q (σ i).val) :
    Congruent p q := by
  obtain ⟨k,hk⟩ := sorted_cut H.ordered H.full v
  obtain ⟨l,hl⟩ := sorted_cut J.ordered J.full 0
  let τ := ((shiftIndex k).trans σ).trans (shiftIndex l).symm
  let f (i : Fin 16) := v+b (l+i.val)
  let g (i : Fin 16) := a (k+i.val)
  have reindex (i : Fin 16) : edge p (k+i.val) = unit v * edge q (l+(τ i).val) := by
    rw [← shift_val (edge_per H.closed), h, ← shift_val (edge_per J.closed)]
    simp only [τ,Equiv.trans_apply,Equiv.apply_symm_apply]
  have eq : g = f ∘ τ := by
    funext i
    refine unit_inj_window (hk i) ?_ ?_
    · have hh := hl (τ i)
      change v + b (l+(τ i).val) ∈ Set.Ico v (v+2*π)
      constructor <;> linarith [hh.1,hh.2]
    · have hstep := reindex i
      rw [H.step,J.step,mul_left_comm (unit v),← unit_add] at hstep
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne') hstep
  have hm : Monotone f := by
    intro i j hij
    exact add_le_add le_rfl (J.ordered (by omega))
  have hm' : Monotone g := by
    intro i j hij
    exact H.ordered (by omega)
  have hg : g=f := by
    rw [eq]
    exact Tuple.unique_monotone (τ:=Equiv.refl (Fin 16)) (eq ▸ hm') hm
  apply vertices_of_edges (k:=k) (l:=l) (v:=v)
  intro j
  rw [← per_cast (edge_per H.closed) k j,← per_cast (edge_per J.closed) l j,H.step,J.step,
    mul_left_comm (unit v),← unit_add]
  have he := congrFun hg (j:Fin 16)
  exact congrArg (fun x => (s:ℂ)*unit x) he

theorem congruent_of_matches {p q : ℤ → ℂ} {s v : ℝ}
    (hp : Convex16 p s) (hq : Convex16 q s) (hm : Matches p v) (hn : Matches q 0) :
    Congruent p q := by
  obtain ⟨hs,a,H⟩ := hp
  obtain ⟨_,b,J⟩ := hq
  obtain ⟨σ,hσ⟩ := hm
  obtain ⟨τ,hτ⟩ := hn
  apply H.congruent J hs v (σ.symm.trans τ)
  intro i
  have hh := hσ (σ.symm i)
  rw [Equiv.apply_symm_apply] at hh
  rw [hh,Equiv.trans_apply,hτ,unit_zero,one_mul]

#print axioms Traversal.congruent
end
end A16
