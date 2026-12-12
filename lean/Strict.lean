import Support

/- The explicit example is strictly convex, proved by summing projected
   edges on one of the two arcs to a given vertex. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

lemma turns_strict {b : Fin 16 → ℝ} {d : ℝ} (hd : 0 < d) (hm : StrictMono b)
    (hs : b 15 < b 0+d) : StrictMono (turns d b) := by
  intro i j hij
  unfold turns
  rcases (Int.ediv_le_ediv (show (0:ℤ)<16 by decide) hij.le).eq_or_lt with he|he
  · have hu : (i:Fin 16) < (j:Fin 16) := by
      rw [Fin.lt_def,Fin.val_intCast,Fin.val_intCast]
      norm_num
      omega
    rw [he]
    linarith [hm hu]
  · have hz : ((i/16:ℤ):ℝ)+1 ≤ ((j/16:ℤ):ℝ) := by
      exact_mod_cast (show i/16+1 ≤ j/16 by omega)
    have h₁ := hm.monotone (show (i:Fin 16) ≤ 15 by omega)
    have h₂ := hm.monotone (show (0:Fin 16) ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right hz hd.le]

lemma Traversal.strict_side {p : ℤ → ℂ} {s : ℝ} {a : ℤ → ℝ} (H : Traversal p s a)
    (hs : 0 < s) (ha : StrictMono a) (k : ℤ) (n : ℕ) (hl : 2 ≤ n) (hu : n < 16) :
    0 < det (edge p k) (p (k+n)-p k) := by
  rw [H.step,det_dir]
  apply mul_pos hs
  let g (j : ℕ) := Y (a k) (edge p (k+j))
  have he : ∑ j ∈ range n, g j = Y (a k) (p (k+n)-p k) := by
    unfold g
    rw [← Y_sum,edge_sum]
  rw [← he]
  rcases le_or_gt (a (k+n)) (a k+π) with h|h
  · have hpos (j : ℕ) (hj : j ∈ range n) (hj' : 0 < j) : 0 < g j := by
      have h₁ := ha (show k < k+(j:ℤ) by omega)
      have h₂ := ha (show k+(j:ℤ) < k+n by have := mem_range.mp hj; omega)
      rw [show g j = Y (a k) (edge p (k+j)) by rfl,H.step,Y_scale,Y_unit]
      exact mul_pos hs (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hz : g 0 = 0 := by simp [g,H.step,Y_scale,Y_unit]
    have hn (j : ℕ) (hj : j ∈ range n) : 0 ≤ g j := by
      rcases Nat.eq_zero_or_pos j with he'|hp
      · rw [he',hz]
      · exact (hpos j hj hp).le
    exact sum_pos' hn ⟨1,mem_range.mpr hl,hpos 1 (mem_range.mpr hl) (by decide)⟩
  · have hneg (j : ℕ) (hj : j ∈ Ico n 16) : g j < 0 := by
      have hji := mem_Ico.mp hj
      have h₁ := ha.monotone (show k+(n:ℤ) ≤ k+j by omega)
      have h₂ := ha (show k+(j:ℤ) < k+16 by omega)
      rw [H.full] at h₂
      unfold g
      rw [H.step,Y_scale,Y_unit,show a (k+j)-a k=a (k+j)-a k-π+π by ring,sin_add_pi]
      exact mul_neg_of_pos_of_neg hs (neg_neg_of_pos
        (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    have hh : 0 < ∑ j ∈ Ico n 16, -g j := sum_pos
      (fun j hj => neg_pos.mpr (hneg j hj)) ⟨n,mem_Ico.mpr ⟨le_rfl,hu⟩⟩
    rw [sum_neg_distrib] at hh
    have ht : ∑ j ∈ range 16, g j = 0 := variation_total H.closed _ _
    rw [← sum_range_add_sum_Ico g hu.le] at ht
    linarith

def BA (i : Fin 16) := binganeAudet i.val

lemma ba_repeat : repeat16 BA = binganeAudet := by
  funext i
  exact per_val ba_closed i

lemma ba_traversal : Traversal binganeAudet side baLift :=
  ⟨ba_closed,turns_mono (by linarith [pi_pos]) ba_strict.monotone ba_span.le,
    turns_shift _ _,ba_step_all⟩

lemma ba_step16 (i : Fin 16) : step16 BA i = edge binganeAudet i.val := by
  have he := repeat_step BA i.val
  rwa [ba_repeat,Int.cast_natCast,Fin.cast_val_eq_self,eq_comm] at he

lemma ba_equal (i : Fin 16) : ‖step16 BA i‖ = side := by
  rw [ba_step16,ba_step_all,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_unit,mul_one,
    abs_of_pos (by linarith [side_pos] : 0 < side)]

theorem ba_strict_support {i j : Fin 16} (h : j ≠ i) (h' : j ≠ i+1) :
    0 < det (step16 BA i) (BA j-BA i) := by
  let n := (j-i).val
  have hn : 2 ≤ n := by
    have h₀ : j-i ≠ 0 := sub_ne_zero.mpr h
    have h₁ : j-i ≠ 1 := by
      intro he
      exact h' (by rw [add_comm,← he,sub_add_cancel])
    unfold n
    omega
  have he : binganeAudet ((i.val:ℤ)+n) = BA j := by
    rw [← ba_repeat,repeat16,Int.cast_add,Int.cast_natCast,Int.cast_natCast,
      Fin.cast_val_eq_self]
    unfold n
    rw [Fin.cast_val_eq_self,add_sub_cancel]
  have ht := ba_traversal.strict_side (by linarith [side_pos])
    (turns_strict (by linarith [pi_pos]) ba_strict ba_span) i.val n hn (j-i).isLt
  rw [he,← ba_step16] at ht
  exact ht

theorem ba_left : Left16 BA side := by
  refine ⟨?_,ba_equal,?_⟩
  · intro i j he
    by_contra h
    by_cases hj : j=i+1
    · have hh := ba_equal i
      rw [step16,← hj,he,sub_self,norm_zero] at hh
      linarith [side_pos]
    · have hh := ba_strict_support (Ne.symm h) hj
      rw [he,sub_self] at hh
      simp [det] at hh
  · intro i j
    by_cases h : j=i
    · simp [h,det]
    by_cases h' : j=i+1
    · simp [h',step16,det,mul_comm]
    exact (ba_strict_support h h').le

#print axioms ba_strict_support
#print axioms ba_left
end
end A16
