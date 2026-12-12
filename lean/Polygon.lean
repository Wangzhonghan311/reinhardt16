import ToPolar
import Mathlib.Data.Fin.Tuple.Sort

/- Convexity is expressed by the standard oriented-edge definition.
   The tangent lifts are nondecreasing, with one full turn in a circuit.
   We keep the periodic vertex map itself, so congruence is pointwise. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def edge (p : ℤ → ℂ) (i : ℤ) := p (i+1)-p i

structure Traversal (p : ℤ → ℂ) (s : ℝ) (a : ℤ → ℝ) : Prop where
  closed : ∀ i, p (i+16) = p i
  ordered : Monotone a
  full : ∀ i, a (i+16) = a i+2*π
  step : ∀ i, edge p i = (s:ℂ)*unit (a i)

def Convex16 (p : ℤ → ℂ) (s : ℝ) : Prop := 0 < s ∧ ∃ a, Traversal p s a
def Small (p : ℤ → ℂ) : Prop := ∀ i j, ‖p i - p j‖ ≤ 1
def Congruent (p q : ℤ → ℂ) : Prop :=
  ∃ (k : ℤ) (v : ℝ) (z : ℂ), ∀ i, p (k+i) = z+unit v*q i

def variation (p : ℤ → ℂ) (x : ℝ) : ℝ := ∑ i ∈ range 16, |Y x (edge p i)|

lemma edge_per {p : ℤ → ℂ} (h : ∀ i, p (i+16) = p i) (i : ℤ) :
    edge p (i+16) = edge p i := by
  unfold edge
  rw [show i+16+1=i+1+16 by ring,h,h]

lemma per_cast {G : Type} {f : ℤ → G} (h : ∀ i, f (i+16) = f i) (j k : ℤ) :
    f (j+((k:Fin 16).val:ℤ)) = f (j+k) := by
  have hp : Function.Periodic f 16 := h
  have ht := hp.int_mul (k/16) (j+((k:Fin 16).val:ℤ))
  have he : j+((k:Fin 16).val:ℤ)+((k/16:ℤ):ℤ)*16 = j+k := by
    rw [Fin.val_intCast]
    norm_num
    omega
  rw [Int.cast_id,he] at ht
  exact ht.symm

lemma per_val {G : Type} {f : ℤ → G} (h : ∀ i, f (i+16) = f i) (k : ℤ) :
    f ((k:Fin 16).val:ℤ) = f k := by simpa using per_cast h 0 k

def shiftIndex (k : ℤ) : Equiv.Perm (Fin 16) := Equiv.addLeft (k:Fin 16)
lemma shift_val {G : Type} {f : ℤ → G} (h : ∀ i, f (i+16) = f i) (k : ℤ) (i : Fin 16) :
    f (shiftIndex k i).val = f (k+i.val) := by
  rw [← per_val h (k+i.val),Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self]
  rfl

lemma cut_at {a : ℤ → ℝ} {d : ℝ} (ha : Monotone a) (h : ∀ i, a (i+16) = a i+d)
    (hd : 0 < d) (x : ℝ) : ∃ k, x ≤ a k ∧ a (k-1) < x := by
  have times (m : ℤ) : a (16*m) = a 0 + m*d := by
    induction m using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [mul_add,mul_one,h,ih]
      push_cast
      ring
    | pred i ih =>
      have hh := h (16*(-(i:ℤ)-1))
      rw [show 16*(-(i:ℤ)-1)+16=16*(-(i:ℤ)) by ring,ih] at hh
      push_cast at hh ⊢
      linarith
  obtain ⟨l,hl⟩ := exists_int_lt ((x-a 0)/d)
  obtain ⟨u,hu⟩ := exists_int_gt ((x-a 0)/d)
  have h₁ : a (16*l) < x := by rw [times]; linarith [(lt_div_iff₀ hd).mp hl]
  have h₂ : x < a (16*u) := by rw [times]; linarith [(div_lt_iff₀ hd).mp hu]
  have hlow : ∀ i : ℤ, x ≤ a i → 16*l ≤ i := by
    intro i hi
    by_contra! hlt
    linarith [ha hlt.le]
  obtain ⟨k,hk,hm⟩ := Int.exists_least_of_bdd (P:=fun i => x ≤ a i)
    ⟨16*l,hlow⟩ ⟨16*u,h₂.le⟩
  refine ⟨k,hk,?_⟩
  by_contra! h'
  have := hm (k-1) h'
  omega

lemma variation_cut {p : ℤ → ℂ} (h : ∀ i, p (i+16) = p i) (x : ℝ) (k : ℤ) :
    variation p x = ∑ i ∈ range 16, |Y x (edge p (k+i))| :=
  (periodic_sum (fun i => |Y x (edge p i)|) (fun i => by rw [edge_per h]) k).symm

lemma split_abs {f : ℕ → ℝ} {n : ℕ} (hn : n ≤ 16)
    (hl : ∀ i ∈ range n, 0 ≤ f i) (hr : ∀ i ∈ Ico n 16, f i ≤ 0) :
    ∑ i ∈ range 16, |f i| = 2*∑ i ∈ range n, f i - ∑ i ∈ range 16, f i := by
  have h1 := sum_congr rfl (s₁:=range n) (f:=fun i => |f i|) (g:=f)
    (fun i hi => abs_of_nonneg (hl i hi))
  have h2 := sum_congr rfl (s₁:=Ico n 16) (f:=fun i => |f i|) (g:=fun i => -f i)
    (fun i hi => abs_of_nonpos (hr i hi))
  rw [← sum_range_add_sum_Ico _ hn,h1,h2,sum_neg_distrib,← sum_range_add_sum_Ico f hn]
  ring

lemma edge_sum (p : ℤ → ℂ) (k : ℤ) (n : ℕ) :
    ∑ i ∈ range n, edge p (k+i) = p (k+n)-p k := sum_diff p k n

lemma variation_total {p : ℤ → ℂ} (h : ∀ i, p (i+16) = p i) (x : ℝ) (k : ℤ) :
    ∑ i ∈ range 16, Y x (edge p (k+i)) = 0 := by
  rw [← Y_sum,edge_sum,Nat.cast_ofNat,h,sub_self]
  simp [Y]

/-- Total variation of any projected boundary, with equality of turns allowed. -/
theorem Traversal.width {p : ℤ → ℂ} {s : ℝ} {a : ℤ → ℝ} (H : Traversal p s a)
    (hs : 0 < s) (x : ℝ) : ∃ i j, variation p x = 2*Y x (p i-p j) := by
  obtain ⟨k,hk,hk'⟩ := cut_at H.ordered H.full (by linarith [pi_gt_three]) x
  obtain ⟨l,hl,hl'⟩ := cut_at H.ordered H.full (by linarith [pi_gt_three]) (x+π)
  have h₁ : k ≤ l := by
    by_contra! h
    linarith [H.ordered (show l ≤ k-1 by omega),pi_gt_three]
  have h₂ : l ≤ k+16 := by
    by_contra! h
    linarith [H.ordered (show k+16 ≤ l-1 by omega),H.full k,pi_gt_three]
  let n := (l-k).toNat
  have hn : n ≤ 16 := by unfold n; omega
  have hn' : k+(n:ℤ)=l := by unfold n; omega
  have left (i : ℕ) (hi : i ∈ range n) : 0 ≤ Y x (edge p (k+i)) := by
    have hh := mem_range.mp hi
    rw [H.step,Y_scale,Y_unit]
    exact mul_nonneg hs.le (sin_nonneg_of_nonneg_of_le_pi
      (by linarith [H.ordered (show k ≤ k+(i:ℤ) by omega)])
      (by linarith [H.ordered (show k+(i:ℤ) ≤ l-1 by omega)]))
  have right (i : ℕ) (hi : i ∈ Ico n 16) : Y x (edge p (k+i)) ≤ 0 := by
    have hh := mem_Ico.mp hi
    have hlo := H.ordered (show l ≤ k+(i:ℤ) by omega)
    have hhi := H.ordered (show k+(i:ℤ) ≤ k-1+16 by omega)
    rw [H.full] at hhi
    rw [H.step,Y_scale,Y_unit,show a (k+i)-x = (a (k+i)-x-π)+π by ring,sin_add_pi]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le
      (neg_nonpos.mpr (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)))
  refine ⟨l,k,?_⟩
  rw [variation_cut H.closed x k,split_abs hn left right,variation_total H.closed,
    sub_zero,← Y_sum,edge_sum,hn']

lemma Traversal.variation_bound {p : ℤ → ℂ} {s : ℝ} {a : ℤ → ℝ} (H : Traversal p s a)
    (hs : 0 < s) (hp : Small p) (x : ℝ) : variation p x ≤ 2 := by
  obtain ⟨i,j,h⟩ := H.width hs x
  rw [h]
  linarith [(le_abs_self _).trans ((Y_bound x (p i-p j)).trans (hp i j))]

/-- The reverse implication uses only that all projected variations are small. -/
theorem small_of_variation {p : ℤ → ℂ} (h : ∀ i, p (i+16) = p i)
    (hv : ∀ x, variation p x ≤ 2) : Small p := by
  intro i j
  let x := (p i-p j).arg - π/2
  let n := ((i-j:ℤ):Fin 16).val
  have hn : n ≤ 16 := (Fin.isLt _).le
  have he : p (j+(n:ℤ)) = p i := by
    unfold n; rw [per_cast h,add_sub_cancel]
  let f (l : ℕ) := Y x (edge p (j+l))
  have h₁ : ∑ l ∈ range n, f l = ‖p i-p j‖ := by
    unfold f
    rw [← Y_sum,edge_sum,he,Y_norm]
  have h₂ : ∑ l ∈ Ico n 16, f l = -‖p i-p j‖ := by
    have ht : ∑ l ∈ range 16, f l = 0 := variation_total h x j
    rw [← sum_range_add_sum_Ico f hn,h₁] at ht
    linarith
  have h₃ : ∑ l ∈ range 16, |f l| ≤ 2 := by rw [← variation_cut h]; exact hv x
  rw [← sum_range_add_sum_Ico _ hn] at h₃
  have h₄ := sum_le_sum (s:=range n) (fun l _ => le_abs_self (f l))
  have h₅ := sum_le_sum (s:=Ico n 16) (fun l _ => neg_le_abs (f l))
  rw [sum_neg_distrib] at h₅
  linarith

#print axioms Traversal.width
#print axioms small_of_variation
end
end A16
