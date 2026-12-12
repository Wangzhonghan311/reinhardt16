import Polygon

/- Folding edge directions modulo π, followed by a sort. No choice of a
   canonical ordering within a tie is used. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def turns (d : ℝ) (b : Fin 16 → ℝ) (k : ℤ) := b (k:Fin 16) + ((k/16:ℤ):ℝ)*d

lemma cast16 (i : ℤ) : ((i+16:ℤ):Fin 16) = (i:Fin 16) := by
  apply Fin.ext
  rw [Fin.val_intCast,Fin.val_intCast]
  norm_num

lemma turns_shift (d : ℝ) (b : Fin 16 → ℝ) (k : ℤ) :
    turns d b (k+16) = turns d b k+d := by
  unfold turns
  rw [cast16,show (k+16)/16=k/16+1 by omega]
  push_cast
  ring

lemma turns_first (d : ℝ) (b : Fin 16 → ℝ) (i : Fin 16) : turns d b i.val = b i := by
  unfold turns
  rw [show (i.val:ℤ)/16=0 by omega,Int.cast_zero,zero_mul,add_zero,Int.cast_natCast,
    Fin.cast_val_eq_self]

lemma turns_mono {d : ℝ} {b : Fin 16 → ℝ} (hd : 0 < d) (h : Monotone b)
    (span : b 15 ≤ b 0+d) : Monotone (turns d b) := by
  intro i j hij
  unfold turns
  rcases (Int.ediv_le_ediv (show (0:ℤ)<16 by decide) hij).eq_or_lt with he|he
  · have hu : (i:Fin 16) ≤ (j:Fin 16) := by
      rw [Fin.le_def,Fin.val_intCast,Fin.val_intCast]
      norm_num
      omega
    rw [he]
    exact add_le_add (h hu) le_rfl
  · have hz : ((i/16:ℤ):ℝ)+1 ≤ ((j/16:ℤ):ℝ) := by
      exact_mod_cast (show i/16+1 ≤ j/16 by omega)
    have h₁ := h (show (i:Fin 16) ≤ 15 by omega)
    have h₂ := h (show (0:Fin 16) ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_right hz hd.le]

def pm (i : ℤ) : ℝ := if i%2=0 then 1 else -1

lemma pm_abs (i : ℤ) : |pm i|=1 := by unfold pm; split <;> norm_num
lemma pm_next (i : ℤ) : pm (i+1) = -pm i := by
  unfold pm
  split <;> split <;> first | omega | norm_num

lemma unit_mult_pi (i : ℤ) : unit ((i:ℝ)*π) = (pm i:ℂ) := by
  induction i using Int.induction_on with
  | zero => simp [pm]
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,add_mul,one_mul,unit_pi_add,ih,pm_next,Complex.ofReal_neg]
  | pred i ih =>
    have h := pm_next (-(i:ℤ)-1)
    rw [sub_add_cancel] at h
    rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,unit_pi_sub,ih,h,Complex.ofReal_neg,neg_neg]

def folding (x : ℝ) := x-(⌊x/π⌋:ℝ)*π

lemma folding_bounds (x : ℝ) : folding x ∈ Set.Ico 0 π := by
  unfold folding
  exact ⟨sub_nonneg.mpr ((le_div_iff₀ pi_pos).mp (Int.floor_le _)),by
    linarith [(div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (x/π))]⟩

lemma unit_fold (x : ℝ) : (pm ⌊x/π⌋:ℂ)*unit (folding x) = unit x := by
  unfold folding
  rw [← unit_mult_pi,← unit_add,add_sub_cancel]

/-- Permute the original steps and split each into an unoriented lifted
   direction and an antiperiodic label. -/
theorem arrange (a : ℤ → ℝ) :
    ∃ (σ : Equiv.Perm (Fin 16)) (b e : ℤ → ℝ),
      Monotone b ∧ (∀ k, b (k+16)=b k+π) ∧ (∀ k, |e k|=1) ∧
      (∀ k, e (k+16) = -e k) ∧
      ∀ k, (e k:ℂ)*unit (b k) = unit (a (σ (k:Fin 16)).val) := by
  let f (i : Fin 16) := folding (a i.val)
  let σ := Tuple.sort f
  let b := turns π (f ∘ σ)
  let e (k : ℤ) := pm (k/16)*pm ⌊a (σ (k:Fin 16)).val / π⌋
  have hlo : 0 ≤ (f ∘ σ) 0 := (folding_bounds _).1
  have hhi : (f ∘ σ) 15 < π := (folding_bounds _).2
  refine ⟨σ,b,e,turns_mono pi_pos (Tuple.monotone_sort f) (by linarith),
    turns_shift _ _,fun k => ?_,fun k => ?_,fun k => ?_⟩
  · unfold e
    rw [abs_mul,pm_abs,pm_abs,mul_one]
  · unfold e
    rw [cast16,show (k+16)/16=k/16+1 by omega,pm_next,neg_mul]
  · have hp : (pm (k/16):ℂ)*(pm (k/16):ℂ)=1 := by
      unfold pm
      split <;> norm_num
    unfold b turns e
    rw [unit_add,unit_mult_pi,Complex.ofReal_mul]
    change _ * _ * (unit (folding (a (σ (k:Fin 16)).val)) * _) = _
    rw [show ∀ x y z : ℂ, x*y*(z*x)=x*x*(y*z) by intros; ring,hp,one_mul,unit_fold]

#print axioms arrange
end
end A16
