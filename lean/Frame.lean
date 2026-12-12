import Reference

/- Coordinates along a tangent and its left normal. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

def X (b : ℝ) (z : ℂ) := (z*unit (-b)).re
def Y (b : ℝ) (z : ℂ) := (z*unit (-b)).im

@[simp] lemma unit_zero : unit 0 = 1 := by simp [unit]
lemma unit_pi : unit π = -1 := Complex.exp_pi_mul_I
lemma unit_two_pi : unit (2*π) = 1 := by rw [two_mul,unit_add,unit_pi]; ring
lemma unit_pi_add (x : ℝ) : unit (x+π) = -unit x := by rw [unit_add,unit_pi]; ring
lemma unit_pi_sub (x : ℝ) : unit (x-π) = -unit x := by
  have h := unit_pi_add (x-π)
  rw [sub_add_cancel] at h
  rw [h,neg_neg]
lemma unit_full (x : ℝ) : unit (x+2*π) = unit x := by rw [unit_add,unit_two_pi,mul_one]
lemma unit_arg (z : ℂ) : (‖z‖:ℂ)*unit z.arg = z := Complex.norm_mul_exp_arg_mul_I z

lemma X_sub (x : ℝ) (p q : ℂ) : X x (p-q) = X x p-X x q := by simp [X,sub_mul]
lemma Y_sub (x : ℝ) (p q : ℂ) : Y x (p-q) = Y x p-Y x q := by simp [Y,sub_mul]
lemma X_neg (x : ℝ) (z : ℂ) : X x (-z) = -X x z := by simp [X]
lemma Y_neg (x : ℝ) (z : ℂ) : Y x (-z) = -Y x z := by simp [Y]
lemma X_scale (x s : ℝ) (z : ℂ) : X x (s*z) = s*X x z := by simp [X,mul_assoc]
lemma Y_scale (x s : ℝ) (z : ℂ) : Y x (s*z) = s*Y x z := by simp [Y,mul_assoc]
lemma Y_sum {ι : Type} (x : ℝ) (s : Finset ι) (f : ι → ℂ) :
    Y x (∑ i ∈ s, f i) = ∑ i ∈ s, Y x (f i) := by
  simp only [Y,sum_mul,Complex.im_sum]

lemma X_unit (x y : ℝ) : X x (unit y) = cos (y-x) := by
  unfold X
  rw [← unit_add,← sub_eq_add_neg]
  exact Complex.exp_ofReal_mul_I_re _
lemma Y_unit (x y : ℝ) : Y x (unit y) = sin (y-x) := by
  unfold Y
  rw [← unit_add,← sub_eq_add_neg]
  exact Complex.exp_ofReal_mul_I_im _

lemma X_inc (x b : ℝ) (z : ℂ) : X (x+b) z = X x z * cos b + Y x z * sin b := by
  unfold X Y
  rw [neg_add,unit_add,← mul_assoc,Complex.mul_re,show (unit (-b)).re = cos (-b) from
    Complex.exp_ofReal_mul_I_re _,show (unit (-b)).im = sin (-b) from
    Complex.exp_ofReal_mul_I_im _,cos_neg,sin_neg]
  ring

lemma Y_inc (x b : ℝ) (z : ℂ) : Y (x+b) z = Y x z * cos b - X x z * sin b := by
  unfold X Y
  rw [neg_add,unit_add,← mul_assoc,Complex.mul_im,show (unit (-b)).re = cos (-b) from
    Complex.exp_ofReal_mul_I_re _,show (unit (-b)).im = sin (-b) from
    Complex.exp_ofReal_mul_I_im _,cos_neg,sin_neg]
  ring

lemma X_flip (x : ℝ) (z : ℂ) : X (x+π) z = -X x z := by simp [X_inc]
lemma Y_flip (x : ℝ) (z : ℂ) : Y (x+π) z = -Y x z := by simp [Y_inc]

lemma Y_bound (x : ℝ) (z : ℂ) : |Y x z| ≤ ‖z‖ :=
  (Complex.abs_im_le_norm _).trans (by rw [norm_mul,norm_unit,mul_one])

lemma Y_norm (z : ℂ) : Y (z.arg-π/2) z = ‖z‖ := by
  have h := Y_scale (z.arg-π/2) ‖z‖ (unit z.arg)
  rwa [unit_arg,Y_unit,sub_sub_cancel,sin_pi_div_two,mul_one] at h

lemma coord_sq (x : ℝ) (z : ℂ) : ‖z‖^2 = X x z ^ 2 + Y x z ^ 2 := by
  have hh := Complex.sq_norm (z*unit (-x))
  rw [norm_mul,norm_unit,mul_one,Complex.normSq_apply] at hh
  simpa only [sq,X,Y] using hh

lemma euclidean_law (r s θ β : ℝ) :
    ‖(s:ℂ)*unit β-r*unit θ‖^2 =
    ((1-r)-(1-s))^2+(1-(1-r))*(1-(1-s))*chord (β-θ) := by
  rw [coord_sq θ,X_sub,Y_sub,X_scale,X_scale,Y_scale,Y_scale,X_unit,X_unit,
    Y_unit,Y_unit,sub_self,cos_zero,sin_zero,chord]
  linear_combination s^2*(sin_sq_add_cos_sq (β-θ))

lemma deriv_X (x b : ℝ) (z : ℂ) :
    HasDerivAt (fun v => X (x+v) z) (Y (x+b) z) b := by
  simp only [X_inc,Y_inc]
  have h := ((hasDerivAt_cos b).const_mul (X x z)).add ((hasDerivAt_sin b).const_mul (Y x z))
  convert h using 1
  ring

lemma sin_sign {x : ℝ} (hx : -π ≤ x) (h : 0 < sin x) : 0 < x := by
  by_contra! h'
  exact (not_le_of_gt h) (sin_nonpos_of_nonpos_of_neg_pi_le h' hx)

lemma sum_diff {G : Type} [AddCommGroup G] (q : ℤ → G) (k : ℤ) (n : ℕ) :
    ∑ i ∈ range n, (q (k+i+1)-q (k+i)) = q (k+n)-q k := by
  simpa [add_assoc] using sum_range_sub (fun i : ℕ => q (k+i)) n

end
end A16
