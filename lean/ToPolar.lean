import Strip

/- Pass from ordered tangent steps to polar coordinates.  Unwrapping relative
   to each outgoing tangent removes any choice of argument across the cut. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def phase (b : ℤ → ℝ) (q : ℤ → ℂ) (i : ℤ) : ℝ :=
  b i + (q i * unit (-(b i))).arg

def deficit (q : ℤ → ℂ) (i : ℤ) := 1-‖q i‖

lemma polar_form (b : ℤ → ℝ) (q : ℤ → ℂ) (i : ℤ) :
    (‖q i‖:ℂ)*unit (phase b q i) = q i := by
  have h := unit_arg (q i * unit (-(b i)))
  rw [norm_mul,norm_unit,mul_one] at h
  unfold phase
  rw [unit_add,mul_comm (unit (b i)),← mul_assoc,h,mul_assoc,← unit_add,neg_add_cancel,
    unit_zero,mul_one]

lemma form_pt (b : ℤ → ℝ) (q : ℤ → ℂ) :
    pt (deficit q) (phase b q) = q := by
  funext i
  unfold pt deficit
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_sub_cancel,polar_form]

variable {b : ℤ → ℝ} {q : ℤ → ℂ}

lemma Tangent.phase_turn (H : Tangent b q) (i : ℤ) :
    phase b q (i+16) = phase b q i + π := by
  unfold phase
  rw [H.turn,H.anti,neg_add,← sub_eq_add_neg,unit_pi_sub,neg_mul_neg]
  ring

lemma Tangent.inward (H : Tangent b q) (i : ℤ) :
    0 < b i - phase b q i ∧ b i - phase b q i < π := by
  have h : (q i * unit (-(b i))).im < 0 := by
    change Y (b i) (q i) < 0
    linarith [H.support i]
  unfold phase
  exact ⟨by linarith [Complex.arg_neg_iff.mpr h],by linarith [Complex.neg_pi_lt_arg (q i * unit (-(b i)))]⟩

lemma Tangent.incoming (H : Tangent b q) (i : ℤ) :
    0 < b i-phase b q (i+1) ∧ b i-phase b q (i+1) < π := by
  have h := H.inward (i+1)
  have h₁ := H.ordered (show i ≤ i+1 by omega)
  have h₂ := H.ordered (show i+1 ≤ i+16 by omega)
  rw [H.turn] at h₂
  have h₃ : Y (b i) (q (i+1)) = Y (b i) (q i) := by
    rw [← sub_eq_zero,← Y_sub,H.step,Y_scale,Y_unit,sub_self,sin_zero,mul_zero]
  have h₄ : Y (b i) (q (i+1)) < 0 := by linarith [H.support i]
  rw [← polar_form b q (i+1),Y_scale,Y_unit] at h₄
  refine ⟨?_,by linarith⟩
  by_contra! he
  have hs := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ phase b q (i+1)-b i by linarith)
    (by linarith)
  exact (not_le_of_gt h₄) (mul_nonneg (norm_nonneg _) hs)

lemma Tangent.angle_pos (H : Tangent b q) (i : ℤ) : 0 < angleStep (phase b q) i := by
  have hi := H.inward i
  have hj := H.incoming i
  have hh : 0 < Y (phase b q i) (q (i+1)-q i) := by
    rw [H.step,Y_scale,Y_unit]
    exact mul_pos (by linarith [side_pos]) (sin_pos_of_pos_of_lt_pi hi.1 hi.2)
  rw [Y_sub,← polar_form b q (i+1),← polar_form b q i,Y_scale,Y_scale,Y_unit,Y_unit,
    sub_self,sin_zero,mul_zero,sub_zero] at hh
  unfold angleStep
  apply sin_sign (by linarith)
  exact pos_of_mul_pos_right hh (norm_nonneg _)

lemma Tangent.chord_law (H : Tangent b q) (i : ℤ) :
    chord tStar = (deficit q i-deficit q (i+1))^2 +
      (1-deficit q i)*(1-deficit q (i+1))*chord (angleStep (phase b q) i) := by
  have hh := euclidean_law ‖q i‖ ‖q (i+1)‖ (phase b q i) (phase b q (i+1))
  rw [polar_form,polar_form,H.step,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_unit,
    mul_one,abs_of_pos (by linarith [side_pos] : 0 < side),side_sq] at hh
  exact hh

lemma Tangent.neighbor (H : Tangent b q) (i : ℤ) :
    (1-deficit q (i+1))*cos (angleStep (phase b q) i) ≤ 1-deficit q i ∨
    (1-deficit q (i-1))*cos (angleStep (phase b q) (i-1)) ≤ 1-deficit q i := by
  have hprev := H.incoming (i-1)
  rw [sub_add_cancel] at hprev
  have hnext := H.inward i
  have hdec := cos_le_cos_of_nonneg_of_le_pi hprev.1.le hnext.2.le
    (sub_le_sub (H.ordered (show i-1 ≤ i by omega)) le_rfl)
  have h₀ : X (phase b q i) (q i) = ‖q i‖ := by
    have h := X_scale (phase b q i) ‖q i‖ (unit (phase b q i))
    rwa [polar_form,X_unit,sub_self,cos_zero,mul_one] at h
  have hpos : 0 < side := by linarith [side_pos]
  simp only [deficit,sub_sub_cancel,angleStep,sub_add_cancel]
  rcases le_total (cos (b i - phase b q i)) 0 with h|h
  · left
    have h1 := H.step i
    have h2 := congrArg (X (phase b q i)) h1
    rw [X_sub,h₀,← polar_form b q (i+1),X_scale,X_unit,X_scale,X_unit] at h2
    linarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]
  · right
    have h1 := H.step (i-1)
    rw [sub_add_cancel] at h1
    have h2 := congrArg (X (phase b q i)) h1
    rw [X_sub,h₀,← polar_form b q (i-1),X_scale,X_unit,X_scale,X_unit,
      ← cos_neg (phase b q (i-1)-phase b q i),neg_sub] at h2
    linarith [mul_nonneg hpos.le (h.trans hdec)]

theorem Tangent.polar (H : Tangent b q) (e : ℤ → ℝ)
    (hs : ∀ j, |e j|=1) (hf : ∀ j, e (j+16) = -e j)
    (hc : ∑ i ∈ range 16, (e (i:ℤ):ℂ)*(q (i+1)-q i) = 0) :
    Polar tStar e (deficit q) (phase b q) where
  signs := hs
  flip := hf
  periodic i := by unfold deficit; rw [H.anti,norm_neg]
  half := H.phase_turn
  low i := sub_nonneg.mpr (H.disk i)
  cap i := by unfold deficit; linarith [H.radius i]
  mono i := (H.angle_pos i).le
  law := H.chord_law
  neighbor := H.neighbor
  close := by rwa [form_pt]

def qRef (i : ℕ) : ℂ :=
  if i=0 then rStar else if i=16 then -(rStar:ℂ) else unit (psi tStar i)

def label (j : ℕ) : ℝ := (WordCheck.base[j]?.getD 0 : ℤ)
def signedRef (i : ℕ) := (label i:ℂ)*(qRef (i+1)-qRef i)

lemma label_eq (f : ℕ → ℝ) (hf : block f = WordCheck.base.map Int.cast)
    (i : ℕ) (hi : i < 16) : f i = label i := by
  have h := congrArg (fun w : List ℝ => w[i]?.getD 0) hf
  interval_cases i <;> simpa [block,label,WordCheck.base] using h

/-- The signed steps are forced in order, up to an arbitrary first cut. -/
theorem Tangent.identify (H : Tangent b q) (e : ℤ → ℝ)
    (hs : ∀ j, |e j|=1) (hf : ∀ j, e (j+16) = -e j)
    (hc : ∑ i ∈ range 16, (e (i:ℤ):ℂ)*(q (i+1)-q i) = 0) :
    ∃ (k : ℤ) (v : ℝ), ‖q (k+1)‖ = 1 ∧
      ∀ i : ℕ, i < 16 → (e (k+i):ℂ)*(q (k+i+1)-q (k+i)) = unit v*signedRef i := by
  obtain ⟨k,hw,ha,hr⟩ := polar_unique (H.polar e hs hf hc)
  have he : ‖q k‖ = rStar := by unfold deficit at ha; linarith
  have h₀ : q k = unit (phase b q k)*(rStar:ℂ) := by
    rw [mul_comm,← he,polar_form]
  have hq (i : ℕ) (hi : i ≤ 16) : q (k+i) = unit (phase b q k)*qRef i := by
    by_cases hz : i=0
    · simpa [hz,qRef] using h₀
    by_cases hu : i=16
    · simp [hu,qRef,H.anti,h₀]
    obtain ⟨hd,hφ⟩ := hr i (mem_Ico.mpr ⟨by omega,by omega⟩)
    have hn : ‖q (k+i)‖ = 1 := by unfold deficit at hd; linarith
    have hpol := polar_form b q (k+i)
    rw [hn,Complex.ofReal_one,one_mul,show phase b q (k+i)=phase b q k+psi tStar i
      by linarith,unit_add] at hpol
    simpa [qRef,hz,hu] using hpol.symm
  refine ⟨k,phase b q k,?_,fun i hi => ?_⟩
  · have hd := (hr 1 (by decide)).1
    simp only [deficit,Nat.cast_one] at hd
    linarith
  · have heps : e (k+i) = label i := label_eq _ hw i hi
    rw [show k+(i:ℤ)+1=k+((i+1:ℕ):ℤ) by push_cast; ring,
      heps,hq _ (by omega),hq _ hi.le,signedRef]
    ring

#print axioms Tangent.polar
#print axioms Tangent.identify
end
end A16
