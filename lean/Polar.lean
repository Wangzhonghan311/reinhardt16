import Radial
import Closure
import Signs

/- The continuously indexed polar model.  The input contains only geometric
   data at one fixed side, including a single (unrotated) signed closure. -/
namespace A16
open Real Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

def u (t : ℝ) := π/2 - 7*t
def psi (t : ℝ) (i : ℕ) := π/2 + ((i:ℝ)-8)*t
def coeff : ℕ → ℝ
  | 0 => 1
  | 1 => -1
  | 3 => 1
  | 4 => -1
  | 5 => 1
  | 7 => -1
  | 9 => 1
  | 11 => -1
  | 12 => 1
  | 13 => -1
  | 15 => 1
  | _ => 0

lemma coeff_abs (i : ℕ) (hi : i ∈ Ico 1 16) : |coeff i| ≤ 1 := by
  obtain ⟨h1,h2⟩ := mem_Ico.mp hi
  interval_cases i <;> norm_num [coeff]

/-- Fixed data only. These conditions are proved for the algebraic
    construction in Reference.lean. -/
structure Reference (t R : ℝ) : Prop where
  low : 0 < t
  small : t < u t
  stepTop : t+2*(u t-t) ≤ 0.198
  spare : 2*(u t-t) < 0.00127
  sine : 0.195 ≤ sin t
  length₁ : 0.0383 < chord t
  length₂ : chord t < 0.0385
  radius₁ : 0.9919 < R
  radius₂ : R < 1
  endStep : chord t = (1-(1-R))*chord (u t) + (1-R)^2
  radial : ∀ i ∈ Ico 1 16, coeff i*cos (psi t i) ≤ 0.832
  tails : ∀ j ∈ Ico 1 15, |∑ i ∈ Ico (j+1) 16, coeff i*sin (psi t i)| ≤ 0.5
  xsum : ∑ i ∈ Ico 1 16, coeff i*cos (psi t i) = -R
  ysum : ∑ i ∈ Ico 1 16, coeff i*sin (psi t i) = 0

def angleStep (φ : ℤ → ℝ) (i : ℤ) := φ (i+1)-φ i
def pt (a φ : ℤ → ℝ) (i : ℤ) : ℂ := (1-(a i:ℂ))*unit (φ i)

/-- A half-boundary, repeated on the integers for arbitrary cuts.
    a is the deficit in radius, φ the unwrapped argument. -/
structure Polar (t : ℝ) (e a φ : ℤ → ℝ) : Prop where
  signs : ∀ i, |e i| = 1
  flip : ∀ i, e (i+16) = -e i
  periodic : ∀ i, a (i+16) = a i
  half : ∀ i, φ (i+16) = φ i + π
  low : ∀ i, 0 ≤ a i
  cap : ∀ i, a i ≤ 0.037
  mono : ∀ i, 0 ≤ angleStep φ i
  law : ∀ i, chord t = (a i - a (i+1))^2 +
    (1-a i)*(1-a (i+1))*chord (angleStep φ i)
  neighbor : ∀ i, (1-a (i+1))*cos (angleStep φ i) ≤ 1-a i ∨
    (1-a (i-1))*cos (angleStep φ (i-1)) ≤ 1-a i
  close : ∑ i ∈ range 16, (e (i:ℤ):ℂ)*(pt a φ (i+1)-pt a φ i) = 0

def cut (f : ℤ → ℝ) (k : ℤ) (i : Fin 16) := f (k+i.val)

lemma cut_next {f : ℤ → ℝ} (h : ∀ k, f (k+16) = f k) (k : ℤ) (i : Fin 16) :
    cut f k (i+1) = f (k+i.val+1) := by
  have hi : ((i+1).val:ℤ) = (i.val:ℤ)+1 ∨ ((i+1).val:ℤ)+16 = (i.val:ℤ)+1 := by
    rw [Fin.val_add]
    change (((((i.val+1)%16 : ℕ):ℤ)) = (i.val:ℤ)+1 ∨
      (((i.val+1)%16:ℕ):ℤ)+16 = (i.val:ℤ)+1)
    omega
  unfold cut
  rcases hi with h1|h1
  · rw [h1,add_assoc]
  · rw [← h (k+_),add_assoc,h1,add_assoc]

lemma cut_prev {f : ℤ → ℝ} (h : ∀ k, f (k+16) = f k) (k : ℤ) (i : Fin 16) :
    cut f k (i-1) = f (k+i.val-1) := by
  have hn := cut_next h (k-1) (i-1)
  rw [sub_add_cancel] at hn
  unfold cut at hn ⊢
  rw [show k-1+(i.val:ℤ) = k+i.val-1 by ring,
      show k-1+((i-1).val:ℤ)+1 = k+(i-1).val by ring] at hn
  exact hn.symm

lemma sum_excess (t : ℝ) (φ : ℤ → ℝ) (k : ℤ) (n : ℕ) :
    ∑ i ∈ range n, (angleStep φ (k+i)-t) = φ (k+n)-φ k-n*t := by
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  congr 1
  simpa [angleStep,add_assoc] using sum_range_sub (fun i : ℕ => φ (k+i)) n

variable {t R : ℝ} {e a φ : ℤ → ℝ}

lemma Polar.step_per (H : Polar t e a φ) (i : ℤ) :
    angleStep φ (i+16) = angleStep φ i := by
  unfold angleStep
  rw [show i+16+1=i+1+16 by ring,H.half,H.half]
  ring

lemma Polar.excess (H : Polar t e a φ) (k : ℤ) :
    ∑ i ∈ range 16, (angleStep φ (k+i)-t) = 2*(u t-t) := by
  rw [sum_excess]
  norm_num [u,H.half]
  ring

theorem Polar.radial (H : Polar t e a φ) (C : Reference t R) (k : ℤ) :
    (∑ i ∈ range 16, window a k i) ≤ 1-R ∧
    ∀ i ∈ range 16, t ≤ angleStep φ (k+i) ∧
      angleStep φ (k+i)-t ≤ 0.11*(window a k i+window a k (i+1)) := by
  have hs := H.excess k
  rw [sum_range] at hs
  have law (i : Fin 16) : chord t =
      (cut a k i - cut a k (i+1))^2 + (1-cut a k i)*(1-cut a k (i+1))*
        chord (cut (angleStep φ) k i) := by
    rw [cut_next H.periodic]
    exact H.law _
  have neighbor (i : Fin 16) :
      (1-cut a k (i+1))*cos (cut (angleStep φ) k i) ≤ 1-cut a k i ∨
      (1-cut a k (i-1))*cos (cut (angleStep φ) k (i-1)) ≤ 1-cut a k i := by
    rw [cut_next H.periodic,cut_prev H.periodic,cut_prev H.step_per]
    exact H.neighbor _
  obtain ⟨h₀,h₁⟩ := radial_concentration (cut a k) (cut (angleStep φ) k)
    (A:=1-R) C.low.le C.small.le C.stepTop C.spare C.sine C.length₁ C.length₂
    (by linarith [C.radius₂]) (by linarith [C.radius₁]) C.endStep
    (fun _ => H.low _) (fun _ => H.cap _) (fun _ => H.mono _) hs law neighbor
  rw [sum_range]
  refine ⟨h₀,fun i hi => ?_⟩
  have hn := h₁ ⟨i,mem_range.mp hi⟩
  rw [cut_next H.periodic] at hn
  simpa only [cut,window,Nat.cast_succ,add_assoc] using hn

theorem Polar.word (H : Polar t e a φ) (C : Reference t R) :
    ∃ k : ℤ, block (window e k) = WordCheck.base.map Int.cast := by
  let d (i : ℕ) := φ i - (i:ℝ)*gridStep
  let E (i : ℕ) := angleStep φ i-t
  have hb := H.radial C 0
  have hd (i : ℕ) (_ : i ∈ range 16) : d (i+1)-d i = E i-2*(u t-t)/16 := by
    unfold d E angleStep u gridStep
    push_cast
    ring
  have hn (i : ℕ) (hi : i ∈ range 16) : 0 ≤ E i := by
    simpa only [E,zero_add] using sub_nonneg.mpr (hb.2 i hi).1
  have hs : ∑ i ∈ range 16, E i = 2*(u t-t) := by
    simpa only [E,zero_add] using H.excess 0
  have hc : ∑ i ∈ range 16, (window e 0 i:ℂ)*
      ((1-(window a 0 (i+1):ℂ))*unit (((i+1:ℕ):ℝ)*gridStep+d (i+1)) -
        (1-(window a 0 i:ℂ))*unit (i*gridStep+d i)) = 0 := by
    simpa only [d,window,zero_add,add_sub_cancel,
      Nat.cast_succ,pt] using H.close
  obtain ⟨hD,hW⟩ := grid_bound (window e 0) (window a 0) d E
    (fun i _ => H.signs _) (fun i _ => H.low _) (by simpa [window] using H.periodic 0)
    (hb.1.trans (by linarith [C.radius₁])) (by linarith [C.small]) C.spare.le hn hs hd hc
  exact sign_selection e H.signs H.flip hD hW

lemma Polar.anti (H : Polar t e a φ) (k : ℤ) : pt a φ (k+16) = -pt a φ k := by
  unfold pt
  rw [H.periodic,H.half,unit_add,show unit π = -1 from Complex.exp_pi_mul_I]
  ring

lemma periodic_sum {G : Type} [AddCommGroup G] (F : ℤ → G)
    (h : ∀ i, F (i+16) = F i) (k : ℤ) :
    ∑ i ∈ range 16, F (k+i) = ∑ i ∈ range 16, F i := by
  let L (j : ℤ) := ∑ i ∈ range 16, F (j+i)
  have eq (j : ℤ) : L (j+1) = L j := by
    let g (i : ℕ) := F (j+i)
    have hh := sum_range_succ' g 16
    rw [sum_range_succ] at hh
    have hg : g 16 = g 0 := by simpa [g] using h j
    rw [hg] at hh
    have haux := add_right_cancel hh
    exact (sum_congr rfl (s₁:=range 16) (f:=fun i : ℕ => F (j+1+i))
      (g:=fun i => g (i+1)) (fun i _ => by unfold g; push_cast; ring_nf)).trans haux.symm
  have equ : L k = L 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [eq,ih]
    | pred i ih => rw [← eq (-(i:ℤ)-1), sub_add_cancel, ih]
  simpa [L] using equ

def proj (a φ : ℤ → ℝ) (k : ℤ) (i : ℕ) : ℝ :=
  (1-window a k i)*cos (φ (k+i)-φ k)

lemma Polar.real_close (H : Polar t e a φ) (k : ℤ) :
    ∑ i ∈ range 16, window e k i*(proj a φ k (i+1)-proj a φ k i) = 0 := by
  let F (j : ℤ) : ℂ := (e j:ℂ)*(pt a φ (j+1)-pt a φ j)
  have per (j : ℤ) : F (j+16) = F j := by
    unfold F
    rw [show j+16+1=j+1+16 by ring,H.flip,H.anti,H.anti,Complex.ofReal_neg]
    ring
  have hc : ∑ i ∈ range 16, F (k+i) = 0 := (periodic_sum F per k).trans H.close
  have pr (i : ℕ) : (pt a φ (k+i)*unit (-φ k)).re = proj a φ k i := by
    unfold pt proj window
    rw [mul_assoc,← unit_add,← sub_eq_add_neg,← Complex.ofReal_one,← Complex.ofReal_sub]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      unit,Complex.exp_ofReal_mul_I_re]
  have hc' : (∑ i ∈ range 16, F (k+i)*unit (-φ k)).re = 0 := by
    rw [← sum_mul,hc,zero_mul,Complex.zero_re]
  rw [Complex.re_sum] at hc'
  refine (sum_congr rfl ?_).trans hc'
  intro i _
  unfold F
  rw [mul_assoc,sub_mul,show k+(i:ℤ)+1=k+((i+1:ℕ):ℤ) by push_cast; ring,
    Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.ofReal_re,Complex.sub_re,
    pr,pr]
  rfl

lemma close_as_coeff (e x : ℕ → ℝ) (hw : block e = WordCheck.base.map Int.cast)
    (hx : x 16 = -x 0) (h : ∑ i ∈ range 16, e i*(x (i+1)-x i) = 0) :
    x 0 + ∑ i ∈ Ico 1 16, coeff i*x i = 0 := by
  norm_num [block,WordCheck.base] at hw
  obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15⟩ := hw
  rw [sum_Ico_eq_sub _ (by decide : 1 ≤ 16)]
  norm_num [sum_range_succ,coeff,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,hx]
    at h ⊢
  linarith

def offset (t : ℝ) (φ : ℤ → ℝ) (k : ℤ) (i : ℕ) := φ (k+i)-φ k-psi t i

lemma offset_step (t : ℝ) (φ : ℤ → ℝ) (k : ℤ) (j : ℕ) :
    offset t φ k (j+1)-offset t φ k j = angleStep φ (k+j)-t := by
  unfold offset psi angleStep
  push_cast
  rw [← add_assoc k]
  ring

lemma Polar.offset_cap (H : Polar t e a φ) (C : Reference t R)
    (k : ℤ) (i : ℕ) (hi : i ∈ Ico 1 16) : |offset t φ k i| ≤ 0.000635 := by
  let E (j : ℕ) := angleStep φ (k+j)-t
  have hn (j : ℕ) (hj : j ∈ range 16) : 0 ≤ E j :=
    sub_nonneg.mpr ((H.radial C k).2 j hj).1
  have hsub := range_mono ((mem_Ico.mp hi).2.le)
  have h₁ : 0 ≤ ∑ j ∈ range i, E j := sum_nonneg (fun j hj => hn j (hsub hj))
  have h₂ := (sum_le_sum_of_subset_of_nonneg (f:=E) hsub (fun j hj _ => hn j hj)).trans
    (H.excess k).le
  have he : offset t φ k i = ∑ j ∈ range i, E j - (u t-t) := by
    unfold E offset psi u
    rw [sum_excess]
    ring
  rw [he,abs_le]
  constructor <;> linarith [C.spare]

theorem Polar.deficits (H : Polar t e a φ) (C : Reference t R)
    (k : ℤ) (hw : block (window e k) = WordCheck.base.map Int.cast) :
    a k = 1-R ∧ ∀ i ∈ Ico 1 16, a (k+(i:ℕ)) = 0 := by
  have hx : proj a φ k 16 = -proj a φ k 0 := by
    norm_num [proj,window,H.half,H.periodic]
  have hc := close_as_coeff _ _ hw hx (H.real_close k)
  have hc' : 1-window a k 0 + ∑ i ∈ Ico 1 16,
      coeff i*(1-window a k i)*cos (psi t i+offset t φ k i) = 0 := by
    simpa only [proj,window,offset,add_sub_cancel,Nat.cast_zero,add_zero,sub_self,cos_zero,
      mul_one,mul_assoc] using hc
  have hb := H.radial C k
  have hbudget : window a k 0 + ∑ i ∈ Ico 1 16, window a k i ≤ 1-R := by
    have he := sum_range_add_sum_Ico (window a k) (by decide : 1 ≤ 16)
    simpa only [sum_range_one] using he.le.trans hb.1
  have hinc (j : ℕ) (hj : j ∈ Ico 1 15) : offset t φ k j ≤ offset t φ k (j+1) ∧
      offset t φ k (j+1)-offset t φ k j ≤ 0.11*(window a k j+window a k (j+1)) := by
    have ht := hb.2 j (mem_range.mpr ((mem_Ico.mp hj).2.trans (by decide)))
    rw [← sub_nonneg,offset_step]
    exact ⟨sub_nonneg.mpr ht.1,ht.2⟩
  have h := projection_rigidity (by linarith [C.radius₁] : 0 ≤ R)
    (fun i _ => H.low (k+i)) coeff_abs (H.offset_cap C k)
    C.radial C.tails C.xsum C.ysum hinc hbudget hc'
  simpa only [window,Nat.cast_zero,add_zero] using h

lemma chord_unique {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ π) (hy : 0 ≤ y) (hy' : y ≤ π)
    (h : chord x = chord y) : x=y := by
  rcases lt_trichotomy x y with hlt|he|hgt
  · exact False.elim (ne_of_lt (chord_lt hx hy' hlt) h)
  · exact he
  · exact False.elim (ne_of_lt (chord_lt hy hx' hgt) h.symm)

lemma Polar.steps (H : Polar t e a φ) (C : Reference t R) (k : ℤ)
    (h0 : a k = 1-R) (hrest : ∀ i ∈ Ico 1 16, a (k+(i:ℕ)) = 0) :
    angleStep φ k = u t ∧ ∀ i ∈ Ico 1 15, angleStep φ (k+(i:ℕ)) = t := by
  have ht := C.low
  have hu := C.small
  have hu' := C.stepTop
  have htop (j : ℤ) : angleStep φ j ≤ π := by
    have hj := (H.radial C j).2 0 (by simp)
    simp only [window,Nat.cast_zero,add_zero] at hj
    linarith [H.cap j,H.cap (j+1),pi_gt_three]
  constructor
  · apply chord_unique (H.mono k) (htop _) (ht.trans hu).le (by linarith [pi_gt_three])
    have h1 : a (k+1) = 0 := by simpa using hrest 1 (by decide)
    have he := H.law k
    rw [h0,h1,sub_zero,sub_zero,mul_one] at he
    apply mul_left_cancel₀ (show 1-(1-R) ≠ 0 by linarith [C.radius₁])
    linarith only [he,C.endStep]
  · intro i hi
    apply chord_unique (H.mono _) (htop _) ht.le (by linarith [pi_gt_three])
    obtain ⟨hl,hr⟩ := mem_Ico.mp hi
    have he := H.law (k+i)
    rw [hrest i (mem_Ico.mpr ⟨hl,by omega⟩),
      show k+(i:ℤ)+1=k+((i+1:ℕ):ℤ) by push_cast; ring,
      hrest (i+1) (mem_Ico.mpr ⟨by omega,by omega⟩)] at he
    simpa using he.symm

/-- Uniqueness up to choice of the cut and a common rotation.
    There are no starting-word or symmetry assumptions. -/
theorem polar_rigidity (C : Reference t R) (H : Polar t e a φ) :
    ∃ k : ℤ, block (window e k) = WordCheck.base.map Int.cast ∧ a k = 1-R ∧
      ∀ i ∈ Ico 1 16, a (k+(i:ℕ)) = 0 ∧ φ (k+i)-φ k = psi t i := by
  obtain ⟨k,hw⟩ := H.word C
  obtain ⟨h0,hrest⟩ := H.deficits C k hw
  obtain ⟨hu,ht⟩ := H.steps C k h0 hrest
  refine ⟨k,hw,h0,fun i hi => ⟨hrest i hi,?_⟩⟩
  have h1 : offset t φ k 1 = 0 := by
    unfold angleStep u at hu
    norm_num [offset,psi]
    linarith
  have hzero : ∑ j ∈ Ico 1 i, (offset t φ k (j+1)-offset t φ k j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    obtain ⟨hl,hr⟩ := mem_Ico.mp hj
    have hi' := (mem_Ico.mp hi).2
    rw [offset_step,ht _ (mem_Ico.mpr ⟨hl,by omega⟩),sub_self]
  rw [sum_Ico_sub _ (mem_Ico.mp hi).1,h1,sub_zero] at hzero
  exact sub_eq_zero.mp hzero

#print axioms polar_rigidity
end
end A16
