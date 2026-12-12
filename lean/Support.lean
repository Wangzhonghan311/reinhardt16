import Global

/- An intrinsic vertex formulation.  A weakly convex list has distinct
   vertices, and every oriented edge has all vertices on its left or
   on its supporting line. The reverse orientation will be allowed too. -/
namespace A16
open Real Finset
open scoped Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

def det (z w : ℂ) : ℝ := z.re*w.im-z.im*w.re

def step16 (P : Fin 16 → ℂ) (i : Fin 16) := P (i+1) - P i

structure Left16 (P : Fin 16 → ℂ) (s : ℝ) : Prop where
  distinct : Function.Injective P
  sides : ∀ i, ‖step16 P i‖ = s
  support : ∀ i j, 0 ≤ det (step16 P i) (P j - P i)

def repeat16 (P : Fin 16 → ℂ) (i : ℤ) := P (i:Fin 16)
lemma repeat_closed (P : Fin 16 → ℂ) (i : ℤ) : repeat16 P (i+16) = repeat16 P i := by
  rw [repeat16,cast16]; rfl
lemma repeat_val (P : Fin 16 → ℂ) (i : Fin 16) : repeat16 P i.val = P i := by
  rw [repeat16,Int.cast_natCast,Fin.cast_val_eq_self]
lemma repeat_step (P : Fin 16 → ℂ) (i : ℤ) : edge (repeat16 P) i = step16 P i := by
  unfold edge repeat16 step16
  rw [Int.cast_add,Int.cast_one]

lemma Left16.positive {P : Fin 16 → ℂ} {s : ℝ} (H : Left16 P s) : 0 < s := by
  rw [← H.sides 0,step16]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (H.distinct.ne (by decide)))

lemma det_dir (s t : ℝ) (z : ℂ) :
    det ((s:ℂ)*unit t) z = s * Y t z := by
  unfold det Y
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,unit_re,
    unit_im,cos_neg,sin_neg]
  ring

lemma det_turn (s t u : ℝ) :
    det ((s:ℂ)*unit t) ((s:ℂ)*unit u) = s*(s*sin (u-t)) := by
  rw [det_dir,Y_scale,Y_unit]

lemma det_head (p q z : ℂ) : det (q-p) (z-p) = det (q-p) (z-q) := by
  simp only [det,Complex.sub_re,Complex.sub_im]
  ring

lemma det_left (p q z : ℂ) : det (q-p) (z-p) = det (p-z) (q-p) := by
  simp only [det,Complex.sub_re,Complex.sub_im]
  ring

lemma det_right (p q z : ℂ) : det (q-p) (z-p) = det (q-z) (q-p) := by
  simp only [det,Complex.sub_re,Complex.sub_im]
  ring

def bearing (x : ℝ) (z : ℂ) := x+(z*unit (-x)).arg

lemma bearing_form (x : ℝ) (z : ℂ) : (‖z‖:ℂ)*unit (bearing x z) = z :=
  polar_form (fun _ => x) (fun _ => z) 0

lemma bearing_closed {x : ℝ} {z : ℂ} (h : 0 ≤ Y x z) :
    bearing x z ∈ Set.Icc x (x+π) := by
  unfold bearing
  exact ⟨le_add_of_nonneg_right (Complex.arg_nonneg_iff.mpr h),
    add_le_add le_rfl (Complex.arg_le_pi _)⟩

lemma bearing_open {x : ℝ} {z : ℂ} (h : 0 < Y x z) :
    bearing x z ∈ Set.Ioo x (x+π) := by
  obtain ⟨hl,hu⟩ := bearing_closed h.le
  have he : Y x z = ‖z‖*sin (bearing x z-x) := by
    rw [← Y_unit,← Y_scale,bearing_form]
  constructor
  · apply hl.lt_of_ne
    intro hh
    rw [← hh,sub_self,sin_zero,mul_zero] at he
    linarith
  · apply hu.lt_of_ne
    intro hh
    rw [hh,add_sub_cancel_left,sin_pi,mul_zero] at he
    linarith

/-- A point of maximal norm among distinct vertices is strictly exposed.
    Even with flat sides, all the other vertices lie in one open semicircle
    of rays viewed from this point. -/
lemma exposed {p q : ℂ} (h : ‖q‖ ≤ ‖p‖) (hn : q ≠ p) :
    0 < Y ((-p).arg-π/2) (q-p) := by
  let x := (-p).arg-π/2
  have he : Y x p = -‖p‖ := by
    have hh : Y x (-p) = ‖-p‖ := Y_norm _
    rw [Y_neg,norm_neg] at hh; linarith
  change 0 < Y x (q-p)
  have hl := (abs_le.mp ((Y_bound x q).trans h)).1
  rw [Y_sub]
  by_contra! ht
  have hq : Y x q=Y x p := by linarith
  have hu : ‖q‖^2 ≤ ‖p‖^2 := by gcongr
  have h₁ := coord_sq x p
  have h₂ := coord_sq x q
  rw [hq,he] at h₂
  rw [he] at h₁
  have hx : X x p = 0 := by nlinarith
  have hy : X x q = 0 := by nlinarith
  have hz := coord_sq x (q-p)
  rw [Y_sub,X_sub,hq,hx,hy] at hz
  nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hn)]

lemma sin_sector {x : ℝ} (hl : -π < x) (hu : x < 2*π) (hs : 0 ≤ sin x) :
    0 ≤ x ∧ x ≤ π := by
  constructor
  · by_contra! hh
    exact (not_lt_of_ge hs) (sin_neg_of_neg_of_neg_pi_lt hh hl)
  · by_contra! hh
    have h := sin_pos_of_pos_of_lt_pi (show 0 < x-π by linarith) (by linarith)
    rw [sin_sub_pi] at h
    linarith

/-- The list has been cut at a strictly exposed vertex. -/
structure Fan (p : ℤ → ℂ) (s x : ℝ) : Prop where
  closed : ∀ i, p (i+16)=p i
  sides : ∀ i, ‖edge p i‖=s
  positive : 0 < s
  noBack : ∀ i, p (i+2) ≠ p i
  supports : ∀ i j, 0 ≤ det (edge p i) (p j-p i)
  rays : ∀ i, 1 ≤ i → i < 16 → 0 < Y x (p i-p 0)

def rayAngle (p : ℤ → ℂ) (x : ℝ) (i : ℤ) := bearing x (p i-p 0)
def fanDir (p : ℤ → ℂ) (x : ℝ) (i : ℤ) :=
  if i=0 then rayAngle p x 1 else bearing (rayAngle p x i) (edge p i)

variable {p : ℤ → ℂ} {s x : ℝ}

lemma Fan.ray (H : Fan p s x) (i : ℤ) (hl : 1 ≤ i) (hu : i < 16) :
    rayAngle p x i ∈ Set.Ioo x (x+π) :=
  bearing_open (H.rays i hl hu)

lemma Fan.direction (H : Fan p s x) (i : ℤ) :
    edge p i = (s:ℂ)*unit (fanDir p x i) := by
  rw [← H.sides i]
  by_cases h : i=0
  · subst i
    simpa [fanDir,rayAngle,edge] using (bearing_form x (p 1-p 0)).symm
  · simp only [fanDir,h,ite_false]
    exact (bearing_form _ _).symm

lemma Fan.left_projection (H : Fan p s x) {i : ℤ} (hl : 1 ≤ i) (hu : i < 16)
    (w : ℂ) (hw : 0 ≤ det (p i-p 0) w) : 0 ≤ Y (rayAngle p x i) w := by
  have hn : 0 < ‖p i-p 0‖ :=
    (H.rays i hl hu).trans_le ((le_abs_self _).trans (Y_bound _ _))
  rw [← bearing_form x (p i-p 0),det_dir] at hw
  exact nonneg_of_mul_nonneg_right hw hn

lemma Fan.from_start (H : Fan p s x) (i : ℤ) (hl : 1 ≤ i) (hu : i < 16) :
    fanDir p x i ∈ Set.Icc (rayAngle p x i) (rayAngle p x i+π) := by
  have h := H.supports i 0
  unfold edge at h
  rw [det_left] at h
  simp only [fanDir,show i≠0 by omega,ite_false]
  exact bearing_closed (H.left_projection hl hu _ h)

lemma Fan.from_end (H : Fan p s x) (i : ℤ) (hl : 0 ≤ i) (hu : i+1 < 16) :
    fanDir p x i ∈ Set.Icc (rayAngle p x (i+1)) (rayAngle p x (i+1)+π) := by
  rcases hl.eq_or_lt with h|h
  · subst i
    simp [fanDir,pi_pos.le]
  have hs := H.supports i 0
  unfold edge at hs
  rw [det_right] at hs
  have hc := H.left_projection (i:=i+1) (by omega) hu (edge p i) hs
  rw [H.direction,Y_scale,Y_unit] at hc
  have ha := H.from_start i (by omega) (by omega)
  have hb := H.ray i (by omega) (by omega)
  have hd := H.ray (i+1) (by omega) hu
  have hw := sin_sector (show -π < fanDir p x i-rayAngle p x (i+1) by
    linarith [ha.1,hb.1,hd.2]) (by linarith [ha.2,hb.2,hd.1])
    (nonneg_of_mul_nonneg_right hc H.positive)
  exact ⟨by linarith,by linarith⟩

lemma Fan.increases (H : Fan p s x) (i : ℤ) (hl : 0 ≤ i) (hu : i+1 < 16) :
    fanDir p x i ≤ fanDir p x (i+1) := by
  have h₁ := H.from_end i hl hu
  have h₂ := H.from_start (i+1) (by omega) hu
  have hs : 0 ≤ det (edge p i) (edge p (i+1)) := by
    have h := H.supports i (i+1+1)
    unfold edge at h
    rw [det_head] at h
    exact h
  rw [H.direction,H.direction,det_turn] at hs
  have hs' := nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right hs H.positive)
    H.positive
  have hneq : fanDir p x i ≠ fanDir p x (i+1)+π := by
    intro he
    have he' : edge p i = -edge p (i+1) := by
      rw [H.direction,H.direction,he,unit_pi_add,mul_neg]
    apply H.noBack i
    unfold edge at he'
    rw [show i+2=i+1+1 by ring]
    linear_combination he'
  have hlow : -π < fanDir p x (i+1) - fanDir p x i := by
    rcases lt_or_gt_of_ne hneq with h|h
    · linarith
    · linarith [h₁.2,h₂.1]
  exact sub_nonneg.mp (sin_sector hlow (by linarith [h₁.1,h₂.2,pi_pos]) hs').1

lemma Fan.traversal (H : Fan p s x) : Convex16 p s := by
  let f (i : Fin 16) := fanDir p x i.val
  have hm : Monotone f := by
    rw [Fin.monotone_iff_le_succ]
    intro i
    simp only [f,Fin.val_castSucc,Fin.val_succ,Nat.cast_succ]
    exact H.increases _ (by omega) (by omega)
  have hspan : f 15 ≤ f 0+2*π := by
    have h₁ := H.ray 1 (by decide) (by decide)
    have h₂ := H.ray 15 (by decide) (by decide)
    have h₃ := H.from_start 15 (by decide) (by decide)
    change fanDir p x 15 ≤ fanDir p x 0+2*π
    rw [show fanDir p x 0 = rayAngle p x 1 by simp [fanDir]]
    linarith [h₁.1,h₂.2,h₃.2]
  refine ⟨H.positive,turns (2*π) f,H.closed,turns_mono (by linarith [pi_pos]) hm hspan,
    turns_shift _ _,fun i => ?_⟩
  have hh (j : ℤ) : unit (turns (2*π) f (j+16))=unit (turns (2*π) f j) := by
    rw [turns_shift,unit_full]
  rw [← per_val (edge_per H.closed) i,← per_val (f:=fun j => unit (turns (2*π) f j)) hh i,turns_first,H.direction]

#print axioms Fan.traversal

theorem Left16.traversal {P : Fin 16 → ℂ} (H : Left16 P s) :
    Convex16 (repeat16 P) s := by
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun i => ‖P i‖) univ_nonempty
  let p (i : ℤ) := repeat16 P (k.val+i)
  have h (i : ℤ) : p i = P (k+(i:Fin 16)) := by
    unfold p repeat16
    rw [Int.cast_add,Int.cast_natCast,Fin.cast_val_eq_self]
  have hstep (i : ℤ) : edge p i = step16 P (k+(i:Fin 16)) := by
    unfold edge step16
    rw [h,h,Int.cast_add,Int.cast_one,add_assoc]
  have hf : Fan p s ((-P k).arg-π/2) := by
    refine ⟨fun i => ?_,fun i => by rw [hstep,H.sides],H.positive,fun i => ?_,
      fun i j => ?_,fun i hl hu => ?_⟩
    · unfold p
      rw [← add_assoc,repeat_closed]
    · rw [h,h]
      apply H.distinct.ne
      rw [Int.cast_add,Int.cast_ofNat]
      intro he
      have hz := add_left_cancel he
      have ht : (2:Fin 16) = 0 := add_left_cancel (by rw [hz,add_zero])
      exact (by decide : (2:Fin 16) ≠ 0) ht
    · rw [hstep,h,h]
      exact H.support _ _
    · rw [h,h,Int.cast_zero,add_zero]
      apply exposed (hk _ (mem_univ _))
      apply H.distinct.ne
      intro he
      have hz : (i:Fin 16) = 0 := add_left_cancel (by rw [he,add_zero])
      have hh := congrArg Fin.val hz
      rw [Fin.val_intCast] at hh
      norm_num at hh
      omega
  obtain ⟨hs,a,T⟩ := hf.traversal
  refine ⟨hs,(fun j => a (j-k.val)),repeat_closed P,?_,?_,?_⟩
  · exact fun _ _ h' => T.ordered (sub_le_sub h' le_rfl)
  · intro j
    rw [show j+16-(k.val:ℤ)=j-k.val+16 by ring,T.full]
  · intro j
    have he := T.step (j-k.val)
    unfold edge p at he
    rwa [← add_assoc,add_sub_cancel] at he

#print axioms Left16.traversal
end
end A16
