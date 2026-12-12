import WordCheck
import Grid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.NatFactorial

namespace A16
open Real Finset WordCheck
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def window (e : ℤ → ℝ) (k : ℤ) (i : ℕ) : ℝ := e (k+i)

lemma recut (e : ℤ → ℝ) (h : ∀ k, e (k+16) = -e k) (k : ℤ) :
    gridWord (window e k) = gridWord (window e 0) * unit (-(k:ℝ)*gridStep) := by
  let F (j : ℤ) := (e j:ℂ)*unit ((j:ℝ)*gridStep)
  let L (j : ℤ) := ∑ i ∈ range 16, F (j+i)
  have per (j : ℤ) : F (j+16) = F j := by
    unfold F
    rw [h]
    push_cast
    rw [show ((j:ℝ)+16)*gridStep = j*gridStep+π by unfold gridStep; ring,unit_add,
       show unit π = -1 from Complex.exp_pi_mul_I]
    ring
  have eq (j : ℤ) : L (j+1) = L j := by
    let g (i : ℕ) := F (j+i)
    have hh := sum_range_succ' g 16
    rw [sum_range_succ] at hh
    have hg : g 16 = g 0 := by simpa [g] using per j
    rw [hg] at hh
    have haux := add_right_cancel hh
    exact (sum_congr rfl (s₁:=range 16) (f:=fun i : ℕ => F (j+1+i))
      (g:=fun i => g (i+1)) (fun i _ => by unfold g; push_cast; ring_nf)).trans haux.symm
  have equ : L k = L 0 := by
    induction k using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [eq,ih]
    | pred i ih => rw [← eq (-(i:ℤ)-1), sub_add_cancel, ih]
  have hL : L 0 = gridWord (window e 0) := by
    unfold L F gridWord window
    simp
  rw [← hL,← equ]
  unfold gridWord L window
  rw [sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  unfold F
  rw [mul_assoc,← unit_add]
  push_cast
  ring_nf

lemma split16 (f : ℕ → ℝ) :
    ∑ i ∈ range 16, f i =
      (f 0+∑ i ∈ Ico 1 8, f i)+(f 8+∑ i ∈ Ico 9 16, f i) := by
  rw [← sum_range_add_sum_Ico f (show 8 ≤ 16 by decide),
    ← sum_range_add_sum_Ico f (show 1 ≤ 8 by decide),
    sum_eq_sum_Ico_succ_bot (show 8 < 16 by decide)]
  simp

lemma grid_re (e : ℕ → ℝ) :
    (gridWord e).re = e 0+∑ j ∈ Ico 1 8, (e j-e (16-j))*cos (j*gridStep) := by
  let f (i : ℕ) := e i*cos (i*gridStep)
  have h0 : f 0=e 0 := by simp [f]
  have h8 : f 8=0 := by norm_num [f,gridStep,show (8:ℝ)*(π/16) = π/2 by ring]
  have hf : (gridWord e).re = ∑ i ∈ range 16, f i := by
    simp only [gridWord,unit,Complex.re_sum,Complex.mul_re,f,Complex.exp_ofReal_mul_I_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have h := sum_Ico_reflect f 1 (show 8 ≤ 16+1 by decide)
  change (∑ i ∈ Ico 1 8, f (16-i)) = ∑ i ∈ Ico 9 16, f i at h
  rw [hf,split16,h0,h8,zero_add,← h,add_assoc,← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := (mem_Ico.mp hi).2
  unfold f
  rw [Nat.cast_sub (show i ≤ 16 by omega),Nat.cast_ofNat,
    show (16-(i:ℝ))*gridStep = π-i*gridStep by unfold gridStep; ring,cos_pi_sub]
  ring

lemma grid_im (e : ℕ → ℝ) :
    (gridWord e).im = e 8+∑ j ∈ Ico 1 8, (e (8-j)+e (8+j))*cos (j*gridStep) := by
  let f (i : ℕ) := e i*sin (i*gridStep)
  have h0 : f 0=0 := by simp [f]
  have h8 : f 8=e 8 := by norm_num [f,gridStep,show (8:ℝ)*(π/16) = π/2 by ring]
  have hf : (gridWord e).im = ∑ i ∈ range 16, f i := by
    simp only [gridWord,unit,Complex.im_sum,Complex.mul_im,f,Complex.exp_ofReal_mul_I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  have h := sum_Ico_reflect f 1 (show 8 ≤ 8+1 by decide)
  change (∑ i ∈ Ico 1 8, f (8-i)) = ∑ i ∈ Ico 1 8, f i at h
  have hk : (∑ i ∈ Ico 1 8, f (8+i)) = ∑ i ∈ Ico 9 16, f i := sum_Ico_add f 1 8 8
  rw [hf,split16,h0,h8,zero_add,← hk,add_left_comm,← h,← sum_add_distrib]
  congr 1
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := (mem_Ico.mp hi).2
  unfold f
  rw [Nat.cast_sub (show i ≤ 8 by omega),Nat.cast_add,Nat.cast_ofNat,
    show (8-(i:ℝ))*gridStep = π/2-i*gridStep by unfold gridStep; ring,sin_pi_div_two_sub,
    show (8+(i:ℝ))*gridStep = π/2- -(i*gridStep) by unfold gridStep; ring,sin_pi_div_two_sub,cos_neg]
  ring

def weight : ℕ → ℤ
  | 1 => 19616
  | 2 => 18478
  | 3 => 16629
  | 4 => 14142
  | 5 => 11111
  | 6 => 7654
  | 7 => 3902
  | _ => 0

lemma weight_bound (j : ℕ) (hj : j ∈ Ico 1 8) :
    |(weight j:ℝ) - 20000 * cos (j*gridStep)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have dist (w : ℝ) (h₁ : 0 ≤ w) (h₂ : w ≤ 4) :
      |w*gridStep - w*0.19635| ≤ 0.000004 := by
    unfold gridStep
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_d6.le h₁,
      mul_le_mul_of_nonneg_left Real.pi_lt_d6.le h₁]
  by_cases h : j ≤ 4
  · have h0 : |(j:ℝ)*0.19635| ≤ 1 := by
      have h1 : (j:ℝ) ≤ 4 := by exact_mod_cast h
      have h2 : (0:ℝ) ≤ j := by positivity
      rw [abs_le]; constructor <;> linarith
    have h1 := Real.abs_cos_sub_sum_range_le h0 5
    have h2 := (Real.abs_cos_sub_cos_le (j*gridStep) (j*0.19635)).trans
      (dist _ (by positivity) (by exact_mod_cast h))
    interval_cases j <;>
      norm_num [sum_range_succ, weight, gridStep,abs_le] at h1 h2 ⊢ <;>
      constructor <;> linarith [Real.pi_lt_d6,Real.pi_gt_d6]
  · have hf : cos (j*gridStep) = sin ((8-(j:ℝ))*gridStep) := by
      rw [show (8-(j:ℝ))*gridStep = π/2-j*gridStep by unfold gridStep; ring,
        Real.sin_pi_div_two_sub]
    rw [hf]
    have h0 : |(8-(j:ℝ))*0.19635| ≤ 1 := by
      have h1 : 4 < (j:ℝ) := by exact_mod_cast (not_le.mp h)
      have h2 : (j:ℝ) < 8 := by exact_mod_cast hu
      rw [abs_le]; constructor <;> linarith
    have h1 := Real.abs_sin_sub_sum_range_le h0 5
    have h2 := (Real.abs_sin_sub_sin_le ((8-(j:ℝ))*gridStep) ((8-j)*0.19635)).trans
      (dist _ (by linarith [show (j:ℝ) < 8 by exact_mod_cast hu])
        (by linarith [show 4 < (j:ℝ) by exact_mod_cast (not_le.mp h)]))
    have hj' : 5 ≤ j := by omega
    interval_cases j <;>
      norm_num [sum_range_succ, weight, gridStep,abs_le] at h1 h2 ⊢ <;>
      constructor <;> linarith [Real.pi_lt_d6,Real.pi_gt_d6]

def scoring (d : ℕ → D) := score (d 1) (d 2) (d 3) (d 4) (d 5) (d 6) (d 7)

def coord (d : ℕ → D) : ℝ :=
  1 + ∑ j ∈ Ico 1 8, (val (d j):ℝ)*2*cos (j*gridStep)

lemma score_error (d : ℕ → D) : |(scoring d:ℝ)-10000*coord d| ≤ 7 := by
  have he : scoring d = 10000 + ∑ j ∈ Ico 1 8, val (d j)*weight j := by
    rw [sum_Ico_eq_sub _ (show 1 ≤ 8 by decide)]
    norm_num [scoring,score,sum_range_succ,weight]
    ring
  let f (j : ℕ) : ℝ := (val (d j):ℝ)*((weight j:ℝ)-20000*cos (j*gridStep))
  have h (j : ℕ) (hj : j ∈ Ico 1 8) : |f j| ≤ 1 := by
    have hv : |(val (d j):ℝ)| ≤ 1 := by cases d j <;> norm_num [WordCheck.val]
    unfold f
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans (weight_bound j hj)
  have hh := (abs_sum_le_sum_abs f _).trans (sum_le_card_nsmul _ _ _ h)
  have id : (scoring d:ℝ) - 10000*coord d = ∑ i ∈ Ico 1 8, f i := by
    rw [he]
    push_cast
    unfold coord
    rw [mul_add,mul_one,add_sub_add_left_eq_sub, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold f; ring
  rw [id]
  exact hh.trans (by norm_num [Nat.card_Ico])

lemma small_score (d : ℕ → D) {k : ℕ}
    (h : 10000*|coord d|+7 ≤ (k:ℝ)) : (scoring d).natAbs ≤ k := by
  have hh := abs_le.mp (score_error d)
  have h1 : |(scoring d:ℝ)| ≤ (k:ℝ) :=
    abs_le.mpr (by constructor <;> linarith [le_abs_self (coord d),neg_le_abs (coord d)])
  have h2 : |scoring d| ≤ (k:ℤ) := by exact_mod_cast h1
  rw [abs_le] at h2
  omega

def digit (v : ℝ) : D := by
  classical
  exact if v = 0 then .o else if v = 1 then .p else .m

def xd (e : ℕ → ℝ) (j : ℕ) := digit (e 0*(e j-e (16-j))/2)
def yd (e : ℕ → ℝ) (j : ℕ) := digit (e 8*(e (8-j)+e (8+j))/2)

lemma pair_digits {u v x y : ℝ} (hu : |u|=1) (hv : |v|=1) (hx : |x|=1) (hy : |y|=1) :
    (val (digit (u*(x-y)/2)):ℝ) = u*(x-y)/2 ∧
    (val (digit (v*(x+y)/2)):ℝ) = v*(x+y)/2 ∧
    fit (digit (u*(x-y)/2)) (digit (v*(x+y)/2)) = true := by
  have casesign {s : ℝ} (hs : |s|=1) : s=1 ∨ s= -1 := by
    rcases le_total 0 s with h|h
    · left; rwa [abs_of_nonneg h] at hs
    · right; rw [abs_of_nonpos h] at hs; linarith
  rcases casesign hu with rfl|rfl <;> rcases casesign hv with rfl|rfl <;>
    rcases casesign hx with rfl|rfl <;> rcases casesign hy with rfl|rfl <;>
    norm_num [fit,digit,WordCheck.val]

lemma digit_info (e : ℕ → ℝ) (he : ∀ j, |e j|=1) :
    (∀ j ∈ Ico 1 8, (val (xd e j):ℝ)=e 0*(e j-e (16-j))/2) ∧
    (∀ j ∈ Ico 1 8, (val (yd e j):ℝ)=e 8*(e (8-j)+e (8+j))/2) ∧
    (∀ j ∈ Ico 1 8, fit (xd e j) (yd e (8-j))=true) := by
  refine ⟨fun j _ => (pair_digits (he 0) (he 8) (he j) (he (16-j))).1,
    fun j _ => (pair_digits (he 0) (he 8) (he (8-j)) (he (8+j))).2.1, ?_⟩
  intro j hj
  have hj' := (mem_Ico.mp hj).2
  unfold xd yd
  rw [show 8-(8-j)=j by omega,show 8+(8-j)=16-j by omega]
  exact (pair_digits (he 0) (he 8) (he j) (he (16-j))).2.2

lemma lift_grid (e : ℕ → ℝ) (he : ∀ j, |e j|=1) :
    coord (xd e) = e 0*(gridWord e).re ∧ coord (yd e) = e 8*(gridWord e).im := by
  have sq (j) : e j*e j=1 := by
    rw [← sq,← sq_abs,he]; norm_num
  obtain ⟨hx,hy,_⟩ := digit_info e he
  unfold coord
  rw [grid_re,grid_im,mul_add,mul_add,mul_sum,mul_sum,sq,sq]
  constructor
  · congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [hx i hi]; ring
  · congr 1
    refine sum_congr rfl (fun i hi => ?_)
    rw [hy i hi]; ring

lemma digit_selection (e : ℕ → ℝ) (he : ∀ i, |e i|=1)
    (him : |(gridWord e).im| < 0.0104) (hre : |(gridWord e).re| < 0.107) :
    [yd e 1,yd e 2,yd e 3,yd e 4,yd e 5,yd e 6,yd e 7]=[.m,.o,.p,.m,.p,.o,.m] ∧
    [xd e 1,xd e 2,xd e 3,xd e 4,xd e 5,xd e 6,xd e 7]=[.o,.m,.o,.o,.o,.p,.o] := by
  have H := (digit_info e he).2.2
  have hy : (scoring (yd e)).natAbs ≤ 111 := by
    apply small_score
    rw [(lift_grid e he).2,abs_mul,he,one_mul]
    norm_num
    linarith
  have hx : (scoring (xd e)).natAbs ≤ 1077 := by
    apply small_score
    rw [(lift_grid e he).1,abs_mul,he,one_mul]
    norm_num
    linarith
  apply screen _ _ _ _ _ _ _ hy _ _ _ _ _ _ _ _ hx
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨H 1 (by decide),H 2 (by decide)⟩, H 3 (by decide)⟩,
    H 4 (by decide)⟩,H 5 (by decide)⟩, H 6 (by decide)⟩, H 7 (by decide)⟩

lemma pair_recovery (e : ℕ → ℝ) (he : ∀ i, |e i|=1) {j : ℕ} (hj : j ∈ Ico 1 8) :
    e j = e 0*(val (xd e j):ℝ)+e 8*(val (yd e (8-j)):ℝ) ∧
    e (16-j) = e 8*(val (yd e (8-j)):ℝ)-e 0*(val (xd e j):ℝ) := by
  have sq' (i) : e i^2 = 1 := by rw [← sq_abs,he]; norm_num
  have h0 := mem_Ico.mp hj
  have hk : 8-j ∈ Ico 1 8 := mem_Ico.mpr (by omega)
  obtain ⟨hx,hy,_⟩ := digit_info e he
  rw [hx j hj,hy (8-j) hk,show 8-(8-j)=j by omega,show 8+(8-j)=16-j by omega]
  constructor <;> ring_nf <;> rw [sq',sq'] <;> ring

def block (e : ℕ → ℝ) : List ℝ :=
  [e 0,e 1,e 2,e 3,e 4,e 5,e 6,e 7,e 8,e 9,e 10,e 11,e 12,e 13,e 14,e 15]

theorem chosen_word (e : ℕ → ℝ) (he : ∀ i, |e i|=1)
    (him : |(gridWord e).im| < 0.0104) (hre : |(gridWord e).re| < 0.107) :
    ∃ k : ℕ, k<32 ∧ block e = (turn k).map Int.cast := by
  have h := digit_selection e he him hre
  have h1 := pair_recovery e he (j:=1) (by decide)
  have h2 := pair_recovery e he (j:=2) (by decide)
  have h3 := pair_recovery e he (j:=3) (by decide)
  have h4 := pair_recovery e he (j:=4) (by decide)
  have h5 := pair_recovery e he (j:=5) (by decide)
  have h6 := pair_recovery e he (j:=6) (by decide)
  have h7 := pair_recovery e he (j:=7) (by decide)
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨⟨y1,y2,y3,y4,y5,y6,y7⟩,x1,x2,x3,x4,x5,x6,x7⟩ := h
  norm_num [x1,x2,x3,x4,x5,x6,x7,y1,y2,y3,y4,y5,y6,y7,WordCheck.val] at h1 h2 h3 h4 h5 h6 h7
  have dec (i) : e i = 1 ∨ e i = -1 := by
    rcases le_total 0 (e i) with h|h
    · left; simpa only [abs_of_nonneg h] using he i
    · right; have h' := he i; rw [abs_of_nonpos h] at h'; linarith
  obtain ⟨s1,s2,s3,s4⟩ := decode_shifts
  rcases dec 0 with a|a <;> rcases dec 8 with b|b
  · refine ⟨8,by decide,?_⟩
    rw [← s1]
    norm_num [block,decode,WordCheck.val,List.zipWith,List.reverse,List.reverseAux,
      h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,a,b]
  · refine ⟨7,by decide,?_⟩
    rw [← s2]
    norm_num [block,decode,WordCheck.val,List.zipWith,List.reverse,List.reverseAux,
      h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,a,b]
  · refine ⟨23,by decide,?_⟩
    rw [← s3]
    norm_num [block,decode,WordCheck.val,List.zipWith,List.reverse,List.reverseAux,
      h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,a,b]
  · refine ⟨24,by decide,?_⟩
    rw [← s4]
    norm_num [block,decode,WordCheck.val,List.zipWith,List.reverse,List.reverseAux,
      h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,h7.1,h7.2,a,b]

def move {α : Type} [Neg α] : List α → List α
  | [] => []
  | x :: xs => xs ++ [-x]

def moves : ℕ → List ℤ → List ℤ
  | 0, w => w
  | n+1, w => move (moves n w)

theorem back : ∀ k : Fin 32, moves (32-k.val) (turn k.val) = base := by
  decide +kernel

lemma stepBlock (e : ℤ → ℝ) (h : ∀ j, e (j+16) = -e j) (k : ℤ) :
    block (window e (k+1)) = move (block (window e k)) := by
  norm_num [block,window,move,add_assoc,h]

theorem sign_selection (e : ℤ → ℝ) (he : ∀ i, |e i|=1)
    (h : ∀ j, e (j+16) = -e j)
    (hD : sin (gridStep/2)*‖gridWord (window e 0)‖ < 0.0104)
    (hW : ‖gridWord (window e 0)‖ < 0.107) :
    ∃ k : ℤ, block (window e k) = base.map Int.cast := by
  obtain ⟨k,h1,h2⟩ := cut_choice _ hD hW
  rw [← recut e h k] at h1 h2
  obtain ⟨j,hj,hj'⟩ := chosen_word (window e k) (fun i => he _) h1 h2
  have hmap (l : List ℤ) : move (l.map (Int.cast : ℤ → ℝ)) =
      (move l).map (Int.cast : ℤ → ℝ) := by
    cases l <;> simp [move]
  have shift (n : ℕ) :
      block (window e (k+n)) = (moves n (turn j)).map Int.cast := by
    induction n with
    | zero => simpa [moves] using hj'
    | succ n ih =>
        rw [Nat.cast_succ,← add_assoc,stepBlock _ h, ih,hmap,moves]
  have hb : moves (32-j) (turn j) = base := back ⟨j,hj⟩
  exact ⟨k+((32-j:ℕ):ℤ),by rw [shift,hb]⟩

#print axioms back
#print axioms sign_selection
end
end A16
