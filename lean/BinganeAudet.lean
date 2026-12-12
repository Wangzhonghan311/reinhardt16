import Feasibility
import Mathlib.Data.Fin.VecNotation

/- Explicit Bingane–Audet coordinates in the complex plane. -/
namespace A16
open Real Finset
open scoped ComplexConjugate Fin.CommRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

def vec (j : ℕ) : ℂ := unit (π/2-(j:ℝ)*tStar)
def mirror (z : ℂ) : ℂ := -conj z
def anchor := vec 1-vec 3+vec 4-vec 5

def baVertex : ℕ → ℂ
  | 0 => 0
  | 1 => mirror (vec 1-vec 2)
  | 2 => mirror (vec 1-vec 3)
  | 3 => mirror anchor
  | 4 => anchor+vec 7
  | 5 => anchor+vec 6
  | 6 => anchor+vec 5
  | 7 => vec 1
  | 8 => vec 0
  | 9 => mirror (vec 1)
  | 10 => mirror (anchor+vec 5)
  | 11 => mirror (anchor+vec 6)
  | 12 => mirror (anchor+vec 7)
  | 13 => anchor
  | 14 => vec 1-vec 3
  | 15 => vec 1-vec 2
  | _ => 0

def binganeAudet (k : ℤ) : ℂ := baVertex (k:Fin 16).val

lemma ba_closed (k : ℤ) : binganeAudet (k+16) = binganeAudet k := by
  rw [binganeAudet,cast16]; rfl

lemma vec_re (j : ℕ) : (vec j).re = sin (j*tStar) := by
  rw [vec,unit_re,cos_pi_div_two_sub]
lemma vec_im (j : ℕ) : (vec j).im = cos (j*tStar) := by
  rw [vec,unit_im,sin_pi_div_two_sub]

lemma mirror_unit (x : ℝ) : mirror (unit (π/2-x)) = unit (π/2+x) := by
  rw [mirror,unit_conj,← unit_pi_add]
  congr 1
  ring

lemma mirror_zero : mirror (vec 0) = vec 0 := by simpa [vec] using mirror_unit 0

lemma qRef0 : qRef 0 = (anchor+vec 7)-mirror (anchor+vec 7) := by
  have he : rStar = 2*(anchor+vec 7).re := by
    unfold anchor rStar radius
    simp only [Complex.add_re,Complex.sub_re,vec_re]
    norm_num
    ring
  change (rStar:ℂ) = _
  rw [he,mirror]
  apply Complex.ext <;>
    simp only [Complex.ofReal_im,Complex.ofReal_re,Complex.sub_re,Complex.sub_im,
      Complex.neg_re,Complex.neg_im,Complex.conj_re,Complex.conj_im] <;> ring

lemma qRef16 : qRef 16 = -((anchor+vec 7)-mirror (anchor+vec 7)) := by
  rw [← qRef0]; rfl

lemma qRef_low (j : ℕ) (h : 1 ≤ j) (hj : j ≤ 8) : qRef j = vec (8-j) := by
  simp only [qRef,show j≠0 by omega,show j≠16 by omega,ite_false,vec,psi,Nat.cast_sub hj,
    Nat.cast_ofNat]
  congr 1
  ring

lemma qRef_high (j : ℕ) (h : 8 ≤ j) (hj : j < 16) : qRef j = mirror (vec (j-8)) := by
  simp only [qRef,show j≠0 by omega,show j≠16 by omega,ite_false,vec,psi,Nat.cast_sub h,
    Nat.cast_ofNat,mirror_unit]

def correspondence : Equiv.Perm (Fin 16) where
  toFun := ![12,4,5,13,6,14,15,7,8,0,1,9,2,10,11,3]
  invFun := ![9,10,12,15,1,2,4,7,8,11,13,14,0,3,5,6]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def qList : ℕ → ℂ
  | 0 => (anchor+vec 7)-mirror (anchor+vec 7)
  | 16 => -((anchor+vec 7)-mirror (anchor+vec 7))
  | i => if i ≤ 8 then vec (8-i) else mirror (vec (i-8))

lemma qRef_list (i : ℕ) (hi : i ≤ 16) : qRef i = qList i := by
  by_cases h : i=0
  · subst i; exact qRef0
  by_cases h' : i=16
  · subst i; exact qRef16
  rcases le_total i 8 with hh|hh
  · rw [qRef_low i (by omega) hh]
    unfold qList
    split <;> first | omega | simp [hh]
  · rw [qRef_high i hh (by omega)]
    unfold qList
    split <;> try omega
    split
    · rw [show i=8 by omega]; exact mirror_zero
    · rfl

/-- Every signed edge of the reference is an actual consecutive edge
    between the displayed vertices, in the specified permutation. -/
theorem ba_correspondence (i : Fin 16) :
    edge binganeAudet (correspondence i).val = signedRef i.val := by
  rw [signedRef,qRef_list (i.val+1) (by omega),qRef_list i.val (by omega)]
  have h0 : conj (vec 0) = -vec 0 := by
    rw [← neg_inj,neg_neg]; exact mirror_zero
  fin_cases i <;>
    norm_num [edge,binganeAudet,correspondence,Fin.val_intCast,baVertex,anchor,
      label,WordCheck.base,qList,mirror,map_sub,map_add,h0] <;> ring

theorem ba_matches : Matches binganeAudet 0 := by
  exact ⟨correspondence,fun i => by rw [ba_correspondence,unit_zero,one_mul]⟩

def baDir (i : Fin 16) : ℝ :=
  let t := refDir (correspondence.symm i).val
  if i.val < 4 then t-π else if i.val < 12 then t else t+π

lemma ba_strict : StrictMono baDir := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [baDir,correspondence,refDir] <;>
    linarith [reference.low,beta_bounds.2,beta_bounds.1]

lemma ba_span : baDir 15 < baDir 0+2*π := by
  norm_num [baDir,correspondence,refDir]
  linarith [reference.low]

lemma ba_step (i : Fin 16) : edge binganeAudet i.val = (side:ℂ)*unit (baDir i) := by
  obtain ⟨j,rfl⟩ := correspondence.surjective i
  rw [ba_correspondence,signedRef,qRef_step _ j.isLt,baDir,Equiv.symm_apply_apply]
  fin_cases j <;> norm_num [correspondence,label,WordCheck.base,unit_pi_add,unit_pi_sub]

def baLift := turns (2*π) baDir

lemma ba_step_all (i : ℤ) : edge binganeAudet i = (side:ℂ)*unit (baLift i) := by
  have hp (j : ℤ) : unit (baLift (j+16)) = unit (baLift j) := by
    rw [baLift,turns_shift,unit_full]
  have he := per_val (f:=fun j => unit (baLift j)) hp i
  rw [← per_val (edge_per ba_closed) i,← he,ba_step,baLift,turns_first]

theorem ba_convex : Convex16 binganeAudet side := by
  refine ⟨by linarith [side_pos],baLift,ba_closed,?_,turns_shift _ _,ba_step_all⟩
  exact turns_mono (by linarith [pi_pos]) ba_strict.monotone ba_span.le

theorem ba_small : Small binganeAudet := reference_small ba_closed ba_matches

theorem ba_unit : ‖binganeAudet 8-binganeAudet 0‖ = 1 := by
  change ‖vec 0 - 0‖ = 1
  rw [sub_zero,vec,norm_unit]

#print axioms ba_correspondence
#print axioms ba_convex
#print axioms ba_small
#print axioms ba_unit
end
end A16
