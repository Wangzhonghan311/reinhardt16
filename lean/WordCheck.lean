import Std

/- Independent, kernel-reduced integer part of the sign screen.
   No external decision procedure, runtime evaluation or generated proof data. -/
namespace A16.WordCheck

inductive D where
  | m | o | p
  deriving DecidableEq

open D

instance (P : D → Prop) [∀ x, Decidable (P x)] : Decidable (∀ x, P x) :=
  decidable_of_iff (P m ∧ P o ∧ P p)
    ⟨fun h x => by cases x
                   · exact h.1
                   · exact h.2.1
                   · exact h.2.2,
     fun h => ⟨h m, h o, h p⟩⟩

def val : D → Int
  | m => -1
  | o =>  0
  | p =>  1

def score (a b c d e f g : D) : Int :=
  10000 + 19616 * val a + 18478 * val b + 16629 * val c + 14142 * val d
    + 11111 * val e + 7654 * val f + 3902 * val g

def fit (a b : D) : Bool := (a == o) != (b == o)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

theorem screen : ∀ a b c d e f g : D, (score a b c d e f g).natAbs ≤ 111 →
    ∀ h i j k l r s : D,
    (fit h g && fit i f && fit j e && fit k d && fit l c && fit r b && fit s a) = true →
    (score h i j k l r s).natAbs ≤ 1077 →
    [a,b,c,d,e,f,g] = [m,o,p,m,p,o,m] ∧ [h,i,j,k,l,r,s] = [o,m,o,o,o,p,o] := by
  decide +kernel

def base : List Int := [-1,1,1,-1,1,-1,-1,1,1,-1,-1,1,-1,1,1,-1]

def turn (k : Nat) : List Int :=
  let full := base ++ base.map (fun v => -v)
  ((full ++ full).drop k).take 16

def decode (x y : Int) : List Int :=
  let vx := [o,m,o,o,o,p,o].map (fun t => x * val t)
  let vy := [m,o,p,m,p,o,m].reverse.map (fun t => y * val t)
  [x] ++ List.zipWith (· + ·) vx vy ++ [y] ++
    (List.zipWith (fun a b => b - a) vx vy).reverse

theorem decode_shifts :
    decode 1 1 = turn 8 ∧ decode 1 (-1) = turn 7 ∧
    decode (-1) 1 = turn 23 ∧ decode (-1) (-1) = turn 24 := by
  decide +kernel

#print axioms screen
#print axioms decode_shifts
end A16.WordCheck
