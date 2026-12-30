module

public import Proofs.Slice
public import Proofs.ScaledGroups

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]
variable {X H : Type} [Group H] {π : FreeGroup X →* H}
  {ρ : FreeGroup X → Base Y →* MulAut RankFour}

variable {R Q : Type} [Group R] [Group Q] (I : Input (FreeGroup Y) R Q)

def largeInput : Input (FreeGroup (Big Y)) R Q where
  π := I.π
  onto := I.onto
  centerless := I.centerless
  invisible := I.invisible
  μ := I.μ.comp (remember Y)
  ν := I.ν.comp (remember Y)
  agree b := I.agree _
  hits r s he := by
    obtain ⟨x,hx,hy⟩ := I.hits r s he
    exact ⟨shiftWord Y 0 x,by simp [remembered,hx],by simp [remembered,hy]⟩

lemma large_pair (w : R) (x : Base (Big Y)) :
    (largeInput I).pair w x = I.pair w (diagonal (remember Y) x) := by
  induction x using Coprod.induction_on with
  | inl a => rfl
  | inr b => rfl
  | mul x y hx hy => rw [map_mul,map_mul (diagonal _),map_mul,hx,hy]

lemma diag_twist (v : FreeGroup (Big Y)) (x : Base (Big Y)) :
    diagonal (remember Y) (twist v x) = twist (remember Y v) (diagonal (remember Y) x) := by
  induction x using Coprod.induction_on with
  | inl a => rfl
  | inr b => simp [diagonal]
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy,map_mul]

def bigAction (ρ : FreeGroup X → Base Y →* MulAut RankFour) (x : FreeGroup X) :=
  (ρ x).comp (diagonal (remember Y))

lemma big_mounted (h : Mounted π ρ) : Mounted π (bigAction ρ) := by
  obtain ⟨R,Q,_,_,I,σ,w,hr,hw,heq,hn⟩ := h
  refine ⟨R,Q,_,_,largeInput I,σ,w,hr,?_,heq,hn⟩
  intro a
  apply MonoidHom.ext
  intro g
  simp only [bigAction,hw,Input.action,MonoidHom.comp_apply,large_pair]

lemma big_recipe (h : FiniteRecipe ρ) : FiniteRecipe (bigAction ρ) := by
  obtain ⟨A,B,E,t,hA,hB,hE,ht,he⟩ := h
  exact ⟨A.comp (diagonal (remember Y)),B.comp (diagonal (remember Y)),E,t,
    fun _ => hA _,fun _ => hB _,hE,ht,fun w b => he w (remember Y b)⟩

end ProfiniteFibres.Tower
