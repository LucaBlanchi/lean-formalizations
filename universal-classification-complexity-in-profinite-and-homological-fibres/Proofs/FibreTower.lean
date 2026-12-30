module

public import Proofs.BaseTower

@[expose] public noncomputable section

namespace ProfiniteFibres.Tower
open Classical
open Filter Monoid FreeBase SemidirectProduct ProfiniteFibres.Dilation

variable {Y K : Type} [Group K]

variable {A : Type} [CommGroup A] [IsMulTorsionFree A]
    {j : RankFour →* A} (h : Localized j)

include h in
lemma enumerable : Countable A := by
  have := fp_four
  have : Countable RankFour := countable
  choose n a ha using h.clear
  apply Function.Injective.countable (f:=fun x => (n x,a x))
  intro x y he
  rw [Prod.mk.injEq] at he
  apply pow_left_injective (power_ne (n x))
  dsimp only
  rw [ha,he.1,he.2,ha]

def tests {G : Type} [Group G] (F : Type) [Group F] : G →* ((G →* F) → F) :=
  MonoidHom.pi fun f => f

def Uniform {A : Type} [CommGroup A] (U : Subgroup A) :=
  ∀ (f : MulAut A) x, x ∈ U → f x ∈ U

include h in
lemma fibre_tower : ∃ U : ℕ → Subgroup A, Farber U ∧ ∀ n, Uniform (U n) := by
  have := enumerable h
  have := residual h
  obtain ⟨k,N,_,hs⟩ := witnesses (fun _ => MonoidHom.id A) (fun _ h => Eventually.of_forall fun _ => h)
  let F (i) := A ⧸ (N i).toSubgroup
  let V (i) := (tests (G:=A) (F i)).ker
  have hv (i) : (V i).FiniteIndex := by
    have := finite_tests h (F i)
    unfold V
    infer_instance
  have hm (i) (x : A) : x ∈ V i ↔ ∀ f : A →* F i, f x = 1 :=
    ⟨fun hx f => congrFun (show tests (F i) x = 1 from hx) f,fun hx => funext hx⟩
  refine ⟨cuts V,cuts_farber _ (fun x hx => ?_),?_⟩
  · obtain ⟨i,hi⟩ := hs x hx
    exact ⟨i,fun he => hi ((hm i x).mp he (test (N i)))⟩
  apply cuts_stable V (fun f : MulAut A => ⇑f)
  intro n i x hx
  exact (hm n _).mpr fun f => (hm n x).mp hx (f.comp i.toMonoidHom)

end ProfiniteFibres.Tower
