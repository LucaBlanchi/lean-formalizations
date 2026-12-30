module

public import Proofs.TwistSplit
public import Proofs.TwistDual

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (ρ : Act G M) (S : AddSubgroup M)
def Preserved (ρ : Act G M) (S : AddSubgroup M) :=
  ∀ g x, x ∈ S → op ρ g x ∈ S

def induced (h : Preserved ρ S) : Act G (M ⧸ S) where
  toFun g := QuotientAddGroup.map S S (op ρ g) (fun x hx => h _ x hx)
  map_one' := by
    apply AddMonoidHom.ext
    intro x; obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (op ρ 1 a) = QuotientAddGroup.mk a
    unfold op; rw [map_one]; rfl
  map_mul' x y := by
    apply AddMonoidHom.ext
    intro b; obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective b
    change QuotientAddGroup.mk (op ρ (x*y) a) = QuotientAddGroup.mk (op ρ x (op ρ y a))
    rw [op_mul]; rfl

lemma induced_inter (h : Preserved ρ S) :
    Inter ρ (induced ρ S h) (QuotientAddGroup.mk' S) := fun _ => rfl

lemma induced_eq (h : Preserved ρ S) {g : G} (hg : ρ g = 1) : induced ρ S h g = 1 := by
  apply AddMonoidHom.ext
  intro x; obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (op ρ g a) = QuotientAddGroup.mk a
  unfold op; rw [hg]; rfl

lemma multiple_preserved (m : ℕ) : Preserved ρ (multiples M m) := by
  rintro g _ ⟨x,rfl⟩
  exact ⟨op ρ g x,(map_nsmul (op ρ g) _ _).symm⟩

abbrev onMod (m : ℕ) := induced ρ (multiples M m) (multiple_preserved ρ m)

abbrev Chars (M : Type) [AddCommGroup M] := (M →+ AddCircle (1:ℚ)) → AddCircle (1:ℚ)

def charsShift (f : M →+ M) : Chars M →+ Chars M :=
  AddMonoidHom.mk' (fun c l => c (l.comp f)) (fun _ _ => rfl)

def charsShiftAct : Act G (Chars M) where
  toFun g := charsShift (op ρ g)
  map_one' := by unfold op; rw [map_one]; rfl
  map_mul' a b := by rw [op_mul]; rfl

def mark (M : Type) [AddCommGroup M] : M →+ Chars M :=
  AddMonoidHom.mk' (fun x c => c x) (fun x y => funext (fun c => map_add c x y))

end ProfiniteFibres.Ordinary.Twisted
