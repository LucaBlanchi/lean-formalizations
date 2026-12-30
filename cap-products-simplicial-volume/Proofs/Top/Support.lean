module

public import Proofs.Top.Basic

/-! Supports inside a region, and filling cycles within that same region. -/
@[expose] public noncomputable section
namespace CapVolume.Top
open Projective Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X}

variable {c b : Sc X m} {x : Sing X m} {P Q : Sing X m → Prop}

def Carries (P : Sing X m → Prop) (c : Sc X m) := ∀ x ∈ c.support, P x
def Within (U : Set X) (x : Sing X m) := ∀ t, run x t ∈ U
abbrev Inside (U : Set X) (c : Sc X m) := Carries (Within U) c

lemma Carries.mono (h : Carries P c) (k : ∀ x, P x → Q x) : Carries Q c :=
  fun _ m => k _ (h _ m)

lemma carries_cell (h : P x) : Carries P (cell x) := by
  intro y t
  have e : y = x := by simpa [cell] using t
  exact e.symm ▸ h

lemma Carries.add (h : Carries P c) (k : Carries P b) : Carries P (c+b) := by
  intro x t
  exact (mem_union.mp (Finsupp.support_add t)).elim (h _) (k _)

lemma Carries.sum {α : Type*} {S : Finset α} {f : α → Sc X m}
    (h : ∀ i ∈ S, Carries P (f i)) : Carries P (∑ i ∈ S, f i) := by
  intro x k
  by_contra v
  apply Finsupp.mem_support_iff.mp k
  rw [Finsupp.finsetSum_apply]
  exact sum_eq_zero fun i hi => not_not.mp fun w =>
    v (h i hi _ (Finsupp.mem_support_iff.mpr w))

lemma Carries.map {f : Sc X m →ₗ[F] Sc Y n} {R : Sing Y n → Prop}
    (h : Carries P c) (g : ∀ x, P x → Carries R (f (cell x))) : Carries R (f c) := by
  intro y ht
  by_contra v
  apply Finsupp.mem_support_iff.mp ht
  have e : c = ∑ x ∈ c.support, c x • cell x := by simp [cell];exact (Finsupp.sum_single c).symm
  rw [e,map_sum,Finsupp.finsetSum_apply]
  refine sum_eq_zero fun x hs => ?_
  have t : f (cell x) y = 0 := not_not.mp fun t =>
    v (g _ (h _ hs) _ (Finsupp.mem_support_iff.mpr t))
  rw [map_smul,Finsupp.smul_apply,t,smul_zero]

lemma Carries.ext {M : Type*} [AddCommGroup M] [Module F M] {f g : Sc X m →ₗ[F] M}
    (h : Carries P c) (u : ∀ x, P x → f (cell x) = g (cell x)) : f c = g c := by
  have e : c = ∑ x ∈ c.support, c x • cell x := by simp [cell];exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact sum_congr rfl fun x hs => by rw [map_smul,map_smul,u x (h x hs)]

lemma Within.face {x : Sing X (m+1)} (h : Within U x) (i : ℕ) :
    Within U (CapVolume.face i x) := fun _ => h _

lemma inside_univ (c : Sc X m) : Inside Set.univ c := by intro x _ t;trivial

lemma inside_mono (h : Inside U c) (k : U ⊆ V) : Inside V c :=
  h.mono (fun _ z _ => k (z _))

lemma inside_inter (h : Inside U c) (k : Inside V c) : Inside (U ∩ V) c :=
  fun x m t => ⟨h x m t,k x m t⟩

lemma inside_bd {c : Sc X (m+1)} (h : Inside U c) : Inside U (bd c) := by
  refine h.map (f:=bd) fun x hs => ?_
  rw [bd_cell]
  exact Carries.sum fun _ _ => carries_cell (hs.face _)

def Fills (U : Set X) (c : Sc X m) := ∃ a : Sc X (m+1), Inside U a ∧ bd a = c

lemma Fills.mono (h : Fills U c) (k : U ⊆ V) : Fills V c := by
  obtain ⟨a,t,e⟩ := h
  exact ⟨a,inside_mono t k,e⟩

lemma Fills.add (h : Fills U c) (k : Fills U b) : Fills U (c+b) := by
  obtain ⟨a,t,e⟩ := h
  obtain ⟨d,r,f⟩ := k
  exact ⟨a+d,t.add r,by rw [map_add,e,f]⟩

lemma Fills.cancel (h : Fills U (c+b)) (k : Fills U b) : Fills U c := by
  have := h.add k
  rwa [add_assoc,twice,add_zero] at this

def High (U : Set X) (m : ℕ) := ∀ c : Sc X m, Inside U c → Cycle c → Fills U c

def Thin (U : Set X) (m : ℕ) := ∀ c b : Sc X m, Inside U c → Inside U b →
  Cycle c → Cycle b → Fills U c ∨ Fills U b ∨ Fills U (c+b)

end CapVolume.Top
