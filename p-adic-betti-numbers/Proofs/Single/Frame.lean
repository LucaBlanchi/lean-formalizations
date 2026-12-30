module

public import Proofs.Single.Marking

@[expose] public noncomputable section
namespace PadicBetti.Single
open Classical
open FreeGroup (of)
open Power
variable {J R P Q D : Type} [Group P] [Group Q] [Group D]

abbrev Core (J R : Type) := Bool ⊕ J × Bool ⊕ R
abbrev Frame (J R : Type) := Double.Half (Core J R)
abbrev Extra (J R : Type) := Unit × Bool ⊕ J × Bool ⊕ R

def post (b : Bool) : Frame J R := .inr (.inl b)
def handle (j : J) (b : Bool) : Frame J R := .inr (.inr (.inl (j,b)))
def port (a : R) : Frame J R := .inr (.inr (.inr a))
def pin (b : Bool) : Frame J R := .inl ((),b)

def swap : Frame J R → Bool ⊕ Extra J R
  | .inl t => .inr (.inl t)
  | .inr (.inl b) => .inl b
  | .inr (.inr a) => .inr (.inr a)

theorem swap_inj : Function.Injective (swap (J:=J) (R:=R)) := by
  rintro (t|b|a) (s|c|d) <;> simp [swap]

def frame (g : Bool → Q) (h : R → Q) : Frame J R → Q
  | .inl _ => 1
  | .inr (.inl b) => g b
  | .inr (.inr (.inl _)) => 1
  | .inr (.inr (.inr a)) => h a

def label (d : J → FreeGroup Bool) (f : R → FreeGroup Bool) : Extra J R → FreeGroup Bool
  | .inl _ => 1
  | .inr (.inl (j,_)) => d j
  | .inr (.inr a) => f a

def covered (p : ℕ) (e : FreeGroup Bool →* P) (π : P →* Q) (χ : FreeGroup (Frame J R) →* P) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ t : P →* G,
    Function.Surjective (t.comp e) → t.ker ≤ π.ker →
      ∀ N : Subgroup G, (∀ j, t (χ (of (handle j true))) ∈ N) → π.ker.map t ≤ N

variable [Finite Q] (π : P →* Q) (e : FreeGroup Bool →* P)

lemma create (p : ℕ) [hp : Fact p.Prime] (he : Function.Injective e)
    (hs : Function.Surjective (π.comp e)) (s : Finset (FreeGroup Bool))
    (h : Subgroup.closure (s : Set _) = (π.comp e).ker) [Fintype R] (f : R → Q) :
    ∃ χ : FreeGroup (Frame (↥s) R) →* P,
      Function.Injective χ ∧ (∀ a, π (χ (of a)) = frame (fun b => π (e (of b))) f a) ∧
      covered p e π χ := by
  choose v hv using hs
  let d := label (fun j : ↥s => j.val) (fun a => v (f a))
  obtain ⟨z,τ,hz,hτ,hy,hz',ht⟩ := Label.build e π p he d
  let χ := z.comp (FreeGroup.map swap)
  refine ⟨χ,hz.comp (FreeGroup.map_injective swap_inj),?_,?_⟩
  · have hh (x : Extra (↥s) R) : π (z (of (.inr x))) = π (e (d x)) := by
      obtain ⟨y,hk,h'⟩ := hy x
      rw [h',map_mul,map_pow,MonoidHom.mem_ker.mp hk,one_pow,mul_one]
      exact DFunLike.congr_fun hτ _
    rintro (b|b|⟨j,b⟩|r)
    · simpa [χ,swap,frame,d,label] using hh (.inl b)
    · change π (z (of (.inl b))) = _
      rw [hz']; exact DFunLike.congr_fun hτ _
    · have h' : (π.comp e) j.val = 1 := show j.val ∈ (π.comp e).ker from
        h ▸ Subgroup.subset_closure j.property
      exact (hh (.inr (.inl (j,b)))).trans h'
    exact (hh (.inr (.inr r))).trans (hv (f r))
  intro G _ _ hg t ht' hle N hN
  let H := (π.comp e).ker
  have hm : H.map (t.comp τ) ≤ N := by
    refine perturb hg _ _ _ h _ ?_
    intro x hx
    let j : ↥s := ⟨x,hx⟩
    obtain ⟨y,hk,h'⟩ := hy (.inr (.inl (j,true)))
    obtain ⟨a,ha⟩ := ht G hg t ht' (t y)
    have h₀ : a ∈ H := by
      change π (e a) = 1
      rw [← MonoidHom.comp_apply,← hτ,MonoidHom.comp_apply]
      have hky : τ a * y⁻¹ ∈ t.ker := by
        rw [MonoidHom.mem_ker,map_mul,map_inv,show t (τ a) = t y from ha,mul_inv_cancel]
      have hyz := MonoidHom.mem_ker.mp (hle hky)
      rwa [map_mul,map_inv,MonoidHom.mem_ker.mp hk,inv_one,mul_one] at hyz
    refine ⟨t y,⟨a,h₀,ha⟩,?_⟩
    have hu := hN j
    change t (z (of (.inr (.inr (.inl (j,true)))))) ∈ N at hu
    rw [h',map_mul,map_pow] at hu
    exact hu
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨x,hx⟩ := ht G hg t ht' (t a)
  have heq : τ x * a⁻¹ ∈ t.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,show t (τ x) = t a from hx,mul_inv_cancel]
  have hl := MonoidHom.mem_ker.mp (hle heq)
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp ha,inv_one,mul_one] at hl
  exact hm ⟨x,by change (π.comp e) x = 1; rw [← hτ]; exact hl,hx⟩

end PadicBetti.Single
