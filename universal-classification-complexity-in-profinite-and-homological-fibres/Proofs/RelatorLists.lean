module

public import Proofs.Printed
public import Proofs.Algorithm

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
def Matrices {B : Type} [Group B] (ρ : ℕ → B →* MulAut RankFour) :=
  ∀ b : B, ∀ p : RankFour, ∃ f : ℕ → Code,
    Primrec f ∧ ∀ i, read4 (f i) = ρ i b p

open Monoid Arithmetic
variable {n : ℕ} {G B : Type} [Group G] [Group B] {π : FreeGroup (Fin n) →* G}

lemma Spells.signed (h : Function.Surjective π) (x : G) {f : ℕ → Signed} (hf : Primrec f) :
    Spells π (fun i => x ^ val (f i)) := by
  have he (i) : x ^ val (f i) = x ^ (f i).1 * (x ^ (f i).2)⁻¹ := by
    rw [val,zpow_sub,zpow_natCast,zpow_natCast]
  simp_rw [he]
  exact (npow h x (Primrec.fst.comp hf)).mul (npow h x (Primrec.snd.comp hf)).inv

lemma Spells.plane (h : Function.Surjective π) (j : Plane →* G)
    {f : ℕ → Coordinates} (hf : Primrec f) : Spells π (fun i => j (read (f i))) := by
  simp only [Arithmetic.split,map_mul,map_zpow]
  exact (signed h _ (Primrec.fst.comp hf)).mul (signed h _ (Primrec.snd.comp hf))

lemma Spells.lattice (h : Function.Surjective π) (j : RankFour →* G)
    {f : ℕ → Code} (hf : Primrec f) : Spells π (fun i => j (read4 (f i))) := by
  let L := j.comp (MonoidHom.inl Plane Plane)
  let R := j.comp (MonoidHom.inr Plane Plane)
  have he (i) : j (read4 (f i)) = L (read (f i).1) * R (read (f i).2) := by
    simp [L,R,← map_mul,read4]
  simp_rw [he]
  exact (plane h L (Primrec.fst.comp hf)).mul (plane h R (Primrec.snd.comp hf))

theorem print_list [Group.IsFinitelyPresented B] {ρ : ℕ → B →* MulAut RankFour} (h : Matrices ρ) :
    Printed (fun i => SemidirectProduct RankFour B (ρ i)) := by
  have := fp_four
  obtain ⟨n,π,hπ,hk⟩ :=
    Group.IsFinitelyPresented.out (G := Coprod RankFour B)
  obtain ⟨S,hS,hs⟩ := Group.fg_iff.mp (generated RankFour)
  obtain ⟨T,hT,ht⟩ := Group.fg_iff.mp (generated B)
  let X := S ×ˢ T
  have : Finite X := (hs.prod ht).to_subtype
  apply lifts hπ hk (fun i => collapse (ρ i)) (fun _ => collapse_onto _)
    (fun x : X => fun i => slides (ρ i) x.val)
  · intro x
    obtain ⟨f,hf,he⟩ := h x.val.2 x.val.1
    unfold slides
    simp_rw [← he]
    exact (Spells.lattice hπ Coprod.inl hf).mul (Spells.const hπ _)
  intro i
  rw [← slides_kernel _ hS hT]
  congr 1
  ext y
  exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,x.property,rfl⟩,
    by rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩⟩

end ProfiniteFibres.Machine
