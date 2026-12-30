module

public import Proofs.RegistersFP
public import Proofs.CompleteCE

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
def WordModel (E : ℕ → ℕ → Prop) :=
  ∃ (n : ℕ) (S : Set (FreeGroup (Fin n))) (_ : Finite S) (w : ℕ → List (Fin n × Bool)),
    Primrec w ∧ ∀ i j, PresentedGroup.mk S (FreeGroup.mk (w i)) =
      PresentedGroup.mk S (FreeGroup.mk (w j)) ↔ E i j

variable {G : Type} [Group G] {n : ℕ} {π : FreeGroup (Fin n) →* G} {x y : ℕ → G}

def Spells (π : FreeGroup (Fin n) →* G) (x : ℕ → G) :=
  ∃ f : ℕ → List (Fin n × Bool), Primrec f ∧ ∀ i, π (FreeGroup.mk (f i)) = x i

lemma Spells.const (h : Function.Surjective π) (x : G) : Spells π (fun _ => x) := by
  obtain ⟨w,rfl⟩ := h x
  rcases w with ⟨l⟩
  exact ⟨_,Primrec.const l,fun _ => rfl⟩

lemma Spells.mul (hx : Spells π x) (hy : Spells π y) : Spells π (fun i => x i * y i) := by
  obtain ⟨f,hf,he⟩ := hx
  obtain ⟨g,hg,hg'⟩ := hy
  exact ⟨_,Primrec.list_append.comp hf hg,fun i => by rw [← FreeGroup.mul_mk,map_mul,he,hg']⟩

lemma Spells.inv (hx : Spells π x) : Spells π (fun i => (x i)⁻¹) := by
  obtain ⟨f,hf,he⟩ := hx
  refine ⟨fun i => FreeGroup.invRev (f i),?_,fun i => by rw [← FreeGroup.inv_mk,map_inv,he]⟩
  exact Primrec.list_reverse.comp (Primrec.list_map hf
    ((Primrec.fst.comp .snd).pair (Primrec.not.comp (Primrec.snd.comp .snd))))

lemma Spells.conj (hx : Spells π x) (hy : Spells π y) :
    Spells π (fun i => MulAut.conj (x i) (y i)) := (hx.mul hy).mul hx.inv

lemma Spells.npow (h : Function.Surjective π) (x : G) {k : ℕ → ℕ} (hk : Primrec k) :
    Spells π (fun i => x ^ k i) := by
  obtain ⟨w,rfl⟩ := h x
  rcases w with ⟨l⟩
  have hl : Primrec (fun m => List.replicate m l) := by
    apply (Primrec.nat_rec₁ (f := fun _ g => l :: g) []
      (Primrec.list_cons.comp (.const _) .snd)).of_eq
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,← ih]
  refine ⟨_,Primrec.list_flatten.comp (hl.comp hk),fun i => ?_⟩
  rw [← FreeGroup.pow_mk,map_pow]
  rfl

lemma Spells.word {E : ℕ → ℕ → Prop} {d : Acceptor E} (h : Function.Surjective π)
    (a : d.Data G) : Spells π a.code :=
  ((npow h (a.X (Multiplicative.ofAdd 1))
    ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (.const 2) .id)).conj (const h a.L)).inv.conj (const h a.z)

theorem realize_words (E : ℕ → ℕ → Prop) (e : Equivalence E)
    (h : REPred (fun p : ℕ × ℕ => E p.1 p.2)) : WordModel E := by
  obtain ⟨F,hF,h⟩ := witness h
  obtain ⟨d⟩ := accept hF h
  obtain ⟨T,_,_,a,he⟩ := d.finite_group e
  obtain ⟨n,S,hS,⟨u⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := T)
  let π := u.symm.toMonoidHom.comp (PresentedGroup.mk S)
  have hp : Function.Surjective π := u.symm.surjective.comp (PresentedGroup.mk_surjective S)
  obtain ⟨w,hw,hc⟩ := Spells.word hp a
  refine ⟨n,S,hS,w,hw,fun i j => ?_⟩
  rw [← he,← hc,← hc]
  exact u.symm.injective.eq_iff.symm

end ProfiniteFibres.Machine
