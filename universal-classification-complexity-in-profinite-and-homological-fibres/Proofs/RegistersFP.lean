module

public import Proofs.Finitely
public import Proofs.RegistersSound

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Acceptor
open Multiplicative Track MulAut
variable {E : ℕ → ℕ → Prop} (d : Acceptor E) {G H : Type} [Group G] [Group H]

variable {d}

lemma Data.map_addr (a : d.Data G) (f : G →* H) (x : d.B) :
    (a.map f).addr x = f (a.addr x) := by
  simp only [Data.addr,MulAut.conj_apply,Data.map,MonoidHom.comp_apply,map_mul,map_inv]

lemma Data.finite (a : d.Data G) : Finitely (fun _ _ f => (a.map f).Laws) := by
  let π := a.S.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.inr d.B (ℤ × ℤ)))
  have addL : Finitely (fun _ _ f => conj (f a.u) (f (a.addr d.input.off)) =
      f (a.addr d.input.off) * (f a.L * (f a.R)⁻¹)) := by
    simpa only [map_mul,map_inv] using
      Finitely.conj a.u (a.addr d.input.off) (a.addr d.input.off * (a.L * a.R⁻¹))
  let C (i : d.ι) : Query G := fun _ _ f =>
    f a.z * f (a.t i) = f (a.t i) * f a.z ∧
    conj (f (a.t i)) (f (a.addr (d.w i).l.off)) = f (a.addr (d.w i).r.off) ∧
    ∀ x, conj (f (a.t i)) (f (a.wire i (d.w i).l x)) = f (a.wire i (d.w i).r x)
  have hc : ∀ i, Finitely (C i) := fun i =>
    (Finitely.commute _ _).and ((Finitely.conj _ _ _).and
      (Finitely.maps (a.t i) (a.wire i (d.w i).l) (a.wire i (d.w i).r)))
  simp only [Data.Laws,map_addr]
  exact (Finitely.commute a.z (a.addr d.seed)).and
    ((Finitely.commute a.z a.u).and (addL.and
      ((Finitely.maps a.u a.drive a.drive).and ((Finitely.maps a.L a.Y a.Y).and
        ((Finitely.maps a.R a.X a.X).and ((Finitely.maps a.m π π).and (Finitely.all C hc)))))))

open Monoid

variable (d)
abbrev Gen := Fin 5 ⊕ d.ι
abbrev Pre := Coprod (Multiplicative (Ax d.B)) (FreeGroup d.Gen)
def symbol (i : d.Gen) : d.Pre := Coprod.inr (FreeGroup.of i)
def standard : d.Data d.Pre :=
  ⟨Coprod.inl,d.symbol (.inl 0),d.symbol (.inl 1),d.symbol (.inl 2),d.symbol (.inl 3),
   d.symbol (.inl 4),fun i => d.symbol (.inr i)⟩

lemma specialize (a : d.Data G) : ∃ f : d.Pre →* G, d.standard.map f = a := by
  let v : d.Gen → G := Sum.elim ![a.m,a.L,a.R,a.z,a.u] a.t
  let f := Coprod.lift a.S (FreeGroup.lift v)
  have hv (i : d.Gen) : f (d.symbol i) = v i := by simp [f,symbol]
  have hs : f.comp (Coprod.inl : Multiplicative (Ax d.B) →* d.Pre) = a.S := by
    ext x
    simp [f]
  have ht : f ∘ (fun i => d.symbol (.inr i)) = a.t := funext fun _ => hv _
  refine ⟨f,?_⟩
  simp only [standard,Data.map,hs,hv,ht]
  rfl

theorem finite_group (h : Equivalence E) :
    ∃ (T : Type) (_ : Group T) (_ : Group.IsFinitelyPresented T) (a : d.Data T),
      ∀ i j, a.code i = a.code j ↔ E i j := by
  obtain ⟨T,_,_,p,hp,univ⟩ := d.standard.finite.quotient
  refine ⟨T,inferInstance,inferInstance,d.standard.map p,fun i j =>
    ⟨fun h' => ?_,Data.equal _ hp h i j⟩⟩
  by_contra hn
  obtain ⟨a,ha,hne⟩ := d.separate h i j hn
  obtain ⟨f,rfl⟩ := d.specialize a
  rw [Data.map_code,Data.map_code] at h' hne
  exact hne (univ _ f ha _ _ h')

end Acceptor

end ProfiniteFibres.Machine
