module

public import Proofs.RegistersPerm

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Acceptor
open Multiplicative Track MulAut
variable {E : ℕ → ℕ → Prop} (d : Acceptor E) {G H : Type} [Group G] [Group H]

open Gate SemidirectProduct

variable (χ : ℤ → Bool)

def base (x : Multiplicative (Ax d.B)) : d.Perms := act (inr x : World d.B)
def lamp (x : W d.B) : d.Perms := act (inl x : World d.B)
def guard : d.Perms := test (barrier d.label χ)

lemma wire_solution (i : d.ι) :
    ∃ t : d.Perms, d.guard χ * t = t * d.guard χ ∧
      conj t (d.lamp (q (d.w i).l.off)) = d.lamp (q (d.w i).r.off) ∧
      ∀ v, conj t (d.base (forward (d.w i).l 0 v)) = d.base (forward (d.w i).r 0 v) := by
  let f := (d.w i).l
  let g := (d.w i).r
  have eq (x) : embed f 0 false x ∈ barrier d.label χ ↔ embed g 0 false x ∈ barrier d.label χ := by
    have e : d.label ∘ f = d.label ∘ g := funext fun a => propext (d.inv i a)
    rw [embed_mem _ _ _ _ _ (by intro _ _ he; cases he),
      embed_mem _ _ _ _ _ (by intro _ _ he; cases he),e]
  obtain ⟨t,ht,he⟩ := implement _ _ _ (Track.injective _ _ _) (Track.injective _ _ _) eq
  refine ⟨t,ht,?_,fun v => ?_⟩
  · have h := he (inl (FreeGroup.of 0))
    rw [embed_zero,embed_zero] at h
    simpa only [Bool.false_eq_true,ite_false,mul_one] using! h
  · have h := he (inr v)
    rwa [embed_inr,embed_inr] at h

lemma input_solution (hc : ∀ i j : ℕ, E i j → χ (2^i) = χ (2^j)) :
    ∃ u : d.Perms, d.guard χ * u = u * d.guard χ ∧
      conj u (d.lamp (q d.input.off)) =
        d.lamp (q d.input.off) * (d.lamp (l d.B 0) * (d.lamp (r d.B 0))⁻¹) ∧
      ∀ v, conj u (d.base (forward d.input (AddMonoidHom.id _) v)) =
        d.base (forward d.input (AddMonoidHom.id _) v) := by
  let s := AddMonoidHom.id (ℤ × ℤ)
  have clean : Clean d.label χ d.input s true := by
    intro x h _
    obtain ⟨⟨i,j⟩,rfl,he⟩ := (d.exactness x).mp h
    exact hc i j he
  have eq (x) : embed d.input s false x ∈ barrier d.label χ ↔
      embed d.input s true x ∈ barrier d.label χ := by
    rw [embed_mem _ _ _ _ _ (by intro _ _ he; cases he),embed_mem _ _ _ _ _ clean]
  obtain ⟨u,hu,he⟩ := implement _ _ _ (Track.injective _ _ _) (Track.injective _ _ _) eq
  refine ⟨u,hu,?_,fun v => ?_⟩
  · have h := he (inl (FreeGroup.of 0))
    rw [embed_zero,embed_zero] at h
    simpa only [lamp,Bool.false_eq_true,ite_false,ite_true,mul_one,δ,map_mul,map_inv] using! h
  · have h := he (inr v)
    rwa [embed_inr,embed_inr] at h

lemma model (hc : ∀ i j : ℕ, E i j → χ (2^i) = χ (2^j)) (h : Equivalence E) :
    ∃ a : d.Data d.Perms, a.Laws ∧ ∀ i j, a.code i = a.code j → χ (2^i) = χ (2^j) := by
  choose t ht hm hw using d.wire_solution χ
  obtain ⟨u,hu,hu',hv⟩ := d.input_solution χ hc
  let z := d.guard χ
  let a := d.realize z u t
  have ha : a.Laws := by
    refine ⟨?_,hu,?_,hv,realize.l_comm z u t,realize.r_comm z u t,realize.m_comm z u t,fun i =>
      ⟨ht i,?_,hw i⟩⟩
    · unfold a
      rw [realize.address]
      exact (central _ _).mpr (barrier_q _ _ d.yes)
    · unfold a
      rw [realize.address]
      exact hu'
    · unfold a
      rw [realize.address,realize.address]
      exact hm i
  exact ⟨a,ha,realize.separates _ _ _ χ rfl ha h⟩

lemma separate (h : Equivalence E) (i j : ℕ) (hne : ¬ E i j) :
    ∃ a : d.Data d.Perms, a.Laws ∧ a.code i ≠ a.code j := by
  let decode : ℤ → ℕ := Function.invFun Tape.pack
  have he (k : ℕ) : decode (2^k) = k := Function.leftInverse_invFun Tape.inj k
  let χ (v : ℤ) := decide (E i (decode v))
  have hc (x y : ℕ) (hxy : E x y) : χ (2^x) = χ (2^y) := by
    simp only [χ,he]
    exact decide_eq_decide.mpr ⟨fun h' => h.trans h' hxy,fun h' => h.trans h' (h.symm hxy)⟩
  obtain ⟨a,ha,hc⟩ := d.model χ hc h
  refine ⟨a,ha,fun e => ?_⟩
  have := hc i j e
  simp [χ,he,h.refl i,hne] at this

end Acceptor

end ProfiniteFibres.Machine
