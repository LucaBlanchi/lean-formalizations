module

public import Proofs.Rational
public import Proofs.Profile

@[expose] public noncomputable section

namespace Mnev
variable {S : Type} {B : Seed S}

def Aff (B : Seed S) (f : S → ℝ → ℝ) :=
  ∃ a b : S → ℝ, Rat B a ∧ Rat B b ∧ ∀ s t, f s t = a s + b s * t

namespace Aff

variable {f g : S → ℝ → ℝ} {a : S → ℝ}

lemma inp : Aff B (fun _ z => z) := ⟨_,_,Rat.zero,Rat.one,by simp⟩
lemma const (r : Rat B a) : Aff B (fun s _ => a s) := ⟨_,_,r,Rat.zero,by simp⟩

lemma sub (u : Aff B f) (v : Aff B g) : Aff B (fun s t => f s t - g s t) := by
  obtain ⟨_,_,a,b,e⟩ := u
  obtain ⟨_,_,c,d,h⟩ := v
  exact ⟨_,_,a.sub c,b.sub d,fun s t => by dsimp only; rw [e,h]; ring⟩

lemma add (u : Aff B f) (v : Aff B g) : Aff B (fun s t => f s t + g s t) := by
  obtain ⟨_,_,a,b,e⟩ := u
  obtain ⟨_,_,c,d,h⟩ := v
  exact ⟨_,_,a.add c,b.add d,fun s t => by dsimp only; rw [e,h]; ring⟩

lemma mul (u : Aff B f) (r : Rat B a) : Aff B (fun s t => f s t * a s) := by
  obtain ⟨_,_,a,b,e⟩ := u
  exact ⟨_,_,a.mul r,b.mul r,fun s t => by dsimp only; rw [e]; ring⟩

lemma smul (r : Rat B a) (u : Aff B f) : Aff B (fun s t => a s * f s t) := by
  simp only [mul_comm (a _)]
  exact u.mul r

lemma pos (u : Aff B f) : AffineCuts B (fun s t => 0 < f s t) := by
  obtain ⟨_,_,a,b,e⟩ := u
  exact (AffineCuts.linear a b).congr (by intro s t; rw [e])

lemma lt (u : Aff B f) (v : Aff B g) : AffineCuts B (fun s t => f s t < g s t) :=
  (v.sub u).pos.congr (by simp)

lemma neg (u : Aff B f) : AffineCuts B (fun s t => f s t < 0) := u.lt (const Rat.zero)

end Aff

namespace Geometry

variable {J : Type} [Fintype J] {L : S → ℝ} {q : S → J → Quad} {a : S → J → Scale}

structure Coeff (B : Seed S) (L : S → ℝ) (q : S → J → Quad) (a : S → J → Scale)
    (i : J) : Prop where
  top : Rat B L
  x : ∀ t, Rat B (fun s => (q s i).X t)
  z : ∀ t, Rat B (fun s => (q s i).Z t)
  fx : ∀ j, height j < height i → ∀ t, Rat B (fun s => (raw (q s) (a s) j t).x)
  fz : ∀ j, height j < height i → ∀ t, Rat B (fun s => (raw (q s) (a s) j t).z)

lemma incline_cuts {i : J} (h : Coeff B L q a i) :
    AffineCuts B (fun s r => incline (L s) (q s) (a s) i r) := by
  unfold incline
  apply AffineCuts.and (AffineCuts.upper Rat.one)
  apply AffineCuts.and
  · apply AffineCuts.all
    intro t
    exact (((Aff.const Rat.one).add (Aff.inp.mul (h.z t))).sub
      (Aff.smul h.top (Aff.inp.mul (h.x t)))).pos
  apply AffineCuts.all
  intro u
  apply AffineCuts.all
  intro j
  apply AffineCuts.imply
  intro hj
  apply AffineCuts.all
  intro t
  apply AffineCuts.imply
  intro _
  exact ((Aff.smul (h.fx j hj t) ((Aff.const Rat.one).add (Aff.inp.mul (h.z u)))).sub
    (Aff.smul (h.fz j hj t) (Aff.inp.mul (h.x u)))).pos

lemma elevation_cuts {i : J} (h : Coeff B L q a i) {r : S → ℝ} (hr : Rat B r) :
    AffineCuts B (fun s z => elevation (L s) (q s) (a s) i (r s) z) := by
  unfold elevation
  apply AffineCuts.all
  intro t
  apply AffineCuts.all
  intro j
  apply AffineCuts.imply
  intro hj
  apply AffineCuts.all
  intro u
  have x : Aff B (fun s z => (atR (q s i) (r s) z t).x) := Aff.inp.mul (hr.mul (h.x t))
  have z : Aff B (fun s z => (atR (q s i) (r s) z t).z) :=
    Aff.inp.mul (Rat.one.add (hr.mul (h.z t)))
  have fx := h.fx j hj u
  have fz := h.fz j hj u
  apply AffineCuts.and (z.lt (.const fz))
  apply AffineCuts.and (((z.sub (.const fz)).sub (Aff.smul h.top (x.sub (.const fx)))).neg)
  apply AffineCuts.and (AffineCuts.imply (fun _ => x.lt (.const fx)))
  apply AffineCuts.all
  intro k
  apply AffineCuts.imply
  intro hk
  apply AffineCuts.all
  intro v
  have hk' := lt_trans hk hj
  have d : Aff B (fun s z => det (raw (q s) (a s) k v) (raw (q s) (a s) j u)
      (atR (q s i) (r s) z t)) :=
    ((Aff.smul (h.fx k hk' v) ((Aff.smul Rat.one z).sub (.const (fz.mul Rat.one)))).add
      (Aff.smul Rat.one ((Aff.smul fz x).sub (Aff.smul fx z)))).add
      (Aff.smul (h.fz k hk' v) ((Aff.const (fx.mul Rat.one)).sub (Aff.smul Rat.one x)))
  exact AffineCuts.and (AffineCuts.imply (fun _ => d.neg))
    (AffineCuts.imply (fun _ => AffineCuts.imply (fun _ => d.pos)))

open Filter Topology

lemma tiny {P : Unit → ℝ → Prop} (h : AffineCuts (fun _ => True) P)
    (h₀ : P () 0) : ∃ t, 0 < t ∧ P () t := by
  obtain ⟨I,_,f,g,_,_,e⟩ := h
  have u : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < f i () + g i () * t :=
    eventually_all.mpr (fun i => near (fun _ => 0) (fun t => f i () + g i () * t)
      (by fun_prop) (by fun_prop) ((e () 0).mp h₀ i))
  have v : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hu⟩ := (v.and (u.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t,ht,(e () t).mpr hu⟩

lemma unit_coeff (L : ℝ) (q : J → Quad) (a : J → Scale) (i : J) :
    Coeff (S := Unit) (fun _ => True) (fun _ => L) (fun _ => q) (fun _ => a) i :=
  ⟨.source trivial,fun _ => .source trivial,fun _ => .source trivial,
   fun _ _ _ => .source trivial,fun _ _ _ => .source trivial⟩

end Geometry
end Mnev
