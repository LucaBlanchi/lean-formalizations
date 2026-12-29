module
public import Proofs.Interior
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Fintype.Sigma
@[expose] public section
open Classical Function Set Filter Real
namespace SpectralRadii.Walk
noncomputable section

variable {G I : Type} [Group G] {S : I → G}
variable [Fintype I]

/-- A positive kernel at a specified reciprocal root deficit. -/
def Response (S : I → G) (w r : ℝ) : Prop :=
  ∃ f : G → ℝ, f 1 = 1 ∧ (∀ x, 0 < f x) ∧ (∃ c, ∀ x, f x ≤ c) ∧
    ∀ x, adj S f x = (w⁻¹ + r) * f x - w⁻¹ * mass x

/-- Maximum principle off the root. The competing function need not be bounded. -/
theorem Response.compare {w r b : ℝ} (h : Response S w r)
    (hd : (Fintype.card I : ℝ) < w⁻¹ + r) (hb : b ≤ w⁻¹ + r)
    (g : G → ℝ) (hp : ∀ x, 0 < g x) (hg : ∀ x, adj S g x ≤ b * g x) :
    r * g 1 ≤ adj S g 1 := by
  obtain ⟨f,h1,hp',⟨c,hc⟩,hf⟩ := h
  let F (x : G) := f x * g 1 - g x
  have B : BddAbove (range F) :=
    ⟨c*g 1,by rintro _ ⟨x,rfl⟩; exact (sub_le_self _ (hp x).le).trans (mul_le_mul_of_nonneg_right (hc x) (hp 1).le)⟩
  let M := sSup (range F)
  have sup (x : G) : F x ≤ M := le_csSup B (mem_range_self _)
  have h0 : F 1 = 0 := by simp [F,h1]
  have nm : 0 ≤ M := h0 ▸ sup 1
  have est (x : G) : adj S f x * g 1 - adj S g x ≤ Fintype.card I * M := by
    simpa [adj,Finset.sum_mul,F,Finset.sum_sub_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => sup (x * S i))
  have hm : M ≤ 0 := by
    by_contra! hpos
    have bp : 0 < w⁻¹ + r := lt_of_le_of_lt (by positivity) hd
    have hu : M ≤ (Fintype.card I * M) / (w⁻¹ + r) := by
      apply csSup_le (range_nonempty F)
      rintro _ ⟨x,rfl⟩
      rw [le_div_iff₀ bp]
      by_cases hx : x = 1
      · rw [hx,h0,zero_mul]; positivity
      have hh := est x
      rw [hf,mass,ite_eq_right hx] at hh
      unfold F
      linarith [(hg x).trans (mul_le_mul_of_nonneg_right hb (hp x).le)]
    exact (not_le_of_gt (mul_lt_mul_of_pos_right hd hpos))
      (by rw [mul_comm _ M]; exact (le_div_iff₀ bp).mp hu)
  have hh := est 1
  rw [hf,h1,mass,ite_eq_left rfl] at hh
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hm]

structure Block (d b : ℝ) where
  G : Type
  I : Type
  [grp : Group G]
  [fin : Fintype I]
  [rf : Group.ResiduallyFinite G]
  S : I → G
  marks : Sym S
  bound : (Fintype.card I : ℝ) ≤ b
  cost : ℝ → ℝ
  responds : ∀ w ∈ Window d, Response S w (cost w)

attribute [instance] Block.grp Block.fin Block.rf

variable {d b : ℝ} {m : ℕ}
abbrev Block.deg (P : Block d b) := Fintype.card P.I
abbrev Mixed (P : Fin m → Block d b) := Monoid.CoprodI (fun i => (P i).G)
open Monoid.CoprodI
def inc (P : Fin m → Block d b) (i : Fin m) : (P i).G →* Mixed P :=
  of (M := fun j => (P j).G) (i := i)
def marked (P : Fin m → Block d b) (a : Σ i, (P i).I) : Mixed P :=
  inc P a.1 ((P a.1).S a.2)

theorem mixed_sym (P : Fin m → Block d b) : Sym (marked P) := by
  have he (i : Fin m) : Injective (inc P i) := of_injective (M := fun j => (P j).G) i
  constructor
  · rintro ⟨i,a⟩ ⟨j,c⟩ e
    change inc P i ((P i).S a) = inc P j ((P j).S c) at e
    by_cases hij : i = j
    · subst j
      rw [(P i).marks.inj (he i e)]
    let r : Mixed P →* Mixed P := lift (M := fun i => (P i).G)
      (fun k => if i = k then inc P k else 1)
    have ht := congrArg r e
    have hh : inc P i ((P i).S a) ≠ 1 :=
      fun h => (P i).marks.nontriv a (he i (h.trans (map_one _).symm))
    apply (hh _).elim
    simpa [r,inc,lift_of,hij] using ht
  · rintro ⟨i,a⟩ e
    exact (P i).marks.nontriv a (he i (e.trans (map_one _).symm))
  · rintro ⟨i,a⟩
    obtain ⟨j,hj⟩ := (P i).marks.rev a
    exact ⟨⟨i,j⟩,by simp [marked,← map_mul,hj]⟩
  · apply top_unique
    intro x _
    let H := Subgroup.closure (range (marked P))
    change x ∈ H
    induction x using induction_left with
    | one => exact H.one_mem
    | @mul i g x ih =>
      have sub : Subgroup.closure (range (P i).S) ≤ H.comap (inc P i) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨a,rfl⟩
        exact Subgroup.subset_closure (k := range (marked P)) ⟨⟨i,a⟩,rfl⟩
      exact H.mul_mem (sub (show g ∈ Subgroup.closure (range (P i).S) by
        rw [(P i).marks.gen]; trivial)) (ih trivial)

theorem mixed_rf (P : Fin m → Block d b) : Group.ResiduallyFinite (Mixed P) := by
  let T := ∀ i, (P i).G
  have : Group.ResiduallyFinite T := by
    apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
    intro g hg
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hg
    obtain ⟨K,_,_,f,hf⟩ := finite_test (g i) hi
    exact ⟨K,inferInstance,inferInstance,f.comp (Pi.evalMonoidHom _ i),hf⟩
  have : Group.ResiduallyFinite (Free m T) := free_rf
  let e (i : Fin m) : (P i).G →* T := MonoidHom.mulSingle (fun i => (P i).G) i
  let u : Mixed P →* Free m T := lift (M := fun i => (P i).G)
    (fun i => (embed i).comp (e i))
  let v : Free m T →* Mixed P := lift (M := fun _ : Fin m => T)
    (fun i => (inc P i).comp (Pi.evalMonoidHom _ i))
  have vu (x : Mixed P) : v (u x) = x := by
    induction x using induction_left with
    | one => simp
    | @mul i g x ih =>
      rw [map_mul,map_mul,ih]
      congr 1
      simp [v,u,lift_of,inc,embed,e]
      congr 1
      exact Pi.mulSingle_eq_same _ _
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom.{0}
  intro g hg
  have ne : u g ≠ 1 := fun h => hg (by rw [← vu g,h,map_one])
  obtain ⟨K,_,_,f,hf⟩ := finite_test _ ne
  exact ⟨K,inferInstance,inferInstance,f.comp u,hf⟩
end
end SpectralRadii.Walk
