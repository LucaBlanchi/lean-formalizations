module
public import Proofs.Bands.Glue

@[expose] public noncomputable section
namespace DiagonalAmalgam.Bands
open Function List Monoid

open scoped commutatorElement
variable {K : Type*} [Group K] {C E : Set (K × ℝ)} {x y : K} {a b : ℝ}

structure Graph (C : Set (K × ℝ)) : Prop extends Sound C where
  inv : ∀ {x : K} {r : ℝ}, (x,r) ∈ C → (x⁻¹,-r) ∈ C

lemma complete_graph (h : Graph C) : ∃ U, C ⊆ U ∧ Maximal Graph U := by
  refine zorn_subset_nonempty {V | Graph V} ?_ C h
  intro c hc chain ne
  obtain ⟨U,hu⟩ := ne
  have t : Graph U := hc hu
  refine ⟨⋃₀ c,?_,fun a ha => Set.subset_sUnion_of_mem ha⟩
  refine ⟨⟨Set.subset_sUnion_of_mem hu t.unit,?_,fun g k => Set.subset_sUnion_of_mem hu (t.comm g k),?_⟩,?_⟩
  · intro x y a b e f
    obtain ⟨L,hl,u⟩ := Set.mem_sUnion.mp e
    obtain ⟨M,hm,v⟩ := Set.mem_sUnion.mp f
    obtain ⟨N,hn,l,m⟩ := chain.directedOn L hl M hm
    exact Set.mem_sUnion.mpr ⟨N,hn,(show Graph N from hc hn).mul (l u) (m v)⟩
  · intro a e
    obtain ⟨L,hl,u⟩ := Set.mem_sUnion.mp e
    exact (show Graph L from hc hl).check u
  intro x a e
  obtain ⟨L,hl,u⟩ := Set.mem_sUnion.mp e
  exact Set.mem_sUnion.mpr ⟨L,hl,(show Graph L from hc hl).inv u⟩

lemma slope (h : Graph C) (x : K) :
    ∃ r : ℝ, ∀ (n : ℤ) (b : ℝ), (x^n,b) ∈ C → b = n*r := by
  by_cases e : ∃ (m : ℤ) (b : ℝ), m ≠ 0 ∧ (x^m,b) ∈ C
  · obtain ⟨m,a,hm,ha⟩ := e
    refine ⟨a/m,fun n b hb => ?_⟩
    have H := h.toSound
    have u := (Exact.zpow H (x := x^n) ⟨hb,h.inv hb⟩ m)
    have v := (Exact.zpow H (x := x^m) ⟨ha,h.inv ha⟩ n)
    rw [← zpow_mul,mul_comm n m,zpow_mul] at u
    rw [← mul_div_assoc,eq_div_iff (by exact_mod_cast hm),mul_comm]
    exact u.unique H v
  refine ⟨0,fun n b hb => ?_⟩
  have : n = 0 := by by_contra hn; exact e ⟨n,b,hn,hb⟩
  subst n
  rw [zpow_zero] at hb
  have hi := h.inv hb
  rw [inv_one] at hi
  rw [mul_zero]
  linarith [h.check hb,h.check hi]

lemma graph_total (h : Maximal Graph C) (x : K) : ∃ b, (x,b) ∈ C := by
  obtain ⟨r,hr⟩ := slope h.1 x
  let V := {p : K × ℝ | ∃ (y : K) (b : ℝ) (n : ℤ), (y,b) ∈ C ∧ p = (y*x^n,b+n*r)}
  have sub : C ⊆ V := fun ⟨y,b⟩ he => ⟨y,b,0,he,by simp⟩
  have t := h.1
  suffices hh : Graph V by
    rw [h.eq_of_le hh sub]
    exact ⟨r,1,0,1,t.unit,by simp⟩
  refine ⟨⟨sub t.unit,?_,fun g k => sub (t.comm g k),?_⟩,?_⟩
  · rintro _ _ _ _ ⟨g,b,n,hg,e1⟩ ⟨k,c,m,hk,e2⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e2
    exact ⟨_,_,n+m,t.mul hg (t.cj hk (x^n)),by
      congr 1
      · simp [zpow_add,mul_assoc]
      push_cast;ring⟩
  · rintro a' ⟨y,b,n,hy,he⟩
    obtain ⟨g,rfl⟩ := Prod.mk.inj he
    rw [eq_comm,mul_eq_one_iff_eq_inv,← zpow_neg] at g
    subst y
    rw [hr _ _ hy,Int.cast_neg];linarith
  rintro _ _ ⟨g,b,n,hg,e1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e1
  exact ⟨_,_,-n,t.cj (t.inv hg) ((x^n)⁻¹),by
    congr 1
    · simp [zpow_neg,mul_assoc]
    push_cast;ring⟩

lemma supports (h : Sound C) :
    ∃ p : K → ℝ, (∀ x y, p (x*y) = p x + p y) ∧
      ∀ x a, Named C x → (x,a) ∈ C → a ≤ p x := by
  obtain ⟨V,u,H⟩ := enlarge h
  let R := {z : K × ℝ | Exact V z.1 z.2}
  have HH := H.1
  have t : Graph R := by
    refine ⟨⟨⟨HH.unit,by simp;exact HH.unit⟩,fun {_ _ _ _} e f => Exact.mul HH e f,?_,fun {_} e => HH.check (Exact.lower e)⟩,
      fun {_ _} e => Exact.inv e⟩
    intro x y
    exact ⟨HH.comm x y,by simpa [commutatorElement_def,mul_assoc] using HH.comm y x⟩
  obtain ⟨U,v,M⟩ := complete_graph t
  choose p hp using graph_total M
  have hm := M.1
  have uq (x a) (ha : (x,a) ∈ U) : a = p x :=
    Exact.unique hm.toSound ⟨ha,hm.inv ha⟩ ⟨hp x,hm.inv (hp x)⟩
  refine ⟨p,fun x y => (uq _ _ (hm.mul (hp x) (hp y))).symm,?_⟩
  rintro x a ⟨⟨_,e⟩,⟨_,g⟩⟩ ha
  obtain ⟨b,hb⟩ := price H (x := x) ⟨⟨_,u e⟩,⟨_,u g⟩⟩
  rw [← uq x b (v hb)]
  linarith [HH.pair (u ha) hb.upper]

end DiagonalAmalgam.Bands
