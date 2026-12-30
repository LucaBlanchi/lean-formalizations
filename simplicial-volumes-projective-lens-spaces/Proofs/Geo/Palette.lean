module

public import Proofs.Geo.MatchTable

/-! Recording minimizers by tables of fixed finite size. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

variable {N j k : ℕ} {u : ℂ} {r : ℕ} [NeZero r]
  {c : Sc A (Sphere N) n} {h : Order N r}

variable {p a b : ℕ} [Fact p.Prime] {ι : Type}

abbrev Slots (n k : ℕ) := Fin n × Fin (2*k+1)

omit [NeZero r] in
lemma palette {s : Finset ι} {w : ι → Word (ZMod r)}
    (u : s.card ≤ n) (q : ∀ i ∈ s, (w i).length = 2*k+1) :
    ∃ x : Slots n k → ZMod r, ∀ i ∈ s, ∀ a ∈ w i, a ∈ Set.range x := by
  let f : s ↪ Fin n := ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).toEmbedding).trans
    (Fin.castLEEmb u)
  let g (i : s) (j : Fin (2*k+1)) := ((w i.val)[j.val]?).getD 0
  let x (v : Slots n k) := Function.extend f g (fun _ _ => 0) v.1 v.2
  refine ⟨x,?_⟩
  intro i e a h
  obtain ⟨j,l,rfl⟩ := List.mem_iff_getElem.mp h
  let v : Fin (2*k+1) := ⟨j,by rwa [←q _ e]⟩
  refine ⟨(f ⟨i,e⟩,v),?_⟩
  unfold x
  simp only [f.injective.extend_apply,g,v,List.getElem?_eq_getElem l,Option.getD_some]

def Recorded (p k n : ℕ) [Fact p.Prime] (F : Tariff A)
    (a : ℕ) (T : Table (Slots n k)) : Prop :=
  0 < a ∧ ∃ x : Slots n k → ZMod (p^a), table x = T ∧
    ∃ z : Sc A (Odd (p^a) k) (2*k+2), Basis Set.univ z ∧ tally F.pay z ≤ n ∧
      ∀ i ∈ z.support, ∀ u ∈ read i, u ∈ Set.range x

lemma record (l : Local A p) (F : Tariff A) (ha : 0 < a)
    (h : tariffVolume F.pay (p^a) k ≤ n) : ∃ T, Recorded p k n F a T := by
  obtain ⟨z,g,q⟩ := tariff_min F.pay (p^a) k
  have v := q.le.trans h
  obtain ⟨x,e⟩ := palette ((F.low z).trans v)
    (Presented.of_basis l (dvd_pow_self _ ha.ne') g).degree
  exact ⟨_,ha,x,rfl,z,g,v,e⟩

lemma reproduce (l : Local A p) (F : Tariff A) {T : Table (Slots n k)}
    (u : Recorded p k n F a T) (v : Recorded p k n F b T) (e : a < b)
    {d : ℕ} (f : b ≤ d) : tariffVolume F.pay (p^d) k ≤ n := by
  obtain ⟨_,x,h,_⟩ := u
  obtain ⟨hb,y,j,z,g,c,t⟩ := v
  obtain ⟨μ,q⟩ := table_map (h.trans j.symm) e f
  have s := q.preserves l (Presented.of_basis l (dvd_pow_self _ hb.ne') g) t
  exact (tariff_le F.pay (s.basis l (dvd_pow_self _ (hb.trans_le f).ne'))).trans
    ((F.total_render _ _ _ _).trans c)

end CyclicBar.Geo
