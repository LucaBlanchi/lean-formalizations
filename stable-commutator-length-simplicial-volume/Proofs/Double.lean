module
public import Proofs.Tiles
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

variable {G : Type} [Group G]

def Binary (H : Type) [Group H] := ∃ a b : H, Subgroup.closure ({a,b} : Set H) = ⊤

theorem two (a b : G) : Binary (Subgroup.closure ({a,b} : Set G)) := by
  let S := Subgroup.closure ({a,b} : Set G)
  let x : S := ⟨a,Subgroup.subset_closure (by simp)⟩
  let y : S := ⟨b,Subgroup.subset_closure (by simp)⟩
  refine ⟨x,y,?_⟩
  apply (Subgroup.map_subtype_inj (H:=S)).mp
  rw [MonoidHom.map_closure,Subgroup.map_top,Subgroup.subtype_range]
  simp [x,y,S]

theorem capture (B : Set G) (hc : B.Countable) (hne : B.Nonempty) :
    ∃ S : Subgroup (W G), Binary S ∧ (∀ x ∈ B, ∀ y ∈ B, diag ⁅x,y⁆ ∈ S) ∧
      ∀ d : ℝ, 0 ≤ d → ∀ q : Dual G, ∀ h : QM d q,
        (∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ B, |q (atom x)| ≤ c) → S ≤ Good q h := by
  obtain ⟨r,hr⟩ := (hc.prod hc).exists_eq_range (hne.prod hne)
  let p (i : ℕ) := (r i).1
  let t (i : ℕ) := (r i).2
  have he (n : ℕ) : p n ∈ B ∧ t n ∈ B := by
    change r n ∈ B ×ˢ B
    rw [hr];exact mem_range_self _
  let a := shift (G:=G) 1
  let b := lamp (tile p t)
  let S := Subgroup.closure ({a,b} : Set (W G))
  refine ⟨S,two a b,?_,?_⟩
  · intro x hx y hy
    have hh : (x,y) ∈ range r := hr ▸ (show (x,y) ∈ B ×ˢ B from ⟨hx,hy⟩)
    obtain ⟨n,hn⟩ := hh
    have hs : shift 1 ∈ S := Subgroup.subset_closure (by simp [a])
    have ht : lamp (tile p t) ∈ S := Subgroup.subset_closure (by simp [b])
    have closed : Closed (S.comap lamp) := fun _ h => translated hs h
    have pairs (k : ℤ) : pair p t k ∈ S.comap lamp := by
      change lamp ⁅tile p t,fun i => tile p t (i+k)⁆ ∈ S
      rw [map_commutatorElement,commutatorElement_def]
      have hu := translated hs ht k
      exact S.mul_mem (S.mul_mem (S.mul_mem ht hu) (S.inv_mem ht)) (S.inv_mem hu)
    have h : diag ⁅p n,t n⁆ ∈ S := decode closed p t pairs n
    simpa [p,t,hn] using h
  · rintro d hd q h ⟨c,hc',hb⟩
    rw [show S=Subgroup.closure _ from rfl,Subgroup.closure_le]
    have ha : a ∈ Good q h := small_iff.mpr ⟨0,fun _ => by change |q (atom 1)| ≤ _;simp [h.one]⟩
    have ht : b ∈ Good q h := by
      apply small_iff.mpr
      refine ⟨c,fun i => ?_⟩
      change |q (atom (tile p t i))| ≤ _
      rcases tile_values p t i with e|⟨n,e⟩|⟨n,e⟩
      · simpa [e,h.one] using hc'
      · rw [e];exact hb _ (he n).1
      · rw [e];exact hb _ (he n).2
    exact Set.insert_subset ha (Set.singleton_subset_iff.mpr ht)

theorem close_comm {B : Set G} (hB : ∀ a : G, ∀ b ∈ B, a*b*a⁻¹ ∈ B)
    (S : Subgroup G) (h : ∀ x ∈ commutatorSet G, ∀ y ∈ B, ⁅x,y⁆ ∈ S) :
    ∀ x ∈ commutator G, ∀ y ∈ B, ⁅x,y⁆ ∈ S := by
  rw [commutator_eq_closure]
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem a ha => exact h a ha
  | one => intro y _;simp
  | mul a b _ _ ha hb =>
    intro y hy
    rw [show ⁅a*b,y⁆ = ⁅a,b*y*b⁻¹⁆ * ⁅b,y⁆ by simp only [commutatorElement_def];group]
    exact S.mul_mem (ha _ (hB b y hy)) (hb y hy)
  | inv a _ ha =>
    intro y hy
    rw [show ⁅a⁻¹,y⁆ = ⁅a,a⁻¹*y*(a⁻¹)⁻¹⁆⁻¹ by simp only [commutatorElement_def];group]
    exact S.inv_mem (ha _ (hB _ _ hy))

theorem double_comm [Group.IsPerfect G] (S : Subgroup G)
    (h : ∀ x ∈ commutatorSet G, ∀ y ∈ commutatorSet G, ⁅x,y⁆ ∈ S) : ∀ x, x ∈ S := by
  have hc : ∀ a : G, ∀ b ∈ commutatorSet G, a*b*a⁻¹ ∈ commutatorSet G := by
    rintro a _ ⟨x,y,rfl⟩
    exact ⟨_,_,(map_commutatorElement (MulAut.conj a) x y).symm⟩
  have hh : ∀ x ∈ commutatorSet G, ∀ y ∈ (Set.univ : Set G), ⁅x,y⁆ ∈ S := by
    intro x hx y _
    have ht := close_comm hc S h y Group.IsPerfect.mem_commutator x hx
    rw [show ⁅x,y⁆=⁅y,x⁆⁻¹ by simp only [commutatorElement_def];group]
    exact S.inv_mem ht
  have he : commutator G ≤ S := Subgroup.commutator_le.mpr
    (fun x _ y _ => close_comm (fun _ _ _ => mem_univ _) S hh x
      Group.IsPerfect.mem_commutator y (mem_univ _))
  exact fun _ => he Group.IsPerfect.mem_commutator

theorem comm_bound {d : ℝ} {q : Dual G} (h : QM d q) (x : G) (hx : x ∈ commutatorSet G) :
    |q (atom x)| ≤ d := by
  obtain ⟨a,b,rfl⟩ := hx
  have he := h.defect (a*b*a⁻¹) b⁻¹
  have hi : q (atom b⁻¹) = -q (atom b) := by simpa using h.power b (-1)
  rwa [h.conj,hi,add_neg_cancel,zero_sub,abs_neg,← commutatorElement_def] at he

theorem binary_embedding (G : Type) [Group G] [Countable G] [Group.IsPerfect G] :
    ∃ (H : Type) (_ : Group H), Binary H ∧
      ∃ ι : G →* H, Injective ι ∧ Preserves ι := by
  obtain ⟨S,hs,hc,hQ⟩ := capture (commutatorSet G) (Set.to_countable _)
    ⟨_,1,1,rfl⟩
  have h : ∀ g, diag g ∈ S := double_comm (S.comap diag) hc
  let ι := diag.codRestrict S h
  refine ⟨S,inferInstance,hs,ι,fun _ _ e => diag_inj (congrArg S.subtype e),?_⟩
  intro d hd q hq
  obtain ⟨p,hp,he⟩ := lifted hq hd (hQ d hd q hq ⟨d,hd,comm_bound hq⟩)
  refine ⟨p,hp,dual_ext ?_⟩
  intro x
  rw [LinearMap.comp_apply,push_atom]
  exact he _ _ rfl

end DiagonalAmalgam.Two
end
