module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Proofs.Range
public import Mathlib.Algebra.Group.Subgroup.Map
@[expose] public section
noncomputable section
namespace Cheeger
open Finset
variable {G : Type} [Group G]

open Classical
variable {H K : Type} [Group H] [Group K]

omit [Group H] in
theorem fiber_bound (S : Finset G) {h : ℝ} (hs : Sharp S h) (F : Finset K)
    (x : K → G) (y : K → H) (i : G → K)
    (inj : ∀ a b, x a = x b → y a = y b → a = b)
    (ix : ∀ g a, x (i g * a) = g * x a) (iy : ∀ g a, y (i g * a) = y a) :
    h * F.card ≤ ∑ s ∈ S, outside (i s) F := by
  let L (E : Finset K) (b : H) := (E.filter fun a => y a = b).image x
  have count (E : Finset K) (he : E ⊆ F) : ∑ b ∈ F.image y, ((L E b).card : ℝ) = E.card := by
    have hh (b : H) : (L E b).card = (E.filter fun a => y a = b).card :=
      card_image_of_injOn (by
        intro u hu v hv e
        exact inj u v e ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm))
    simp only [hh,← Nat.cast_sum]
    have H := sum_card_fiberwise_eq_card_filter E (F.image y) y
    convert! congrArg (Nat.cast : ℕ → ℝ) H using 1
    symm
    rw [filter_true_of_mem (fun a ha => mem_image_of_mem y (he ha))]
  rw [← count F (by rfl),mul_sum]
  refine le_trans (sum_le_sum (fun b _ => hs.1 (L F b))) ?_
  unfold cost
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  let E := F.filter fun a => i s*a ∉ F
  change _ ≤ (E.card : ℝ)
  rw [← count E (filter_subset _ _)]
  apply sum_le_sum
  intro b _
  unfold outside
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hn⟩ := mem_filter.mp hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  refine mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_filter.mpr ⟨hw,?_⟩,he⟩,rfl⟩
  exact fun hm => hn (mem_image.mpr ⟨_,mem_filter.mpr ⟨hm,(iy s w).trans he⟩,ix s w⟩)

theorem mark_lift (S : Finset G) (hs : GoodMark S) (L : Subgroup K)
    (i : G →* K) (h : ∀ s ∈ S, i s ∈ L) (g : G) : i g ∈ L := by
  have hle : Subgroup.closure (S : Set G) ≤ L.comap i := (Subgroup.closure_le _).mpr (fun {_} m => h _ m)
  rw [hs.2.2] at hle
  exact hle (Subgroup.mem_top g)

def mix (S : Finset G) (T : Finset H) : Finset (G × H) :=
  S.image (MonoidHom.inl G H) ∪ T.image (MonoidHom.inr G H)

theorem mix_sharp {S : Finset G} {T : Finset H} {h k : ℝ} (hs : GoodMark S)
    (ht : GoodMark T) (sa : Sharp S h) (sb : Sharp T k) :
    GoodMark (mix S T) ∧ (mix S T).card = S.card+T.card ∧ Sharp (mix S T) (h+k) := by
  let i : G →* G × H := MonoidHom.inl G H
  let j : H →* G × H := MonoidHom.inr G H
  have ii : Function.Injective i := fun _ _ e => congrArg Prod.fst e
  have jj : Function.Injective j := fun _ _ e => congrArg Prod.snd e
  have dis : Disjoint (S.image i) (T.image j) := by
    apply disjoint_left.mpr
    intro x h1 h2
    obtain ⟨s,hm,rfl⟩ := mem_image.mp h1
    obtain ⟨t,_,e⟩ := mem_image.mp h2
    exact hs.1 ((show s = 1 from congrArg Prod.fst e.symm) ▸ hm)
  let U := S.image i ∪ T.image j
  have left (s) (m : s ∈ S) : i s ∈ U := mem_union_left _ (mem_image_of_mem i m)
  have right (t) (m : t ∈ T) : j t ∈ U := mem_union_right _ (mem_image_of_mem j m)
  have split (F : Finset (G × H)) : cost U F = (∑ s ∈ S, outside (i s) F) +
      (∑ t ∈ T, outside (j t) F) := by
    rw [cost,sum_union dis,sum_image ii.injOn,sum_image jj.injOn]
  change GoodMark U ∧ U.card = S.card+T.card ∧ Sharp U (h+k)
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
  · intro hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨s,hm,e⟩ := mem_image.mp hm
      exact hs.1 ((ii (e.trans (map_one i).symm)) ▸ hm)
    obtain ⟨t,hm,e⟩ := mem_image.mp hm
    exact ht.1 ((jj (e.trans (map_one j).symm)) ▸ hm)
  · intro u hm
    rcases mem_union.mp hm with hm|hm
    · obtain ⟨s,mt,rfl⟩ := mem_image.mp hm
      rw [← map_inv]; exact left _ (hs.2.1 s mt)
    obtain ⟨t,mt,rfl⟩ := mem_image.mp hm
    rw [← map_inv]; exact right _ (ht.2.1 t mt)
  · apply top_unique
    rintro ⟨x,y⟩ _
    have hl := mark_lift S hs (Subgroup.closure (U : Set (G × H))) i
      (fun s m => Subgroup.subset_closure (left s m)) x
    have hr := mark_lift T ht (Subgroup.closure (U : Set (G × H))) j
      (fun t m => Subgroup.subset_closure (right t m)) y
    have eq : (x,y) = i x * j y := by change (x,y) = (x,1)*(1,y); simp
    rw [eq]; exact Subgroup.mul_mem _ hl hr
  · rw [card_union_of_disjoint dis,card_image_of_injective _ ii,card_image_of_injective _ jj]
  · intro F
    rw [split,add_mul]
    exact add_le_add
      (fiber_bound S sa F Prod.fst Prod.snd i (fun _ _ => Prod.ext)
        (fun _ _ => rfl) (fun _ z => one_mul z.2))
      (fiber_bound T sb F Prod.snd Prod.fst j (fun _ _ u v => Prod.ext v u)
        (fun _ _ => rfl) (fun _ z => one_mul z.1))
  intro ε pos
  obtain ⟨A,ha,la⟩ := sa.2 (ε/2) (by linarith)
  obtain ⟨B,hb,lb⟩ := sb.2 (ε/2) (by linarith)
  refine ⟨A ×ˢ B,ha.product hb,?_⟩
  have l (s : G) : outside (i s) (A ×ˢ B) = outside s A * B.card := by
    have eq : ((A ×ˢ B).filter fun z => i s * z ∉ A ×ˢ B) =
        (A.filter fun x => s*x ∉ A) ×ˢ B := by
      ext ⟨x,y⟩
      simp [i,MonoidHom.inl]; tauto
    unfold outside; convert! congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card eq) using 1
    · congr 3
    rw [card_product,Nat.cast_mul]
  have r (t : H) : outside (j t) (A ×ˢ B) = outside t B * A.card := by
    have eq : ((A ×ˢ B).filter fun z => j t * z ∉ A ×ˢ B) =
        A ×ˢ (B.filter fun y => t*y ∉ B) := by
      ext ⟨x,y⟩
      simp [j,MonoidHom.inr]; tauto
    unfold outside; convert! congrArg (Nat.cast : ℕ → ℝ) (congrArg Finset.card eq) using 1
    · congr 3
    rw [card_product,Nat.cast_mul,mul_comm]
  rw [split,card_product,Nat.cast_mul]
  simp only [l,r,← sum_mul]
  unfold cost at la lb
  linarith [mul_le_mul_of_nonneg_right la (Nat.cast_nonneg (α := ℝ) B.card),
    mul_le_mul_of_nonneg_right lb (Nat.cast_nonneg (α := ℝ) A.card)]

theorem Realized.prod {d e : ℕ} {h k : ℝ} (a : Realized d h) (b : Realized e k) :
    Realized (d+e) (h+k) := by
  obtain ⟨G,ig,S,hs,rfl,sa⟩ := a
  obtain ⟨H,ih,T,ht,rfl,sb⟩ := b
  exact ⟨G × H,inferInstance,mix S T,mix_sharp hs ht sa sb⟩

end Cheeger
