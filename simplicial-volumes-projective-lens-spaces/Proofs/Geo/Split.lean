module

public import Proofs.Geo.Cover

/-! The boundary in the overlap detects whether a high-dimensional cycle fills. -/
@[expose] public noncomputable section
namespace CyclicBar.Geo
open Convexity Finset
open scoped Classical unitInterval

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {m n i : ℕ} {U V W : Set X} {A : Type} [CommRing A]

lemma split_small {c : Sc A X m} (h : Carries (Small U V) c) :
    ∃ a b, Inside U a ∧ Inside V b ∧ c = a+b := by
  let a := c.filter (Within U)
  let b := c.filter (fun x => ¬Within U x)
  refine ⟨a,b,?_,?_,?_⟩
  · intro x hx
    rw [show a = c.filter (Within U) from rfl,Finsupp.support_filter] at hx
    exact (mem_filter.mp hx).2
  · intro x hx
    rw [show b = c.filter (fun x => ¬Within U x) from rfl,Finsupp.support_filter] at hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    exact (h _ m).resolve_left e
  ext x
  simp [a,b]


lemma bd_iterate (k : ℕ) (c : Sc A X (m+1)) : bd (iterate k c) = iterate k (bd c) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_step,iterate_step,bd_sd,ih]

lemma Cover.split {c : Sc A X (m+1)} (p : Cover U V)
    (h : Inside (U ∪ V) c) (e : Cycle c) :
    ∃ a b, Inside U a ∧ Inside V b ∧ bd a = bd b ∧ Fills (U ∪ V) (c - (a-b)) := by
  obtain ⟨k,g⟩ := (p.small h).exists
  obtain ⟨a,b,t,u,f⟩ := split_small g
  have eq := e.iterate k
  change bd (iterate k c) = 0 at eq
  rw [f,map_add,← eq_neg_iff_add_eq_zero] at eq
  refine ⟨a,-b,t,?_,by rw [map_neg,eq],?_⟩
  · simpa only [neg_one_smul] using u.smul (-1:A)
  rw [sub_neg_eq_add,←f]
  exact iterate_fill h e _

variable {a b : Sc A X (m+1)}

lemma overlap (ha : Inside U a) (hb : Inside V b) (e : bd a = bd b) :
    Inside (U ∩ V) (bd a) :=
  inside_inter (inside_bd ha) (e.symm ▸ inside_bd hb)

lemma Cover.cut_fill (p : Cover U V) (ha : Inside U a) (hb : Inside V b) (e : bd a = bd b)
    (h : Fills (U ∪ V) (a-b)) : Fills (U ∩ V) (bd a) := by
  obtain ⟨w,hw,q⟩ := h
  obtain ⟨k,g⟩ := (p.small hw).exists
  obtain ⟨u,v,hu,hv,he⟩ := split_small g
  have eq : iterate k a - bd u = iterate k b + bd v := by
    have hh := bd_iterate k w
    rw [he,map_add,q,map_sub] at hh
    rw [sub_eq_iff_eq_add]
    exact (sub_eq_iff_eq_add.mp hh.symm).trans (by abel)
  have f : Fills (U ∩ V) (iterate k (bd a)) := by
    refine ⟨_,inside_inter ((inside_iterate ha k).sub (inside_bd hu)) ?_,?_⟩
    · rw [eq]
      exact (inside_iterate hb k).add (inside_bd hv)
    rw [map_sub,bd_bd,sub_zero,bd_iterate]
  have z := (iterate_fill (overlap ha hb e) (cycle_bd _) k).add f
  rwa [sub_add_cancel] at z

lemma union_fill (hu : High A U (m+1)) (hv : High A V (m+1))
    (ha : Inside U a) (hb : Inside V b) (e : bd a = bd b)
    (h : Fills (U ∩ V) (bd a)) : Fills (U ∪ V) (a-b) := by
  obtain ⟨w,hw,q⟩ := h
  have fu := hu (a-w) (ha.sub (inside_mono hw Set.inter_subset_left))
    (show bd (a-w) = 0 by rw [map_sub,q,sub_self])
  have fv := hv (b-w) (hb.sub (inside_mono hw Set.inter_subset_right))
    (show bd (b-w) = 0 by rw [map_sub,q,e,sub_self])
  have sum := (fu.mono (Set.subset_union_left (t:=V))).sub (fv.mono Set.subset_union_right)
  rwa [sub_sub_sub_cancel_right] at sum

lemma cover_high (p : Cover U V) (hu : High A U (m+1)) (hv : High A V (m+1))
    (h : High A (U ∩ V) m) : High A (U ∪ V) (m+1) := by
  intro c hc e
  obtain ⟨u,v,t,s,he,f⟩ := p.split hc e
  have q := f.add (union_fill hu hv t s he (h _ (overlap t s he) (cycle_bd _)))
  rwa [sub_add_cancel] at q

lemma cover_basis (p : Cover U V) (hu : High A U (m+1)) (hv : High A V (m+1))
    (ha : Inside U a) (hb : Inside V b) (e : bd a = bd b)
    (h : Basis (U ∩ V) (bd a)) : Basis (U ∪ V) (a-b) := by
  refine ⟨(inside_mono ha Set.subset_union_left).sub (inside_mono hb Set.subset_union_right),
    show bd (a-b) = 0 by rw [map_sub,e,sub_self],?_,?_⟩
  · intro c hc ec
    obtain ⟨u,v,t,s,he,f⟩ := p.split hc ec
    obtain ⟨r,k⟩ := h.2.2.1 _ (overlap t s he) (cycle_bd _)
    have q := union_fill hu hv (t.sub (ha.smul r)) (s.sub (hb.smul r))
      (by rw [map_sub,map_sub,map_smul,map_smul,e,he]) (by rw [map_sub,map_smul];exact k)
    refine ⟨r,?_⟩
    rw [smul_sub]
    convert f.add q using 1
    abel
  · intro r hr
    apply h.2.2.2
    rw [← map_smul]
    rw [smul_sub] at hr
    exact p.cut_fill (ha.smul r) (hb.smul r) (by rw [map_smul,map_smul,e]) hr

end CyclicBar.Geo
