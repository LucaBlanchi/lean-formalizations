module
public import Proofs.Displace
@[expose] public section
noncomputable section
namespace Gleason
open Set Filter MeasureTheory Topology Classical InnerProductSpace Module
open scoped Pointwise ENNReal RealInnerProductSpace
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]


private theorem closed_all {X : Type} {Y : Sort*} [TopologicalSpace X] {P : X → Y → Prop}
    (c : ∀ y, IsClosed {x | P x y}) : IsClosed {x | ∀ y, P x y} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter c

theorem separate {h : G} (ne : h ≠ 1) :
    ∃ C B : Set G, ∃ K : Subgroup G, IsCompact C ∧ IsCompact B ∧ 1 ∈ C ∧ C⁻¹ = C ∧ h ∉ C ∧
      Disjoint (C^3) B ∧ (∀ g ∉ K, ∃ k : ℕ, g^k ∈ B) ∧ (K : Set G) ⊆ C ∧
      IsClosed (K : Set G) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let π := regular (G := G)
  obtain ⟨z,m⟩ := moved ne
  obtain ⟨V,fd,i,x,hx,mx⟩ := π.detect m
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr mx)
  have nx : 0 < ‖x‖ := norm_pos_iff.mpr (by rintro rfl; simp at mx)
  obtain ⟨a,pa,ha⟩ := exists_between (lt_min (by norm_num : (0:ℝ) < 1/6)
    (div_pos p nx))
  let C := {g : G | ∀ v ∈ V, ‖π.act g v - v‖ ≤ a * ‖v‖}
  let K : Subgroup G := {
    carrier := {g : G | ∀ v ∈ V, π.act g v = v}
    one_mem' := fun v _ => π.one v
    mul_mem' := fun {g y} hg hy v hv => by rw [π.mul,hy v hv,hg v hv]
    inv_mem' := fun {y} hy v hv => by
      apply (π.act y).injective
      rw [← π.mul,mul_inv_cancel,π.one,hy v hv] }
  let A := {q : G × V | 1/2 ≤ ‖π.act q.1 q.2 - (q.2 : Hil G)‖}
  let S := Metric.sphere (0:V) 1
  let B := Prod.fst '' ((univ ×ˢ S) ∩ A)
  have c (v : Hil G) : Continuous (fun g => π.act g v) := π.co v
  have ca : IsClosed A := isClosed_le continuous_const
    ((π.cont.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).sub
      (continuous_subtype_val.comp continuous_snd)).norm
  have := FiniteDimensional.proper_real V
  have r (g : G) (v : Hil G) : ‖π.act g⁻¹ v - v‖ = ‖π.act g v - v‖ := by
    rw [← (π.act g).norm_map (π.act g⁻¹ v - v),map_sub,← π.mul,mul_inv_cancel,π.one,norm_sub_rev]
  have o : 1 ∈ C := fun v _ => by rw [π.one,sub_self,norm_zero]; positivity
  have t (g b : G) (v : Hil G) :
      ‖π.act (g*b) v - v‖ ≤ ‖π.act b v - v‖ + ‖π.act g v - v‖ := by
    rw [π.mul,← (π.act g).norm_map (π.act b v - v),map_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  refine ⟨C,B,K,?_,((isCompact_univ.prod (isCompact_sphere _ _)).inter_right ca).image
    continuous_fst,o,?_,?_,?_,?_,?_,?_⟩
  · exact (closed_all fun v => closed_all fun _ =>
      isClosed_le ((c v).sub continuous_const).norm continuous_const).isCompact
  · ext g
    change (∀ v ∈ V, ‖π.act g⁻¹ v - v‖ ≤ a * ‖v‖) ↔ _
    simp only [r,C,mem_ofPred_eq]
  · exact fun f => ((lt_div_iff₀ nx).mp (lt_min_iff.mp ha).2).not_ge (f x hx)
  · rw [show (3:ℕ) = 2+1 from rfl,pow_succ,sq]
    apply Set.disjoint_left.mpr
    rintro _ ⟨_,⟨b,hb,d,hd,rfl⟩,e,he,rfl⟩ ⟨⟨g,v⟩,⟨⟨_,hv⟩,hh⟩,eq⟩
    change g = _ at eq
    subst g
    have vn : ‖(v:Hil G)‖ = 1 := by simpa [S,Metric.mem_sphere] using hv
    change 1/2 ≤ ‖π.act (b*d*e) (v:Hil G) - v‖ at hh
    have bb := hb v v.property
    have dd := hd v v.property
    have ee := he v v.property
    rw [vn] at bb dd ee
    linarith [t (b*d) e v,t b d v,(lt_min_iff.mp ha).1]
  · intro g hg
    change ¬∀ y ∈ V, π.act g y = y at hg
    push Not at hg
    obtain ⟨y,hy,my⟩ := hg
    obtain ⟨k,v,hv,b⟩ := π.large i hy my
    exact ⟨k,(g^k,v),⟨⟨trivial,by simpa [S,Metric.mem_sphere] using hv⟩,b⟩,rfl⟩
  · intro g hg v hv
    change ∀ y ∈ V, π.act g y = y at hg
    rw [hg v hv,sub_self,norm_zero]
    positivity
  · exact closed_all fun v => closed_all fun _ =>
      isClosed_eq (c v) continuous_const
end Gleason
