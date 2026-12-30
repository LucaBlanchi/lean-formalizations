module
public import Proofs.Power.Basis

@[expose] public noncomputable section
namespace NonNormalTower.Power
open Function Finset Filter
open scoped Classical

variable {G : Type} [Group G] {p i j : ℕ} {a b x y : G}

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Fact p.Prime]
    (hp : Pro p G) (h : Potent p G)
include hp h

lemma finite_level (fg : DenseFG G) (n : ℕ) :
    ∃ T : Set G, T.Finite ∧ ∀ x, ∃ t ∈ T, modP p n x = modP p n t := by
  induction n with
  | zero =>
    exact ⟨{1},Set.finite_singleton _,fun x => ⟨1,rfl,eq_mod.mpr (test.mpr fun _ => by simp [D])⟩⟩
  | succ n ih =>
    obtain ⟨S,hs,hs'⟩ := ih
    obtain ⟨T,ht,ht'⟩ := cover (p:=p) fg
    refine ⟨Set.image2 (fun s t => s*t^(p^n)) S T,hs.image2 _ ht,fun x => ?_⟩
    obtain ⟨s,a,b⟩ := hs' x
    obtain ⟨y,e⟩ := (powers hp h).mp (eq_mod.mp b.symm)
    obtain ⟨t,c,d⟩ := ht' y
    refine ⟨_,⟨s,a,t,c,rfl⟩,?_⟩
    rw [map_mul,← lift_mod d n,e,← map_mul,mul_inv_cancel_left]

lemma openP (fg : DenseFG G) (i : ℕ) : Open (P p i : Subgroup G) := by
  obtain ⟨T,ht,hT⟩ := finite_level hp h fg i
  let S := {t ∈ T | modP p i t ≠ 1}
  have hs : S.Finite := ht.subset (fun _ hx => hx.1)
  have he : ((P p i : Subgroup G) : Set G)ᶜ = ⋃ t ∈ S, {x | modP p i t = modP p i x} := by
    ext x
    have mem : x ∈ P p i ↔ modP p i x = 1 := (QuotientGroup.eq_one_iff _).symm
    rw [Set.mem_compl_iff,Set.mem_iUnion₂]
    change x ∉ P p i ↔ ∃ t, ∃ _ : t ∈ S, modP p i t = modP p i x
    rw [mem]
    constructor
    · intro e
      obtain ⟨t,u,v⟩ := hT x
      exact ⟨t,⟨u,v ▸ e⟩,v.symm⟩
    · rintro ⟨t,⟨_,u⟩,v⟩ e
      exact u (v.trans e)
  unfold Open
  rw [← isClosed_compl_iff,he]
  exact hs.isClosed_biUnion (fun t _ => closedFiber p i t)

lemma filtration : Filtration p (P p : ℕ → Subgroup G) := by
  refine ⟨eq_top_iff.mpr (fun x _ => test.mpr fun _ => by simp [D]),
    fun i j he x hx => test.mpr fun N => down p he (test.mp hx N),
    fun i x hx => test.mpr fun N => by rw [map_pow]; exact step (test.mp hx N),?_,?_⟩
  · intro i j x hx
    obtain ⟨y,rfl⟩ := (powers hp h).mp hx
    exact ⟨_,(powers hp h).mpr ⟨y,rfl⟩,by rw [pow_add,pow_mul]⟩
  · intro i j x y hx hy
    obtain ⟨a,rfl⟩ := (powers hp h).mp hx
    obtain ⟨b,rfl⟩ := (powers hp h).mp hy
    apply test.mpr
    intro N
    change π N (delta _ _) ∈ D _ _
    rw [map_delta,map_pow,map_pow]
    have t := raise_pow (shift (p:=p) (i:=0) (x:=π N a) (by simp [D]) (π N b)) i
    have v := (D p (0+1+i)).inv_mem t
    rw [invert] at v
    have u := raise_pow v j
    rw [show 0+1+i+j=i+j+1 by omega] at u
    rw [← invert]
    exact Subgroup.inv_mem _ u

lemma full (fg : DenseFG G) : Filtration p (P p : ℕ → Subgroup G) ∧ Descending (P p : ℕ → Subgroup G) :=
  ⟨filtration hp h, (filtration hp h).shrink,openP hp h fg,fun _ => separates hp⟩

omit hp h [Fact p.Prime] [CompactSpace G] [IsTopologicalGroup G] in
lemma descend {V : Type} [Group V] [TopologicalSpace V] {f : G →* V} (hf : Injective f)
    (op : IsOpenMap f) {L : ℕ → Subgroup G} (d : Descending L) :
    Descending (fun i => (L i).map f) := by
  refine ⟨fun i j he => Subgroup.map_mono (d.1 he),fun i => op _ (d.2.1 i),?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := hx 0
  have he : y = 1 := d.2.2 y fun i => by
    obtain ⟨z,hz,hzy⟩ := hx i
    exact hf hzy ▸ hz
  rw [he,map_one]

end NonNormalTower.Power
