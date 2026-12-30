module

public import Proofs.Fast

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Finset Street Route

variable {α G H K : Type} [Group G] [Group H] [Group K] {n m : ℕ}

def Depth (G : Type) [Group G] (n : ℕ) := derivedSeries G n = ⊥

lemma Depth.mono (h : Depth G n) (le : n ≤ m) : Depth G m :=
  le_bot_iff.mp ((derivedSeries_antitone G le).trans h.le)

lemma Depth.abelian (A : Type) [CommGroup A] : Depth A 1 :=
  le_bot_iff.mp (Abelianization.commutator_subset_ker (MonoidHom.id A))

lemma Depth.map (h : Depth H n) (f : G →* H) {x : G} (hx : x ∈ derivedSeries G n) :
    f x = 1 :=
  Subgroup.mem_bot.mp (h ▸ map_derivedSeries_le_derivedSeries f n (Subgroup.mem_map_of_mem f hx))

lemma Depth.inj (h : Depth H n) (f : G →* H) (i : Function.Injective f) : Depth G n := by
  refine le_bot_iff.mp fun x hx => Subgroup.mem_bot.mpr (i ?_)
  rw [h.map f hx,map_one]

lemma Depth.prod (a : Depth G n) (b : Depth H n) : Depth (G × H) n :=
  le_bot_iff.mp fun _ hx => Subgroup.mem_bot.mpr
    (Prod.ext (a.map (MonoidHom.fst G H) hx) (b.map (MonoidHom.snd G H) hx))

lemma Depth.pi (a : Depth G n) (I : Type) : Depth (I → G) n :=
  le_bot_iff.mp fun _ hx => Subgroup.mem_bot.mpr
    (funext fun i => a.map (Pi.evalMonoidHom (fun _ : I => G) i) hx)

lemma Depth.ext (a : Depth G n) (b : Depth H m) (f : G →* K) (q : K →* H)
    (e : q.ker ≤ f.range) : Depth K (m+n) := by
  refine le_bot_iff.mp (Subgroup.map_bot f ▸ a ▸ ?_)
  clear a
  induction n with
  | zero =>
    exact f.range_eq_map ▸ ((derivedSeries K m).map_eq_bot_iff.mp
      (le_bot_iff.mp ((map_derivedSeries_le_derivedSeries q m).trans b.le))).trans e
  | succ n ih => exact Subgroup.commutator_le_map_commutator ih ih

lemma Depth.wreath (a : Depth G n) (b : Depth H m) : Depth (G ≀ᵣ H) (m+n) := by
  let f : (H → G) →* G ≀ᵣ H :=
    { toFun := fun g => ⟨g,1⟩
      map_one' := rfl
      map_mul' := fun g h => RegularWreathProduct.ext (funext fun x => by simp) (by simp) }
  refine Depth.ext (a.pi H) b f RegularWreathProduct.rightHom ?_
  intro p h
  exact ⟨p.left,RegularWreathProduct.ext rfl (show p.right = 1 from h).symm⟩

lemma depth_lamp : Depth Lamp 4 := by
  have bit := Depth.abelian Bit
  have dial : Depth Dial 2 := bit.wreath bit
  have side : Depth Switch 2 := (bit.mono (by decide : 1 ≤ 2)).prod (dial.pi _)
  have p : Depth P 2 := (Depth.abelian _).wreath (Depth.abelian _)
  exact side.wreath p

lemma depth_world (m : ℕ) [NeZero m] {L : Type} [Group L] (d : Depth L 4) :
    Depth (Route.World (Route.Grid m) L) 5 :=
  (d.prod ((Depth.abelian Bit).mono (by decide : 1 ≤ 4))).wreath (Depth.abelian _)

variable [Fintype α] (g : α → G)
abbrev generated := Subgroup.closure (alphabetSet g : Set G)
def restrictTo (i : α) : generated g := ⟨g i,Subgroup.subset_closure (mark_mem g i)⟩

@[simp] lemma restrict_val (w : List α) :
    (generated g).subtype (val (restrictTo g) w) = val g w := by
  induction w with
  | nil => simp
  | cons a w ih => rw [val_cons,map_mul,ih]; rfl

lemma restrict_size (w : List α) : wordCost (restrictTo g) w = wordCost g w := by
  obtain ⟨v,hv,eq⟩ := shortest g w
  obtain ⟨u,hu,e⟩ := shortest (restrictTo g) w
  apply le_antisymm
  · have a : val (restrictTo g) v = val (restrictTo g) w := by
      apply (generated g).subtype_injective
      rw [restrict_val,restrict_val,eq]
    exact (size_le_of_eq a).trans_eq hv
  have a : val g u = val g w := by rw [← restrict_val g u,← restrict_val g w,e]
  exact (size_le_of_eq a).trans_eq hu

variable {g}
lemma Route.Frame.restrict (h : Frame g) : Frame (restrictTo g) := by
  refine ⟨fun _ _ e => h.inj (congrArg Subtype.val e),?_,
    fun i e => h.ne i (congrArg Subtype.val e)⟩
  intro i
  obtain ⟨j,e⟩ := h.sym i
  exact ⟨j,Subtype.ext e⟩

omit [Group G] in
lemma mark_iff {x : G} : x ∈ alphabetSet g ↔ ∃ i, g i = x := by simp [alphabetSet]

lemma Route.Frame.good (h : Frame g) : GoodMark (alphabetSet (restrictTo g)) := by
  constructor
  · intro hm
    obtain ⟨i,e⟩ := mark_iff.mp hm
    exact h.restrict.ne _ e
  constructor
  · intro s hs
    obtain ⟨i,rfl⟩ := mark_iff.mp hs
    obtain ⟨j,e⟩ := h.restrict.sym i
    exact mark_iff.mpr ⟨j,e⟩
  have eq : (alphabetSet (restrictTo g) : Set (generated g)) =
      (generated g).subtype ⁻¹' (alphabetSet g : Set G) := by
    ext x
    simp only [mem_coe,mark_iff,Set.mem_preimage]
    exact ⟨fun ⟨i,e⟩ => ⟨i,congrArg Subtype.val e⟩,fun ⟨i,e⟩ => ⟨i,Subtype.ext e⟩⟩
  rw [eq]
  exact Subgroup.closure_preimage_eq_top _

lemma Route.Frame.speed [Nonempty α] (h : Frame g) :
    HasSpeed (alphabetSet (restrictTo g)) (rate g) := by
  have e : rate (restrictTo g) = rate g := by
    have q := rate_limit (restrictTo g)
    simp only [travel,restrict_size] at q
    exact tendsto_nhds_unique q (rate_limit g)
  rw [← e]
  exact has_rate h.restrict.inj

end Cheeger.Speed
