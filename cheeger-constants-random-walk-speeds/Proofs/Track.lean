module

public import Proofs.Mix

@[expose] public noncomputable section

namespace Cheeger.Speed
open Classical Filter Finset Route

variable {G : Type} [Group G] {α : Type} {S : Finset G}

omit [Group G] in
lemma mark_subtype (S : Finset G) : alphabetSet (fun x : S => x.val) = S := by
  ext x
  rw [mark_iff]
  exact ⟨fun ⟨a,e⟩ => e ▸ a.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

lemma speed_exists (hs : S.Nonempty) : ∃ v ∈ Set.Icc (0:ℝ) 1, HasSpeed S v := by
  have : Nonempty S := hs.to_subtype
  refine ⟨_,rate_bounds (fun x : S => x.val),?_⟩
  have h := has_rate (g := fun x : S => x.val) Subtype.val_injective
  rwa [mark_subtype] at h

lemma HasSpeed.bounds {v : ℝ} (h : HasSpeed S v) (hs : S.Nonempty) : v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨w,hw,q⟩ := speed_exists hs
  rwa [tendsto_nhds_unique h q]

/-- Unnormalised coordinates add under the disjoint-union marking.
The zero-degree element is used only as an empty product. -/
def Track (sol : Bool) (d : ℕ) (h w : ℝ) :=
  (d = 0 ∧ h = 0 ∧ w = 0) ∨ (0 < d ∧
    ∃ (G : Type) (_ : Group G) (S : Finset G) (v : ℝ), GoodMark S ∧ S.card = d ∧
      Sharp S h ∧ HasSpeed S v ∧ w = d*v ∧ (sol = true → Depth G 5))

def Vertical (d : ℕ) (w : ℝ) := Track true d 0 w
variable {sol : Bool} {d e : ℕ} {h k w z : ℝ}

lemma Track.forget (a : Track sol d h w) : Track false d h w := by
  rcases a with a|⟨p,G,i,S,v,s,c,l,r,t,_⟩
  · exact .inl a
  exact .inr ⟨p,G,i,S,v,s,c,l,r,t,by simp⟩

lemma Track.bounds (a : Track sol d h w) : 0 ≤ w ∧ w ≤ d := by
  rcases a with ⟨rfl,rfl,rfl⟩|⟨p,G,i,S,v,s,c,l,r,rfl,_⟩
  · simp
  have b := r.bounds (card_pos.mp (by omega))
  exact ⟨mul_nonneg (by positivity) b.1,mul_le_of_le_one_right (by positivity) b.2⟩

theorem Track.add (a : Track sol d h w) (b : Track sol e k z) :
    Track sol (d+e) (h+k) (w+z) := by
  rcases a with ⟨rfl,rfl,rfl⟩|⟨p,G,i,S,v,s,rfl,l,r,rfl,dg⟩
  · simpa using b
  rcases b with ⟨rfl,rfl,rfl⟩|⟨q,H,j,T,u,t,rfl,m,a,rfl,dh⟩
  · simp only [add_zero]
    exact .inr ⟨p,G,i,S,v,s,rfl,l,r,rfl,dg⟩
  obtain ⟨good,card,bound⟩ := mix_sharp s t l m
  exact .inr ⟨by omega,G × H,inferInstance,mix S T,_,good,card,bound,
    mix_speed s good t p q card r a,by push_cast; field_simp,fun e => (dg e).prod (dh e)⟩

lemma Track.repeat (a : Track sol d h w) (n : ℕ) :
    Track sol (n*d) (n*h) (n*w) := by
  induction n with
  | zero => exact .inl (by simp)
  | succ n ih => simpa [Nat.succ_mul,add_mul] using ih.add a

lemma Vertical.add (a : Vertical d w) (b : Vertical e z) : Vertical (d+e) (w+z) := by
  simpa [Vertical] using Track.add a b

lemma Vertical.repeat (a : Vertical d w) (n : ℕ) : Vertical (n*d) (n*w) := by
  simpa [Vertical] using Track.repeat a n

omit [Group G] in
lemma card_mark [Fintype α] {g : α → G} (h : Function.Injective g) :
    (alphabetSet g).card = Fintype.card α := (card_image_of_injective _ h).trans card_univ

lemma Vertical.frame [Fintype α] [Nonempty α] {g : α → G} (a : Frame g) (b : Depth G 5) :
    Vertical (Fintype.card α) (Fintype.card α * rate g) := by
  have dep := b.inj (generated g).subtype (generated g).subtype_injective
  refine .inr ⟨Fintype.card_pos,generated g,inferInstance,_,rate g,a.good,?_,
    dep.reiter.zero _,a.speed,rfl,fun _ => dep⟩
  exact card_mark a.restrict.inj

theorem Vertical.zero (d : ℕ) : Vertical d 0 := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · exact .inl ⟨rfl,rfl,rfl⟩
  let A := Multiplicative (ZMod (d+1))
  let S : Finset A := univ.erase 1
  have card : S.card = d := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    simp [A,ZMod.card]
  have good : GoodMark S := by
    refine ⟨by simp [S],fun s hs => by simpa [S] using hs,?_⟩
    apply top_unique
    intro x _
    by_cases h : x = 1
    · exact h.symm ▸ (Subgroup.one_mem _)
    exact Subgroup.subset_closure (by simp [S,h])
  have dep := (Depth.abelian A).mono (by decide : 1 ≤ 5)
  obtain ⟨v,hv,h⟩ := speed_exists (card_pos.mp (by omega : 0 < S.card))
  have vz : v ≤ 0 := by
    refine le_of_tendsto_of_tendsto h
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))) ?_
    have : Nonempty S := (card_pos.mp (by omega : 0 < S.card)).to_subtype
    refine Eventually.of_forall fun n => div_le_div_of_nonneg_right ?_ (by positivity)
    have one : mean S n (fun _ => 1) = 1 := by
      simpa using mean_affine S (card_pos.mp (by omega)) n (fun _ => 0) 0 1
    refine (mean_mono S n ?_).trans_eq one
    intro x
    by_cases e : x = 1
    · simp [e]
    have m : x ∈ S := by simp [S,e]
    exact_mod_cast (show length S x ≤ 1 by simpa using (Path.step m Path.nil).upper)
  exact .inr ⟨p,A,inferInstance,S,v,good,card,dep.reiter.zero _,h,
    by rw [le_antisymm vz hv.1,mul_zero],fun _ => dep⟩

theorem Vertical.fast {u : ℝ} (h : u < 1) :
    ∃ (d : ℕ) (v : ℝ), 0 < d ∧ u < v ∧ Vertical d (d*v) := by
  obtain ⟨m,hm,le⟩ := Route.fast h
  have a := action_frame (grid_frame m) (unit_frame (α := Bank m))
  have b := depth_world m ((Depth.abelian (Bank m → Street.Bit)).mono (by decide : 1 ≤ 4))
  exact ⟨_,_,Fintype.card_pos,le,Vertical.frame a b⟩

theorem Vertical.interval :
    ∃ (d : ℕ) (a b : ℝ), 0 < d ∧ a < b ∧ ∀ x ∈ Set.Icc a b, Vertical d x := by
  obtain ⟨a,b,h,r⟩ := Fixed.interval
  let D := Fintype.card Fixed.alphabet
  have p : 0 < D := Fintype.card_pos
  have q : (0:ℝ) < D := by positivity
  refine ⟨D,D*a,D*b,p,mul_lt_mul_of_pos_left h q,fun x hx => ?_⟩
  obtain ⟨R,e⟩ := r (x/D) ⟨(le_div_iff₀ q).mpr (by linarith [hx.1]),
    (div_le_iff₀ q).mpr (by linarith [hx.2])⟩
  have k := Vertical.frame (action_frame (grid_frame 3072) (letter_frame R))
    (depth_world _ depth_lamp)
  change Vertical D (D*Fixed.velocity R) at k
  rwa [e,mul_div_cancel₀ _ q.ne'] at k

end Cheeger.Speed
