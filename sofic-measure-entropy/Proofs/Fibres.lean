module

public import Proofs.Radical

@[expose] public noncomputable section

namespace SoficEntropy.System

open Classical Finset

variable {X Y B W : Type} [Fintype W]

variable (S : System X Y B W)

def recording (I : Finset Y) (J : Finset W) (b : Bits B) :
    S.solutions b →ₗ[F] Bits I × Bits J :=
  ((recordAt I).comp (S.Z.subtype.comp (S.first b))).prod
    ((recordAt J).comp ((LinearMap.snd F _ _).comp (S.solutions b).subtype))

def radical := (LinearMap.ker (S.slice S.star)).map S.Z.subtype

def works (I : Finset Y) (J : Finset W) :=
  Function.Bijective ((recordAt I).comp S.radical.subtype) ∧
  Function.Bijective ((recordAt J).comp S.vertical.subtype)

variable {S} {I : Finset Y} {J : Finset W}

lemma onto (h : S.works I J) (b : Bits B)
    (he : LinearMap.ker (S.slice S.star) ≤ LinearMap.ker (S.slice b)) :
    Function.Surjective (S.recording I J b) := by
  rintro ⟨a,c⟩
  obtain ⟨⟨y,hy⟩,ey⟩ := h.1.2 a
  obtain ⟨k,hk,rfl⟩ := hy
  have hm := he hk
  rw [← S.projection] at hm
  obtain ⟨⟨⟨y,z⟩,hz⟩,rfl⟩ := hm
  obtain ⟨⟨z',hz'⟩,ez⟩ := h.2.2 (c-recordAt J z)
  have he' : (y,z+z') ∈ S.solutions b := by
    rw [S.mem_solutions]
    change S.T b y.val = S.H.dualMap (pairing (z+z'))
    rw [map_add,map_add,show S.H.dualMap (pairing z') = 0 from LinearMap.mem_ker.mp hz',
      add_zero]
    exact (S.mem_solutions _ _).mp hz
  refine ⟨⟨_,he'⟩,Prod.ext ey ?_⟩
  change recordAt J (z+z') = c
  rw [map_add,show recordAt J z' = _ from ez,add_sub_cancel]

variable [Fintype Y]

lemma rank_recording (h : S.works I J) (b : Bits B)
    (he : LinearMap.ker (S.slice S.star) ≤ LinearMap.ker (S.slice b)) :
    Module.finrank F (LinearMap.ker (S.recording I J b)) =
    Module.finrank F (LinearMap.ker (S.slice b)) -
      Module.finrank F (LinearMap.ker (S.slice S.star)) := by
  have eq := LinearMap.finrank_range_add_finrank_ker (K:=F)
    (V:= ↥(S.solutions b)) (V₂:= Bits I × Bits J) (S.recording I J b)
  rw [LinearMap.range_eq_top.mpr (onto h b he),finrank_top,Module.finrank_prod,
    ← (LinearEquiv.ofBijective _ h.1).finrank_eq,← (LinearEquiv.ofBijective _ h.2).finrank_eq,
    radical,Submodule.finrank_map_subtype_eq,S.dimension] at eq
  omega

variable [Fintype X] {C Δ d : ℕ}

def completions (S : System X Y B W) (I : Finset Y) (J : Finset W) (b : Bits B)
    (a : Bits I × Bits J) := Nat.card {x : S.solutions b // S.recording I J b x = a}

/-- The completion count in §2, for every choice of recorded bits, at every coefficient
in either coset, on the very same pair of coordinate sets. -/
theorem counts (h : Bounds S C Δ d) :
    ∃ (I : Finset Y) (J : Finset W), ∀ b : S.V, ∀ a : Bits I × Bits J,
    S.completions I J b.val a = 2 ^ S.rank ∧ S.completions I J (S.star+b.val) a = 1 := by
  obtain ⟨I,hI⟩ := record_bijective S.radical
  obtain ⟨J,hJ⟩ := record_bijective S.vertical
  have hw : S.works I J := ⟨hI,hJ⟩
  refine ⟨I,J,fun b a => ?_⟩
  have eq : S.slice b.val = 0 := by simpa only [zero_add,slice_zero] using slice_add h 0 b
  have e : LinearMap.ker (S.slice S.star) ≤ LinearMap.ker (S.slice b.val) := by
    rw [eq,LinearMap.ker_zero]; exact le_top
  have e' : LinearMap.ker (S.slice S.star) ≤ LinearMap.ker (S.slice (S.star+b.val)) := by
    rw [slice_add h]
  have hr := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:= ↥S.Z)
    (V₂:= Module.Dual F (LinearMap.ker S.H)) (S.slice S.star)
  constructor
  · rw [completions,cardinal_fiber (M:= ↥(S.solutions b.val)) (N:=Bits I × Bits J)
      (S.recording I J b.val) (y:=a) (by exact onto hw _ e a),rank_recording hw _ e,eq,
      LinearMap.ker_zero,finrank_top,← hr,Nat.add_sub_cancel]
    rfl
  · rw [completions,cardinal_fiber (M:= ↥(S.solutions (S.star+b.val))) (N:=Bits I × Bits J)
      (S.recording I J (S.star+b.val)) (y:=a) (by exact onto hw _ e' a),rank_recording hw _ e',
      slice_add h,Nat.sub_self,pow_zero]

end SoficEntropy.System
