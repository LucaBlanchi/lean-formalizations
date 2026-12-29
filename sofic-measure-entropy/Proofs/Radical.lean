module

public import Proofs.Record

@[expose] public noncomputable section

namespace SoficEntropy.System

open Classical Finset

variable {X Y B W : Type} [Fintype W]

variable (S : System X Y B W)

def slice (b : Bits B) : S.Z →ₗ[F] Module.Dual F (LinearMap.ker S.H) :=
  (LinearMap.ker S.H).subtype.dualMap.comp ((S.T b).comp S.Z.subtype)

def rank := Module.finrank F (LinearMap.range (S.slice S.star))

def vertical := LinearMap.ker (S.H.dualMap.comp pairing)

def first (b : Bits B) : S.solutions b →ₗ[F] S.Z :=
  (LinearMap.fst F _ _).comp (S.solutions b).subtype

lemma projection (b : Bits B) :
    LinearMap.range (S.first b) = LinearMap.ker (S.slice b) := by
  ext1 y
  constructor
  · rintro ⟨⟨⟨y,z⟩,h⟩,rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro x
    change S.T b y.val x.val = 0
    rw [(S.mem_solutions b _).mp h,LinearMap.dualMap_apply,
        LinearMap.mem_ker.mp x.property,map_zero]
  · intro h
    have hm : S.T b y.val ∈ S.H.dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker S.H,Submodule.mem_dualAnnihilator]
      exact fun x hx => DFunLike.congr_fun (LinearMap.mem_ker.mp h) (⟨x,hx⟩ : LinearMap.ker S.H)
    obtain ⟨l,hl⟩ := hm
    obtain ⟨z,rfl⟩ := represent l
    exact ⟨⟨(y,z),(S.mem_solutions b _).mpr hl.symm⟩,rfl⟩

lemma kernel (b : Bits B) :
    Module.finrank F (LinearMap.ker (S.first b)) = Module.finrank F S.vertical := by
  let f : S.vertical →ₗ[F] LinearMap.ker (S.first b) :=
    { toFun := fun z => ⟨⟨(0,z.val),(S.mem_solutions b _).mpr (by
        change S.T b 0 = _
        rw [map_zero]; exact (LinearMap.mem_ker.mp z.property).symm)⟩,rfl⟩
      map_add' := by intros; apply Subtype.ext; apply Subtype.ext; exact Prod.ext (zero_add _).symm rfl
      map_smul' := by intros; apply Subtype.ext; apply Subtype.ext; exact Prod.ext (smul_zero _).symm rfl }
  have hf : Function.Bijective f := by
    refine ⟨fun z w h => Subtype.ext (congrArg (fun t => t.val.val.2) h),?_⟩
    rintro ⟨⟨⟨y,z⟩,h⟩,he⟩
    have hy : y = 0 := LinearMap.mem_ker.mp he
    subst y
    have hz : z ∈ S.vertical := by
      rw [vertical,LinearMap.mem_ker]
      change S.H.dualMap (pairing z) = 0
      rw [← (show S.T b 0 = S.H.dualMap (pairing z) from (S.mem_solutions _ _).mp h),map_zero]
    exact ⟨⟨z,hz⟩,rfl⟩
  exact (LinearEquiv.ofBijective f hf).finrank_eq.symm

variable [Fintype Y]

lemma dimension (b : Bits B) :
    Module.finrank F (S.solutions b) =
    Module.finrank F (LinearMap.ker (S.slice b)) + Module.finrank F S.vertical := by
  have he := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:= ↥(S.solutions b)) (V₂:= ↥S.Z) (S.first b)
  rw [S.projection,S.kernel] at he
  exact he.symm

variable {S} [Fintype X] {C Δ d : ℕ}

omit [Fintype Y] in
lemma slice_add (h : Bounds S C Δ d) (a : Bits B) (b : S.V) : S.slice (a+b.val) = S.slice a := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change S.T (a+b.val) y.val x.val = S.T a y.val x.val
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,
      h.descend₃ _ b.property _ y.property _ (LinearMap.mem_ker.mp x.property),add_zero]

omit [Fintype W] [Fintype Y] [Fintype X] in
lemma slice_zero (S : System X Y B W) : S.slice 0 = 0 := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  change S.T 0 y.val x.val = 0
  rw [map_zero,LinearMap.zero_apply,LinearMap.zero_apply]

end SoficEntropy.System
