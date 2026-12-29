module

public import Proofs.Setup

@[expose] public noncomputable section

namespace SoficEntropy

open Classical Finset

variable {A X Y B W : Type}

lemma pairing_comm [Fintype A] (x y : Bits A) : pairing x y = pairing y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

def shape (i : A) : Bits A := fun j => if i = j then 1 else 0

lemma pairing_shape [Fintype A] (a : Bits A) (i : A) : pairing a (shape i) = a i := by
  simp [pairing,shape]

lemma pairing_inj [Fintype A] : Function.Injective (pairing (A:=A)) := by
  intro x y he
  funext i
  rw [← pairing_shape x i,he,pairing_shape]

lemma represent [Fintype A] (f : Form A) : ∃ t, pairing t = f := by
  refine ⟨fun i => f (shape i),?_⟩
  apply LinearMap.ext; intro x
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma weights [Fintype A] (I : Finset A) (v : Bits A) (h : reads I (pairing v)) :
    (nonzero v).card ≤ I.card := by
  apply Finset.card_le_card
  intro i hi
  by_contra he
  have hw : pairing v (shape i) = pairing v 0 := h _ _ (by
    intro j hj
    have hij : i ≠ j := by rintro rfl; contradiction
    simp [shape,hij])
  rw [pairing_shape,map_zero] at hw
  exact (mem_filter.mp hi).2 hw

/-- Dual distance gives equality of the two projections, so a coset
shift can be cancelled by adding one coboundary on the tested sites. -/
lemma erase {D Z : Submodule F (Bits A)} {d : ℕ} (h : dualDistance D Z d)
    {I : Finset A} (hi : I.card < d) {b : Bits A} (hb : b ∈ Z) :
    ∃ a : D, ∀ i ∈ I, a.val i = b i := by
  let L : Bits A →ₗ[F] Bits I := LinearMap.pi (fun i => LinearMap.proj i.val)
  suffices hh : L b ∈ D.map L by
    obtain ⟨a,ha,e⟩ := hh
    exact ⟨⟨a,ha⟩,fun i hi => congrFun e ⟨i,hi⟩⟩
  by_contra hn
  obtain ⟨g,hg,h1⟩ := LinearMap.exists_extend_of_notMem (0 : ↥(D.map L) →ₗ[F] F) hn (1 : F)
  have hv : reads I (g.comp L) := by
    intro x y he
    exact congrArg g (funext fun i : I => he _ i.property)
  have he : g (L b) = 0 := h I hi _ hv (fun x hx =>
    DFunLike.congr_fun hg (⟨L x, x,hx,rfl⟩ : D.map L)) _ hb
  exact one_ne_zero (h1.symm.trans he)

namespace System

variable (S : System X Y B W) [Fintype W]

def probe (u : Form Y) (v : Form W) : S.Z × Bits W →ₗ[F] F :=
  u.comp (S.Z.subtype.comp (LinearMap.fst F _ _)) -
    v.comp (LinearMap.snd F _ _)

def kills (b : Bits B) (u : Form Y) (v : Form W) : Prop :=
  ∀ a ∈ S.solutions b, S.probe u v a = 0

variable [Fintype X]

lemma kills_iff (b : Bits B) (u : Form Y) (v : Bits W) :
    S.kills b u (pairing v) ↔
      ∃ x, S.H x = v ∧ ∀ y ∈ S.Z, u y = S.T b y x := by
  constructor
  · intro h
    have hm : S.probe u (pairing v) ∈ (S.check b).dualMap.range := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker (S.check b),Submodule.mem_dualAnnihilator]
      exact h
    obtain ⟨l,hl⟩ := hm
    obtain ⟨x,rfl⟩ := (Module.evalEquiv F (Bits X)).surjective l
    have e (y : S.Z) (z : Bits W) :
        S.T b y.val x - pairing z (S.H x) = u y.val - pairing v z :=
      DFunLike.congr_fun hl (y,z)
    refine ⟨x,pairing_inj ?_,?_⟩
    · apply LinearMap.ext; intro z
      simpa only [ZeroMemClass.coe_zero,map_zero,LinearMap.zero_apply,zero_sub,neg_inj,
        pairing_comm z] using e 0 z
    · intro y hy
      simpa using (e ⟨y,hy⟩ 0).symm
  · rintro ⟨x,rfl,he⟩ a ha
    change u a.1.val - pairing (S.H x) a.2 = 0
    rw [sub_eq_zero,he _ a.1.property,(S.mem_solutions b a).mp ha,
      LinearMap.dualMap_apply,pairing_comm]

end System

end SoficEntropy
