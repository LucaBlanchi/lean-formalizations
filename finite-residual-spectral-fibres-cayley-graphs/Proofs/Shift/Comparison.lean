module
public import Proofs.Shift.Rigidity

@[expose] public noncomputable section
namespace FiniteResidual.Shift
open scoped commutatorElement
open FreeGroup (of lift lift_apply_of)
open Finset Function Area Filter

variable {f g : Colour} {n k : ℕ} {u : Bits}
lemma strip_kill {H : Type} [Group H] (m : P →* H) (h : ∀ x : P, m (x^k) = 1)
    (v w : Plane) : m (strip v (k • w)) = 1 := by
  have he (x : P) (a b : ℤ) : m (x^(a + k • b)) = m (x^a) := by
    rw [zpow_add,nsmul_eq_mul,zpow_mul,zpow_natCast,map_mul,map_zpow m (x^k),h,one_zpow,mul_one]
  have hp : m (pick (v+k • w)) = m (pick v) := by
    simp only [pick,map_mul,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,he]
  simp only [strip,row,cj,map_mul,map_inv,hp,mul_inv_cancel]

variable {H T : Type} [CommGroup H] [CommGroup T]

def observe (L : Subgroup (J f n × H)) {W : Type} [Group W] (e : W ≃* L)
    (h : L.normalCore.index ∣ k) : View f n k W := by
  let i : P →* J f n × H := (qmap f n).prod 1
  let m := (QuotientGroup.mk' L.normalCore).comp i
  have hk (x : P) : m (x^k) = 1 := by
    rw [MonoidHom.comp_apply,map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    obtain ⟨d,rfl⟩ := h
    rw [pow_mul]
    exact L.normalCore.pow_mem (L.normalCore.pow_index_mem _) _
  let M := L.subtype.comp e.toMonoidHom
  have lift (x : P) (h : m x = 1) :
      ∃ w, ((MonoidHom.fst _ _).comp M) w = qmap f n x := by
    have hh : i x ∈ L := L.normalCore_le ((QuotientGroup.eq_one_iff _).mp h)
    obtain ⟨w,hw⟩ := e.surjective (⟨i x,hh⟩ : L)
    exact ⟨w,congrArg (fun y : L => y.val.1) hw⟩
  refine ⟨(MonoidHom.fst _ _).comp M,?_,fun x => lift _ (hk x),
    fun v w => lift _ (strip_kill m hk v w)⟩
  intro w hw he
  apply (L.subtype_injective.comp e.injective)
  change M w = M 1
  rw [map_one]
  exact Prod.ext he (Abelianization.commutator_subset_ker ((MonoidHom.snd _ _).comp M) hw)

theorem compare (hn : 2 ∣ n) (hu : Rich u) (hf : Tail f u) (hg : Tail g u)
    (hr : Related (J f n × H) (J g n × T)) :
    ∃ L : Plane ≃+ Plane, ∀ v, bit f v = bit g (L v) := by
  obtain ⟨A,B,hA,hB,⟨e⟩⟩ := hr
  have hp (G : Type) [Group G] (W : Subgroup G) [W.FiniteIndex] :
      0 < W.normalCore.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  exact View.rigid_view (observe A (MulEquiv.refl _) (dvd_mul_right _ _))
    (observe B e (dvd_mul_left _ _)) (Nat.mul_pos (hp _ A) (hp _ B)) hn hu hf hg

end FiniteResidual.Shift
