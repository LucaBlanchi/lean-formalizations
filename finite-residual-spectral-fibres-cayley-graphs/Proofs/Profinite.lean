module
public import Proofs.Completions

@[expose] public section
noncomputable section
namespace FiniteResidual
open Filter Topology CategoryTheory ProfiniteGrp.ProfiniteCompletion

def extend (r s : Bits) : Model r →* Hat s := QuotientGroup.lift (kernel r) (limit r s) (kills r s)

def isoMap (r s : Bits) : Hat r →ₜ* Hat s :=
  (lift (G := GrpCat.of (Model r)) (P := Hat s) (GrpCat.ofHom (extend r s))).hom

theorem on_words (r s : Bits) (w : P) : isoMap r s (incl r w) = limit r s w :=
  ConcreteCategory.congr_hom (lift_eta (G := GrpCat.of (Model r)) (P := Hat s)
    (GrpCat.ofHom (extend r s))) (q r w)

theorem fixes (r s : Bits) : isoMap r s (incl r Y) = incl s Y := by
  rw [on_words]
  apply tendsto_nhds_unique (limitHom_spec (sequence r s) Y)
  simp [sequence]

theorem limitX (r s : Bits) :
    Tendsto (fun n => incl s X * (incl s Y)^(exponent r s n)) U (𝓝 (isoMap r s (incl r X))) := by
  rw [on_words]
  simpa only [limit,sequence,MonoidHom.comp_apply,shearX,map_mul,map_zpow] using
    limitHom_spec (sequence r s) X

theorem cancel (r s : Bits) : isoMap s r (isoMap r s (incl r X)) = incl r X := by
  have ha : Tendsto (fun n => isoMap s r (incl s X * (incl s Y)^(exponent r s n))) U
      (𝓝 (isoMap s r (isoMap r s (incl r X)))) :=
    ((isoMap s r).continuous.continuousAt.tendsto.comp (limitX r s))
  simp only [map_mul,map_zpow,fixes] at ha
  have hb : Tendsto (fun n => (incl r Y)^(exponent s r n)) U (𝓝 ((incl r X)⁻¹ * isoMap s r (incl s X))) := by
    simpa only [inv_mul_cancel_left] using (tendsto_const_nhds (x := (incl r X)⁻¹)).mul (limitX s r)
  have hc := ha.mul hb
  have e (n : ℕ) : exponent s r n = - exponent r s n := by simp [exponent]
  simp only [e,zpow_neg,mul_inv_cancel_right] at hc
  have he := tendsto_nhds_unique hc tendsto_const_nhds
  apply mul_right_cancel (b := (incl r X)⁻¹ * isoMap s r (incl s X))
  rw [he,mul_inv_cancel_left]

theorem inverse (r s : Bits) : Function.LeftInverse (isoMap s r) (isoMap r s) := by
  have eq : (((isoMap s r).toMonoidHom.comp (isoMap r s).toMonoidHom).comp (incl r)) = incl r := by
    ext b
    cases b
    · exact cancel r s
    exact (congrArg (isoMap s r) (fixes r s)).trans (fixes s r)
  have dense : DenseRange (incl r) := by
    intro x
    have e : Set.range (incl r) = Set.range (etaFn (GrpCat.of (Model r))) := by
      ext z
      constructor
      · rintro ⟨w,rfl⟩; exact ⟨q r w,rfl⟩
      rintro ⟨g,rfl⟩
      obtain ⟨w,rfl⟩ := onto r g
      exact ⟨w,rfl⟩
    rw [e]; exact denseRange _ _
  have hx : (fun x => isoMap s r (isoMap r s x)) = id := by
    apply dense.equalizer ((isoMap s r).continuous.comp (isoMap r s).continuous) continuous_id
    funext w
    exact DFunLike.congr_fun eq w
  exact fun z => congrFun hx z

theorem common (r s : Bits) : Nonempty (Hat r ≃ₜ* Hat s) :=
  ⟨⟨⟨⟨isoMap r s,isoMap s r,inverse r s,inverse s r⟩,map_mul (isoMap r s)⟩,
    (isoMap r s).continuous,(isoMap s r).continuous⟩⟩
end FiniteResidual
