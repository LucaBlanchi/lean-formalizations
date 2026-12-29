module

public import Proofs.MatrixOpen
public import Proofs.DensePair
public import Proofs.Universal
public import Proofs.ClearBank
public import Proofs.StarBetti

@[expose] public noncomputable section

namespace PadicBetti.Power

open Covers Affine Classical

variable {p : ℕ} [hp : Fact p.Prime]

def reduction (p m : ℕ) [Fact p.Prime] : Target p × Congruence.P p →* G p m × Congruence.R p m :=
  (Target.red m).prodMap (Congruence.red p m)

lemma reduction_surj (m : ℕ) : Function.Surjective (reduction p m) :=
  Function.Surjective.prodMap (Target.red_surjective _) (Congruence.raw p m).rangeRestrict_surjective

def filtration (p : ℕ) [hp : Fact p.Prime] (m : ℕ) := (reduction p m).ker

lemma filtration_iff (m : ℕ) (g : Target p × Congruence.P p) :
    g ∈ filtration p m ↔ g.1 ∈ Target.levels p m ∧ Congruence.proj p m g.2.val = 1 := by
  rw [filtration,Target.levels,MonoidHom.mem_ker,MonoidHom.mem_ker]
  change (Target.red m g.1,Congruence.red p m g.2) = (1,1) ↔ _
  rw [Prod.mk.injEq,Subtype.ext_iff]
  rfl

lemma fil_chain (p : ℕ) [hp : Fact p.Prime] : Chain (filtration p) := by
  refine ⟨?_,fun i => by unfold filtration; infer_instance,?_,?_⟩
  · intro i
    have H := ((Target.level_open (p:=p) i).preimage
      (continuous_fst (Y:=Congruence.P p))).inter
      ((Congruence.locally p i 1).preimage
        ((continuous_subtype_val (p:=fun x => x ∈ Congruence.closed p)).comp
          (continuous_snd (X:=Target p))))
    convert H using 1
    ext x; simp [filtration_iff]
  · intro m n e x hx
    rw [filtration_iff] at hx ⊢
    obtain ⟨A,hA⟩ := (Congruence.congruent _ _).mp hx.2
    exact ⟨Target.level_anti e hx.1,(Congruence.congruent _ _).mpr
      ⟨(p:ℤ_[p])^(n-m) • A,by rw [hA,smul_smul,← pow_add,Nat.add_sub_of_le e]⟩⟩
  · apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    have he (m : ℕ) := (filtration_iff m x).mp (Subgroup.mem_iInf.mp hx m)
    apply Prod.ext
    · have h : x.1 ∈ ⨅ m, Target.levels p m := Subgroup.mem_iInf.mpr fun m => (he m).1
      rwa [Target.level_inf,Subgroup.mem_bot] at h
    · apply Congruence.injective_levels
      intro m
      change _ = Congruence.red p m 1
      rw [map_one]
      exact Subtype.ext (he m).2

lemma power_card (m : ℕ) : ∃ n : ℕ, Nat.card (G p m × Congruence.R p m) = p^n := by
  obtain ⟨n,h⟩ := IsPGroup.iff_card.mp (Congruence.pgroup (p:=p) m)
  exact ⟨m+m+n,by rw [Nat.card_prod,h,Nat.card_eq_fintype_card,card_G,pow_add,pow_add]⟩

lemma prime_mark (m r : ℕ) (b w u v : ℤ_[p]) :
    Function.Surjective (FreeGroup.lift ((Target.red m) ∘ Covers.marking r b w u v)) := by
  intro g
  obtain ⟨i,j,e⟩ := Affine.generated g
  refine ⟨FreeGroup.of ((letters p false).vert)^i * FreeGroup.of ((letters p false).horiz)^j,?_⟩
  rw [map_mul,map_pow,map_pow,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
  simpa [letters,Target.red,Covers.marking,a,h] using e.symm


def Good (θ : Source (clean p) →* Congruence.P p) := Function.Injective θ ∧
  ∀ n i, Function.Surjective ((Congruence.red p n).comp (θ.comp (leaf (word (clean p)) i)))

lemma has_good (p : ℕ) [hp : Fact p.Prime] : ∃ θ : Source (clean p) →* Congruence.P p, Good θ :=
  Grid.supply p hp.out.pos (word (clean p)) (Congruence.densePair p) (Congruence.densePair_inj p)
    (Congruence.R p) (Congruence.red p) (Congruence.red_pair p) (Congruence.red_power p)

lemma has_row (p : ℕ) [hp : Fact p.Prime] : Nonempty (Row (clean p)) := by
  let i : Fin (p^4) := ⟨0,pow_pos hp.out.pos _⟩
  let e : Expr Unit (Tokens p) := Letters.diff (letters p false).horiz (.atom ())
  have he : e ∈ gateRows i := Set.mem_insert _ _
  let f := Expr.rename (Sigma.mk (.inl (.inl i) : Slot p) (β:=Trim p)) id e
  have hf : f ∈ clean p :=
    Set.mem_iUnion.mpr ⟨.inl (.inl i),e,he,rfl⟩
  exact ⟨⟨⟨f,hf⟩,low i⟩⟩

end PadicBetti.Power
