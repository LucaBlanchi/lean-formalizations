module

public import Proofs.TwistFinite
public import Proofs.TwistEnv
public import Proofs.TwistChase

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (ρ : Act G M) (m : ℕ)

lemma preserved : Preserved (envAct ρ m) (incl M m).range := by
  rintro a _ ⟨x,rfl⟩
  exact ⟨op ρ a x,rfl⟩

abbrev Coker (M : Type) [AddCommGroup M] (m : ℕ) := Env M m ⧸ (incl M m).range

abbrev cokAct := induced (envAct ρ m) (incl M m).range (preserved ρ m)

lemma cok_code [AddGroup.FG M] (hm : m ≠ 0) : Nonempty (Code (cokAct ρ m)) :=
  (env_code ρ m hm).some.quot _ QuotientAddGroup.mk_surjective (induced_inter _ _ _)

lemma induced_match {ρ : Act G M} {τ : Act D M} (S : AddSubgroup M)
    (h : Preserved ρ S) (k : Preserved τ S) {a : G} {b : D} (he : ρ a = τ b) :
    induced ρ S h a = induced τ S k b := by
  apply AddMonoidHom.ext
  intro x; obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  change QuotientAddGroup.mk (op ρ a y) = QuotientAddGroup.mk (op τ b y)
  unfold op; rw [he]

lemma env_match {ρ : Act G M} {τ : Act D M} {a : G} {b : D} (he : ρ a = τ b) :
    envAct ρ m a = envAct τ m b := by
  have hh : onMod ρ m a = onMod τ m b := induced_match _ _ _ he
  change (both (op ρ a)).prodMap (charsShift (op (onMod ρ m) a)) =
    (both (op τ b)).prodMap (charsShift (op (onMod τ m) b))
  unfold op; rw [he,hh]

lemma cok_match {ρ : Act G M} {τ : Act D M} {a : G} {b : D} (he : ρ a = τ b) :
    cokAct ρ m a = cokAct τ m b := induced_match _ _ _ (env_match m he)

lemma descend (hm : Separates M m) (ht : Triv q ρ)
    {R : Type} [Group R] {r : G →* R} {v : R →* E} (hv : Refines q r v)
    (hN : Ladder (envAct ρ m) 5 p q u) (hQ : Ladder (cokAct ρ m) 5 q r v) :
    ConeStep p r (u.comp v) ρ :=
  later_chase (fun a => env_eq ρ m (ht a)) (incl M m) (QuotientAddGroup.mk' (incl M m).range)
    (incl_inter ρ m) (induced_inter _ _ (preserved ρ m)) (incl_inj m hm) QuotientAddGroup.mk_surjective
    (fun _ => QuotientAddGroup.eq_zero_iff _) hv hN.cone hQ.cone

end ProfiniteFibres.Ordinary.Twisted
