module

public import Proofs.TwistPeriod
public import Proofs.TwistCokernel

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}
variable {β : B →* MulAut A} {V : Subgroup (Ext β)} {hV : Wide V N}
  {τ : Act V M} {p' : V →* D} {s' : V →* E}

def Agrees (ρ : Act U M) (hU : Wide U N) (τ : Act V M) (hV : Wide V N) (w : B) :=
  (∀ x, ∃ y, τ x = ρ y) ∧ τ (pulse hV w) = ρ (pulse hU w)

lemma Agrees.env (he : Agrees ρ hU τ hV w) (d : ℕ) :
    Agrees (envAct ρ d) hU (envAct τ d) hV w := by
  refine ⟨?_,env_match d he.2⟩
  intro x; obtain ⟨y,hy⟩ := he.1 x
  exact ⟨y,env_match d hy⟩

lemma Agrees.cok (he : Agrees ρ hU τ hV w) (d : ℕ) :
    Agrees (cokAct ρ d) hU (cokAct τ d) hV w := by
  refine ⟨?_,cok_match d he.2⟩
  intro x; obtain ⟨y,hy⟩ := he.1 x
  exact ⟨y,cok_match d hy⟩

lemma Kills.env (ht : Kills ρ N) (d : ℕ) : Kills (envAct ρ d) N :=
  fun a h => env_eq ρ d (ht a h)

lemma Kills.cok (ht : Kills ρ N) (d : ℕ) : Kills (cokAct ρ d) N :=
  fun a h => induced_eq _ _ _ (ht.env d a h)

lemma Batch.transport (hr : Batch ρ hU w m n) (he : Agrees ρ hU τ hV w) :
    Batch τ hV w m n := by
  obtain ⟨hd,k,hk,hw⟩ := hr
  refine ⟨hd,k,hk,?_⟩
  intro i hi; obtain ⟨r,hr⟩ := hw i hi
  refine ⟨⟨r.m,r.nz,r.b,?_,?_⟩,hr⟩
  · intro x; obtain ⟨y,hy⟩ := he.1 x
    unfold op; rw [hy]; exact r.inter y
  intro a; unfold op
  rw [map_pow,he.2,← map_pow]
  exact r.eq a

variable [IsMulTorsionFree A] [Solves M] (h : Localized j)
  (hw : ∀ b, Commute w b) (ha : ∀ a, β w a = a^2)
  (ht : Kills τ N) (he : Agrees ρ hU τ hV w)

include h hw ha ht he

lemma rung_at (hN : N ∣ m) (hr : Batch ρ hU w m n)
    (hp : Level V p' m) (hs : Level V s' n) (hu : Refines p' s' u) : Rung p' s' u τ := by
  obtain ⟨_,k,hk,hd⟩ := hr.transport he
  obtain ⟨hz,hz'⟩ := scalar_at hV hp hw ha hk
  let : CommGroup p'.ker := { (inferInstance : Group p'.ker) with
    mul_comm := fun a b => hp.inj (by rw [map_mul,map_mul,mul_comm]) }
  have hb : Power p'.ker M 4 := lattice_power h _ hp.inj
  let t : Scaling p' M := ⟨hp.1,pulse hV w ^ k,hz,2^(N*k),hz',fun i f hf => (hb _ f hf).1 _⟩
  apply criterion hu (ht.triv hp hN) t hb
  intro i hi
  obtain ⟨r,hr⟩ := hd i hi
  exact ⟨r,hp.rooting hs hu ((fibreMod_le hN).trans hV.1) r.nz hr⟩

lemma ladder_at (hN : N ∣ m) (hr : Plan ρ hU w k m n)
    (hp : Level V p' m) (hs : Level V s' n) (hu : Refines p' s' u) :
    Ladder τ k p' s' u := by
  induction k generalizing m D with
  | zero => exact hu
  | succ k ih =>
    obtain ⟨a,hr,hk⟩ := hr
    have hc := canonical V a
    obtain ⟨v,hv⟩ := hp.factor hc hr.1
    obtain ⟨t,ht'⟩ := hc.factor hs hk.dvd
    exact ⟨_,_,_,v,t,hu.unique (hv.comp ht'),rung_at h hw ha ht he hN hr hp hc hv,
      ih (hN.trans hr.1) hk hc ht'⟩

end ProfiniteFibres.Ordinary.Twisted
