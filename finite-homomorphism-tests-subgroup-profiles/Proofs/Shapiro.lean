module

public import Proofs.Double

@[expose] public noncomputable section

namespace TwoProfiles.Tests.Act
open Classical Finset
variable {Q T G : Type} [Group Q] [Group T] [Group G]
namespace Orbit
variable (P : Subgroup Q) (A : Act P) (r : T →* Q)

variable [Finite Q]

abbrev Z := (coinduce P A).crossed r

def atQ (x : Z P A r) (s : T) (q : Q) : A := (x.val s).val q

lemma chain (x : Z P A r) (s t : T) (q : Q) :
    atQ P A r x (s*t) q = atQ P A r x s q * atQ P A r x t (q*r s) :=
  congrFun (congrArg (fun z : coSpace P A => z.val) (x.property s t)) q

lemma cov (x : Z P A r) (s : T) (q : Q) (p : P) :
    atQ P A r x s (p.val*q) = A.ρ p (atQ P A r x s q) := (x.val s).property p q

def evaluateAll (x : Z P A r) : Bundle P A r :=
  fun i => ⟨fun s => atQ P A r x s i.out,fun u t => by
    dsimp only
    rw [chain,move P r i u,cov]⟩

lemma inject : Function.Injective (evaluateAll P A r) := by
  intro x y he
  have eq (s : T) (i : I P r) : atQ P A r x s i.out = atQ P A r y s i.out :=
    congrArg (fun w : Bundle P A r => (w i).val s) he
  apply Subtype.ext
  funext s
  apply Subtype.ext
  funext q
  obtain ⟨i,p,t,rfl⟩ := exists_decomp P r q
  change atQ P A r x _ _ = atQ P A r y _ _
  rw [mul_assoc,cov,cov]
  apply congrArg
  have h := eq (t*s) i
  rw [chain,chain,eq t i] at h
  exact mul_left_cancel h

lemma surj : Function.Surjective (evaluateAll P A r) := by
  intro w
  choose v hv using has_wire P A r w
  let f (s : T) : coSpace P A := ⟨fun q => v q s,fun g q => by
    dsimp only
    obtain ⟨i,p,t,rfl⟩ := exists_decomp P r q
    rw [hv _ _ i (g*p) t (by simp [mul_assoc]),hv _ _ i p t rfl,wire,wire,A.mul_apply]⟩
  have hf : ∀ s t : T, f (s*t) = (show coinduce P A from f s) * (coinduce P A).ρ (r s) (f t) := by
    intro s t
    apply Subtype.ext
    funext q
    change v q (s*t) = v q s * v (q*r s) t
    obtain ⟨i,p,u,rfl⟩ := exists_decomp P r q
    rw [hv _ _ i p u rfl,hv _ _ i p u rfl,hv _ _ i p (u*s) (by rw [map_mul,mul_assoc])]
    unfold wire
    rw [← map_mul,mul_assoc, mul_assoc, mul_inv_cancel_left]
  refine ⟨⟨f,hf⟩,funext fun i => Subtype.ext (funext fun t => ?_)⟩
  change v i.out t = (w i).val t
  rw [hv _ _ i 1 1 (by simp),wire,one_apply,section_one,inv_one,one_mul,one_mul]

lemma co_left [Finite T] [Fintype (I P r)] :
    (coinduce P A).left r =
      ∏ i : I P r, A.left (k P r i) * Nat.card A ^ Nat.card (Rest (U P r i)) := by
  rw [left,Nat.card_congr (Equiv.ofBijective _ ⟨inject P A r,surj P A r⟩),Bundle,Nat.card_pi]
  exact prod_congr rfl fun _ _ => section_count _ _ _

lemma co_left_eq [Finite T] (B : Act P)
    (hc : Nat.card A = Nat.card B)
    (h : ∀ (U : Subgroup T) (e : U →* P), A.left e = B.left e) :
    (coinduce P A).left r = (coinduce P B).left r := by
  let _ := Fintype.ofFinite (I P r)
  rw [co_left,co_left,hc]
  exact prod_congr rfl fun i _ => by rw [h]

end Orbit

end TwoProfiles.Tests.Act
