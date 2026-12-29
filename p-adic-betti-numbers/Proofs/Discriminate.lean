module

public import Proofs.Star

@[expose] public noncomputable section

namespace PadicBetti.Power.Star

open Filter

variable {I A B G : Type} [Group B] [Group G] [DecidableEq A] (S : Star I A B G)
  (d : ℕ → G →* FreeGroup A)
  (dh : ∀ n a, d n (S.hub a) = a)
  (dl : ∀ n i b, d n (S.leaf i b) = S.P.W i ^ n * (S.branch i b * (S.P.W i ^ n)⁻¹))

include dh dl

omit dh in
lemma leaf_hit {i : I} {x : G} {b : B}
    (h : S.P.Hit (i,false) (fun n => (S.P.W i ^ n)⁻¹ * d n x)) (hb : Off S.V b) :
    S.P.Hit (i,true) (fun n => d n (S.leaf i b * x)) := by
  simp only [map_mul, dl, mul_assoc]
  apply S.P.pair h
  intro t he
  apply hb t
  apply S.mono i
  rw [map_zpow,S.edge,he]

lemma tail_hit {i : I} {x : G} (h : S.Tail i x) :
    S.P.Hit (i,false) (fun n => (S.P.W i ^ n)⁻¹ * d n x) := by
  induction h with
  | last i a =>
    simp only [dh,← inv_pow,Pattern.W,← S.P.inverse]
    exact S.P.starts (i,false) a
  | step i j a b x ha hb hx ih =>
    have hh := S.leaf_hit d dl ih hb
    simp only [map_mul,dh]
    simpa only [map_mul] using S.P.pair' hh ha

lemma survives (hg : S.generated) {x : G} (hx : x ≠ 1) : ∀ᶠ n in atTop, d n x ≠ 1 := by
  rcases S.shape hg x with ⟨a,rfl⟩|⟨a,i,b,t,rfl,hb,ht⟩
  · exact Eventually.of_forall fun n h => hx (by rw [← dh n a,h,map_one])
  · have hh := S.leaf_hit d dl (S.tail_hit d dh dl ht) hb
    simpa only [map_mul,dh] using S.P.diverges hh a

end PadicBetti.Power.Star
