module
public import Proofs.Chains
public import Proofs.Extension

@[expose] public section
noncomputable section
namespace DiagonalAmalgam
variable {G H B K : Type*} [Group G] [Group H] [Group B] [Group K]

/-- Adjustment formula in the direction needed for a two-vertex amalgam.
The boundary costs use the dual normalization (twice scl at defect one). -/
def Adjustment (l : B →* G) (r : B →* H) (i : G →* K) (j : H →* K) :=
  ∀ (x : Chain G) (y : Chain H) (b : ℝ),
    Cost 1 (push i x + push j y) b → ∀ ε : ℝ, 0 < ε →
    ∃ (z : Chain B) (a c : ℝ), Cost 1 (x + push l z) a ∧
      Cost 1 (y - push r z) c ∧ a + c ≤ b + ε

def Gluing (l : B →* G) (r : B →* H) (i : G →* K) (j : H →* K) :=
  ∀ d : ℝ, 0 ≤ d → ∀ (p : Dual G) (q : Dual H), QM d p → QM d q →
    p.comp (push l) = q.comp (push r) →
    ∃ u : Dual K, QM d u ∧ u.comp (push i) = p ∧ u.comp (push j) = q

theorem glue_one {l : B →* G} {r : B →* H} {i : G →* K} {j : H →* K}
    (h : Adjustment l r i j) (p : Dual G) (q : Dual H) (hp : QM 1 p) (hq : QM 1 q)
    (he : p.comp (push l) = q.comp (push r)) :
    ∃ u : Dual K, QM 1 u ∧ u.comp (push i) = p ∧ u.comp (push j) = q := by
  have hd : (0 : ℝ) ≤ 1 := zero_le_one
  let S := {u : Dual K | QM 1 u}
  have ne : S.Nonempty := ⟨0,QM.zero hd⟩
  have dom (z : Chain G × Chain H) (b : ℝ)
      (hz : Cost 1 (push i z.1 + push j z.2) b) : |p z.1 + q z.2| ≤ b := by
    by_contra! hlt
    obtain ⟨t,a,c,ha,hc,hle⟩ :=
      h _ _ b hz ((|p z.1 + q z.2| - b)/2) (by linarith)
    have ht : p (push l t) = q (push r t) := DFunLike.congr_fun he t
    have heq : p z.1 + q z.2 = p (z.1 + push l t) + q (z.2 - push r t) := by
      rw [map_add,map_sub,ht]; abel
    have bound : |p z.1 + q z.2| ≤ a+c := by
      rw [heq]
      exact (abs_add_le _ _).trans (add_le_add (ha p hp) (hc q hq))
    linarith
  obtain ⟨u,hu,ub⟩ := extend ne ((push i).coprod (push j)) (p.coprod q) dom
  refine ⟨u,QM.accepts ub,?_,?_⟩
  · exact LinearMap.ext (fun x => by simpa using hu (x,0))
  · exact LinearMap.ext (fun y => by simpa using hu (0,y))

theorem Preserves.bound {i : G →* H} (hi : Preserves i)
    {d : ℝ} (hd : 0 ≤ d) (x : Chain G) (b : ℝ) :
    Cost d (push i x) b ↔ Cost d x b := by
  constructor
  · intro h q hq
    obtain ⟨p,hp,rfl⟩ := hi d hd q hq
    exact h p hp
  · exact fun h p hp => h _ (hp.pull i)

theorem Preserves.comp {i : G →* H} {j : H →* K} (hj : Preserves j) (hi : Preserves i) :
    Preserves (j.comp i) := by
  intro d hd q hq
  obtain ⟨p,hp,rfl⟩ := hi d hd q hq
  obtain ⟨u,hu,rfl⟩ := hj d hd p hp
  exact ⟨u,hu,by rw [push_comp]; rfl⟩

end DiagonalAmalgam
