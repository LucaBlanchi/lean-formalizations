module

public import Matrices.PrescribedFlagSupport
public import Matrices.BlockTriangular
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace Matrices.Prescribed
open Module Polynomial Finset
noncomputable section
variable {n r : ℕ}

abbrev Active (w : Columns n r) :=
  {z : Fin r ×ₗ Fin n // 0 < w (ofLex z).1 (ofLex z).2}

abbrev countActive (w : Columns n r) := Fintype.card (Active w)

def activeIso (w : Columns n r) : Fin (countActive w) ≃o Active w :=
  Fintype.orderIsoFinOfCardEq _ rfl

def primary (w : Columns n r) (s : Fin (countActive w)) :=
  (ofLex (activeIso w s).val).1

def depth (w : Columns n r) (s : Fin (countActive w)) :=
  (ofLex (activeIso w s).val).2

def length (w : Columns n r) (s : Fin (countActive w)) := w (primary w s) (depth w s)

theorem length_pos (w : Columns n r) (s : Fin (countActive w)) : 0 < length w s :=
  (activeIso w s).property

theorem active_exists {w : Columns n r} {i : Fin r} {j : Fin n} (h : 0 < w i j) :
    ∃ s,primary w s = i ∧ depth w s = j := by
  obtain ⟨s,hs⟩ := (activeIso w).surjective ⟨toLex (i,j),h⟩
  exact ⟨s,by rw [primary,hs];rfl,by rw [depth,hs];rfl⟩

theorem active_lt (w : Columns n r) (s t : Fin (countActive w)) :
    s < t ↔ primary w s < primary w t ∨ primary w s = primary w t ∧ depth w s < depth w t := by
  rw [← (activeIso w).lt_iff_lt]
  exact Prod.Lex.lt_iff

namespace Factors
variable (F : Factors n r) (A : Mat n) {w : Columns n r}

def dims (w : Columns n r) (s : Fin (countActive w)) :=
  (F.p (primary w s)).natDegree * length w s

theorem dims_pos (w : Columns n r) (s : Fin (countActive w)) : 0 < F.dims w s :=
  Nat.mul_pos (F.irred _).natDegree_pos (length_pos _ _)

theorem depth_lt (ha : A.charpoly = F.poly) (hw : F.profile A = w) (s : Fin (countActive w)) :
    (depth w s).val < F.e (primary w s) := by
  by_contra! h
  obtain ⟨g,hg,h'⟩ := F.remove (primary w s)
  have he := (Matrix.charpoly_toLin' A).trans (ha.trans h')
  have hz : F.profile A (primary w s) (depth w s) = 0 := primaryColumn_vanish A.toLin' hg he h
  rw [hw] at hz
  exact (length_pos w s).ne' hz

theorem successive_depth (hw : F.profile A = w) {s t : Fin (countActive w)}
    (hst : t.val = s.val+1) (hi : primary w s = primary w t) :
    (depth w t).val = (depth w s).val+1 := by
  have hd : depth w s < depth w t := by
    have hh := (active_lt w s t).mp (by omega)
    exact (hh.resolve_left (by rw [hi];exact lt_irrefl _)).2
  by_contra hn
  let j : Fin n := ⟨(depth w s).val+1,by omega⟩
  have hj : j < depth w t := by change (depth w s).val+1 < _;omega
  have hm : w (primary w t) (depth w t) ≤ w (primary w t) j := by
    have hu : ∀ i j k,j ≤ k → w i k ≤ w i j := by
      rw [← hw];exact fun i j k h => primaryColumn_antitone _ _ h
    exact hu _ _ _ hj.le
  obtain ⟨u,hu,hu'⟩ := active_exists ((length_pos w t).trans_le hm)
  have hsu : s < u := (active_lt _ _ _).mpr (.inr ⟨hi.trans hu.symm,by rw [hu'];exact Nat.lt_succ_self _⟩)
  have hut : u < t := (active_lt _ _ _).mpr (.inr ⟨hu,hu'.symm ▸ hj⟩)
  omega

end Factors
end
end Matrices.Prescribed
