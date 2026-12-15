module

public import Matrices.AdelicAdditiveTruncatedMean

@[expose] public section

namespace Matrices.Prescribed
open NumberField MeasureTheory Matrix
open scoped ENNReal
noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n h : ℕ} {m : Fin (n+h+2) → ℕ}
local notation "A" => AdeleRing (𝓞 K) K
local notation "U" => blockUnipotent m A
local notation "φ" => algebraMap K A

local notation "a" => upperLayerL (n:=n) (h:=h) m
local notation "b" => upperLayerR (n:=n) (h:=h) m

theorem window_pair (i j : Fin (n+h+2)) (hij : j.val-i.val=h+2) :
    ∃ k : Fin n, windowL h k.castSucc=i ∧ windowR h k.succ=j := by
  refine ⟨⟨i.val,by omega⟩,rfl,Fin.ext ?_⟩
  simp only [windowR,Fin.val_succ]
  omega

variable {Z : BlockFamily m K}

def removeLastLayer (z : Truncated Z (h+2+1)) : Truncated Z (h+2) := by
  refine ⟨truncateLayers (h+2) z.val,?_,?_,?_,?_⟩
  · intro i j h
    simp [truncateLayers,z.property.1 _ _ h]
  · intro i
    rw [truncateLayers,ite_eq_left (by omega),z.property.2.1]
  · intro i j hij
    simp only [truncateLayers,ite_eq_left (show j.val-i.val < h+2 by omega),
      Nat.sub_self,ite_eq_left (show 0<h+2 by omega)]
    exact z.property.2.2.1 _ _ hij
  · exact fun _ _ h => ite_eq_right h.not_gt

def lastLayer (z : Truncated Z (h+2+1)) : OffsetLayer a b K :=
  fun i => z.val (windowL h i.castSucc) (windowR h i.succ)

omit [NumberField K] in
theorem removeLastLayer_bijective (Z : BlockFamily m K) :
    Function.Bijective (fun z : Truncated Z (h+2+1) =>
      (removeLastLayer z, lastLayer (n:=n) (h:=h) z)) := by
  constructor
  · intro x y he
    have h₁ := congrArg (fun z => z.1.val) he
    have h₂ := congrArg Prod.snd he
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy (j.val-i.val) (h+2) with hlt | heq | hgt
    · have hxy := congrFun (congrFun h₁ i) j
      change truncateLayers _ x.val i j = truncateLayers _ y.val i j at hxy
      simpa only [truncateLayers,ite_eq_left hlt] using hxy
    · obtain ⟨k,rfl,rfl⟩ := window_pair i j heq
      exact congrFun h₂ k
    · rw [x.property.2.2.2 _ _ hgt,y.property.2.2.2 _ _ hgt]
  · rintro ⟨z,t⟩
    have H (i j : Fin (n+h+2)) :
        ∃ W : Matrix (Fin (m i)) (Fin (m j)) K,
          (j.val-i.val ≠ h+2 → W = z.val i j) ∧
          ∀ k : Fin n, windowL h k.castSucc = i → windowR h k.succ = j → HEq W (t k) := by
      by_cases he : j.val-i.val = h+2
      · obtain ⟨k,rfl,rfl⟩ := window_pair i j he
        refine ⟨t k,fun h => False.elim (h he),?_⟩
        intro l hl _
        have : l = k := Fin.ext (congrArg (fun z : Fin (n+h+2) => z.val) hl)
        subst l
        rfl
      refine ⟨z.val i j,fun _ => rfl,?_⟩
      intro k hi hj
      subst i j
      simp [windowL,windowR] at he
      omega
    choose N hN using H
    have ha (i : Fin (n+h+2)) : N i i = z.val i i := (hN i i).1 (by omega)
    have hz : N ∈ {M : BlockFamily m K | (∀ i j, j < i → M i j = 0) ∧ (∀ i, M i i = Z i i) ∧
        (∀ i j : Fin (n+h+2), j.val=i.val+1 →
          ∃ P : Matrix (Fin (m i)) (Fin (m j)) K, M i j = Z i j + P * M j j - M i i * P) ∧
        (∀ i j : Fin (n+h+2), h+2+1 ≤ j.val-i.val → M i j = 0)} := by
      refine ⟨fun i j hlt => ((hN i j).1 (by omega)).trans (z.property.1 _ _ hlt),
        fun i => (ha i).trans (z.property.2.1 _),?_,?_⟩
      · intro i j hij
        rw [(hN i j).1 (by omega),ha,ha]
        exact z.property.2.2.1 _ _ hij
      · intro i j hij
        rw [(hN i j).1 (by omega),z.property.2.2.2 _ _ (by omega)]
    refine ⟨⟨N,hz⟩,Prod.ext (Subtype.ext ?_) ?_⟩
    · funext i j
      change truncateLayers _ N i j = z.val i j
      unfold truncateLayers
      split
      · exact (hN i j).1 (by omega)
      · exact (z.property.2.2.2 _ _ (by omega)).symm
    · funext i
      exact eq_of_heq ((hN _ _).2 i rfl rfl)

end
end Matrices.Prescribed
