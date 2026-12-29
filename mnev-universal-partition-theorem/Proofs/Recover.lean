module

public import Proofs.Normalize

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X]
variable {W : Program X J K} {x : X → ℝ} {a : J ⊕ K → Scale} {σ : K → Ordering}
variable {p : Lab X J K → H} {h : Run W x}

def row (p : Lab X J K → H) (i : J ⊕ K) (s : Side) := calibrated p (aux i s)

lemma Normal.base (n : Normal h a σ p) (j : J ⊕ K) (b : X) (s t : Side)
    (e : ¬Forbidden s t ∨ ∀ k, j ≠ testId J k ∨ b ≠ W.read k) :
    tri (P (coordinate p b)) (row p j s) (row p j t) =
      tri (P (x b)) ((h.blocks j).point (a j) s) ((h.blocks j).point (a j) t) := by
  rw [← n.bar]
  exact n.matchSigns.1 _ _ _ (ordinary_mixed W b j s t e)

lemma Normal.inf (n : Normal h a σ p) (j : J ⊕ K) (s t : Side) :
    tri I (row p j s) (row p j t) =
      tri I ((h.blocks j).point (a j) s) ((h.blocks j).point (a j) t) := by
  have hh := n.matchSigns.1 _ _ _ (ordinary_tip W (aux j s) (aux j t)).rot.rot
  rw [Signs,Signs,n.tip,(h.framed a).2.2] at hh
  exact hh

lemma Normal.axes (n : Normal h a σ p) (j : J ⊕ K) (s : Side) (e : s = A ∨ s = B) :
    (row p j s).x = 0 := by
  have hh : tri (row p j s) V I = tri ((h.blocks j).point (a j) s) V I := by
    have g := n.matchSigns.1 (aux j s) Mnev.pole Mnev.tip (ordinary_pole W _ _)
    rw [Signs,Signs,(h.framed a).2.1,(h.framed a).2.2] at g
    rw [n.pole,n.tip] at g
    exact g
  rw [x_sign,x_sign,(point_x _ _ _).mpr e,sgn_zero,zero_iff] at hh
  exact hh

lemma Normal.y' (n : Normal h a σ p) (j : J ⊕ K) (s : Side) : (row p j s).y = 1 :=
  n.y (some (j,s))

lemma Normal.up (n : Normal h a σ p) (j : J ⊕ K) (b : X) (s t : Side)
    (e : ¬Forbidden s t ∨ ∀ k, j ≠ testId J k ∨ b ≠ W.read k)
    (l : Up ((h.blocks j).point (a j) s) ((h.blocks j).point (a j) t) (x b)) :
    Up (row p j s) (row p j t) (coordinate p b) := by
  have f := n.base j b s t e
  have g := n.inf j s t
  rw [l.triI rfl rfl,tri,det_I (n.y' j s) (n.y' j t),neg_iff,sub_neg] at g
  rw [l.triP rfl rfl,sub_self,sgn_zero,tri,det_P (n.y' j s) (n.y' j t),zero_iff,sub_eq_zero] at f
  exact ⟨g,f⟩

lemma Normal.copy (n : Normal h a σ p) (j : J ⊕ K) (e : (h.blocks j).h = (h.blocks j).g) :
    (row p j D).x = (row p j C).x := by
  have f := n.inf j D C
  rw [tri,tri,det_I (n.y' j D) (n.y' j C),det_I rfl rfl,
    ((h.blocks j).span_equal (a j) e).1,sub_self,sgn_zero,zero_iff,sub_eq_zero] at f
  exact f

lemma Normal.links (n : Normal h a σ p) (i : J ⊕ K) (l r u : X)
    (el : (h.blocks i).x = x l) (er : (h.blocks i).g = x r - x l) (eu : (h.blocks i).u = x u) :
    let v := row p i
    let y := coordinate p
    0 < (v C).x ∧ (v C).z - (v A).z = y l * (v C).x ∧
    (v C).z - (v B).z = y r * (v C).x ∧ (v D).z - (v A).z = y u * (v D).x ∧
    (v B).x = 0 := by
  have ac := n.up i l A C (.inl (by simp [Forbidden])) (by rw [← el]; exact (h.blocks i).span_AC _)
  have bc := n.up i r B C (.inl (by simp [Forbidden])) (by
    convert (show Up _ _ ((h.blocks i).x + (h.blocks i).g) from (h.blocks i).span_BC (a i)) using 1
    rw [el,er,add_sub_cancel])
  have ad := n.up i u A D (.inl (by simp [Forbidden])) (by rw [← eu]; exact (h.blocks i).span_AD _)
  have a0 := n.axes i A (.inl rfl)
  have b0 := n.axes i B (.inr rfl)
  simp only [Up,a0,b0,sub_zero] at ac bc ad
  exact ⟨ac.1,ac.2,bc.2,ad.2,b0⟩

lemma Normal.evaluate (n : Normal h a σ p) (j : J) : (W.rule j).holds (coordinate p) := by
  let c := W.rule j
  let i : J ⊕ K := .inl j
  obtain ⟨cx,ac,bc,ad,b0⟩ := n.links i c.l c.r c.u rfl rfl rfl
  have bd := n.up i c.v B D (.inr (fun _ => Or.inl (by simp [i,testId]))) (by
    have e : x c.v = (h.blocks i).u + (h.blocks i).h := (add_sub_cancel _ _).symm
    rw [e]; exact (h.blocks i).span_BD _)
  simp only [Up,b0,sub_zero] at bd
  have g : (coordinate p c.r - coordinate p c.l) * (row p i C).x =
      (coordinate p c.v - coordinate p c.u) * (row p i D).x := by linarith
  have h₀ : c.holds x := h.follows j
  change c.holds _
  unfold Rule.holds at h₀ ⊢
  cases e : c.mode with
  | none =>
    rw [e] at h₀
    rw [n.copy i h₀] at g
    exact mul_right_cancel₀ cx.ne' g.symm
  | some t =>
    rw [e] at h₀
    have f : Up ((h.blocks i).point (a i) D) ((h.blocks i).point (a i) C) (x t) :=
      (h.blocks i).span_ratio (a i) (h.mono (c.small t e)) h₀
    have d := n.up i t D C (.inl (by simp [Forbidden])) f
    have g' : (coordinate p t - coordinate p c.l) * (row p i C).x =
        (coordinate p t - coordinate p c.u) * (row p i D).x := by linarith [d.2]
    apply mul_right_cancel₀ cx.ne'
    linear_combination (coordinate p c.v - coordinate p c.u) * g' -
      (coordinate p t - coordinate p c.u) * g

lemma Normal.read (n : Normal h a σ p) (k : K) :
    (W.test k).valid (coordinate p) ∧ (W.test k).output (coordinate p) = σ k := by
  let c := W.test k
  let i := testId J k
  obtain ⟨cx,ac,bc,ad,b0⟩ := n.links i c.l c.r c.u rfl rfl rfl
  have eq := n.copy i rfl
  rw [eq] at ad
  have bd : Up (row p i B) (row p i D) (c.v (coordinate p)) := by
    rw [Up,eq,b0,sub_zero,Probe.v]
    exact ⟨cx,by linarith⟩
  have value (t : X) : tri (P (coordinate p t)) (row p i D) (row p i B) =
      sgn (coordinate p t - c.v (coordinate p)) := by
    rw [rot,swap,← rot (P _),bd.triP (n.y' i B) (n.y' i D),← sgn_neg,neg_sub]
  have hw := n.base i c.w D B (.inr (by
    intro m
    by_cases q : k = m
    · subst m; exact .inr c.sw.ne'
    exact .inl (fun u => q (Sum.inr.inj u))))
  rw [value,read_sign] at hw
  change _ = sgn (x c.w - c.v x) at hw
  refine ⟨sub_pos.mp (pos_iff.mp (hw.trans (pos_iff.mpr (sub_pos.mpr (h.valid k))))),?_⟩
  change sgn (coordinate p c.s - c.v (coordinate p)) = _
  rw [← value,← n.bar]
  exact n.matchSigns.2 k

lemma Normal.execute (n : Normal h a σ p) :
    Run W (coordinate p) ∧ ∀ k, (W.test k).output (coordinate p) = σ k :=
  ⟨⟨n.mono,n.origin,n.evaluate,fun k => (n.read k).1⟩,fun k => (n.read k).2⟩

end Mnev
