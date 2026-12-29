module

public import Proofs.Linear

@[expose] public noncomputable section

namespace Mnev.Geometry

variable {J : Type} [Fintype J] {L : ℝ} {a a' : J → Scale} {q : J → Quad} {i : J}

/-- Before any insertion its tilt can be made small enough. -/
lemma incline_small (L : ℝ) (q : J → Quad) (a : J → Scale) (i : J) :
    ∃ r, 0 < r ∧ incline L q a i r := by
  apply tiny (incline_cuts (unit_coeff L q a i))
  refine ⟨zero_lt_one,by simp,?_⟩
  intro s j _ t wt
  simpa using (px q a j t).mpr wt

def ValidTo (L : ℝ) (q : J → Quad) (a : J → Scale) (n : ℕ) :=
  ∀ i, height i < n → accepted L q a i

lemma elevation_small (hl : 0 ≤ L) (ok : ValidTo L q a (height i)) (r : ℝ) :
    ∃ z, 0 < z ∧ elevation L q a i r z := by
  apply tiny (elevation_cuts (unit_coeff L q a i) (r := fun _ => r) (.source trivial))
  intro s j hj t
  obtain ⟨pos,tilt⟩ := positive (ok j hj) t hl
  have eq : atR (q i) r 0 s = V := by simp [atR,V,dot]
  rw [eq]
  refine ⟨pos,?_,fun wt => (px _ _ _ _).mpr wt,?_⟩
  · simp only [V]; linarith
  intro k hk u
  refine ⟨fun wu => (angle _ _ _ _).mpr ((ok j hj).1.2.2 t k hk u wu),?_⟩
  intro h wt
  have e : (raw q a k u).x = 0 := (point_x _ _ _).mpr (not_not.mp h)
  simp only [det,V,e,zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one]
  exact mul_pos (positive (ok k (hk.trans hj)) u hl).1 ((px _ _ _ _).mpr wt)

lemma accept_change {r z : ℝ} (u : (a' i).ratio = r) (v : (a' i).a = z)
    (u' : incline L q a i r) (v' : elevation L q a i r z)
    (e : ∀ j, height j < height i → a' j = a j) : accepted L q a' i := by
  unfold accepted
  rw [u,v]
  refine ⟨⟨u'.1,u'.2.1,?_⟩,?_⟩
  · intro s j hj t wt
    simp only [raw,e j hj]
    exact u'.2.2 s j hj t wt
  intro s j hj t
  simp only [raw,e j hj]
  have h := v' s j hj t
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro k hk w
  rw [e k (hk.trans hj)]
  exact h.2.2.2 k hk w

lemma advance {r z : ℝ} (ok : ValidTo L q a (height i)) (rp : 0 < r) (zp : 0 < z)
    (u : incline L q a i r) (v : elevation L q a i r z) :
    ∃ b, ValidTo L q b (height i + 1) ∧ (b i).ratio = r ∧ (b i).a = z ∧
        ∀ j, height j < height i → b j = a j := by
  classical
  let c : Scale := ⟨z,r*z,mul_pos rp zp,by nlinarith [u.1]⟩
  let b := Function.update a i c
  have ratio : (b i).ratio = r := by simp [b,Scale.ratio,c,zp.ne']
  have ht : (b i).a = z := by simp [b,c]
  have old (j : J) (e : height j < height i) : b j = a j :=
    Function.update_of_ne (fun h => e.ne (congrArg height h)) _ _
  refine ⟨b,?_,ratio,ht,old⟩
  intro j hj
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with h|h
  · obtain rfl := height_inj h
    exact accept_change ratio ht u v old
  have g := ok j h
  exact accept_change (congrArg Scale.ratio (old j h)) (congrArg Scale.a (old j h))
    g.1 g.2 (fun t l => old t (l.trans h))

lemma complete {n : ℕ} (hl : 0 ≤ L) (ok : ValidTo L q a n) :
    ∃ b : J → Scale, (∀ j, accepted L q b j) ∧ ∀ j, height j < n → b j = a j := by
  have it (u : ℕ) : ∃ b : J → Scale, ValidTo L q b (n+u) ∧ ∀ j, height j < n → b j = a j := by
    induction u with
    | zero => exact ⟨a,ok,fun _ _ => rfl⟩
    | succ u ih =>
      obtain ⟨b,h,e⟩ := ih
      by_cases hm : n+u < Fintype.card J
      · let i := (Fintype.equivFin J).symm ⟨n+u,hm⟩
        have hi : height i = n+u := by simp [i,height]
        have hv : ValidTo L q b (height i) := hi.symm ▸ h
        obtain ⟨r,rp,hr⟩ := incline_small L q b i
        obtain ⟨z,zp,hz⟩ := elevation_small hl hv r
        obtain ⟨p,hp,_,_,old⟩ := advance hv rp zp hr hz
        rw [hi] at hp old
        exact ⟨p,hp,fun j e' => (old j (by omega)).trans (e j e')⟩
      exact ⟨b,fun j _ => h j (by have := height_lt j; omega),e⟩
  obtain ⟨b,h,e⟩ := it (Fintype.card J)
  exact ⟨b,fun j => h j (by have := height_lt j; omega),e⟩

lemma replace {r z : ℝ} (hl : 0 ≤ L) (ok : ∀ j, accepted L q a j) (rp : 0 < r) (zp : 0 < z)
    (u : incline L q a i r) (v : elevation L q a i r z) :
    ∃ b : J → Scale, (∀ j, accepted L q b j) ∧ (b i).ratio = r ∧ (b i).a = z ∧
        ∀ j, height j < height i → b j = a j := by
  obtain ⟨b,hb,hr,hz,old⟩ := advance (fun j _ => ok j) rp zp u v
  obtain ⟨b',hb',e⟩ := complete hl hb
  have p := e i (Nat.lt_succ_self _)
  exact ⟨b',hb',by rwa [p],by rwa [p],fun j l => (e j (by omega)).trans (old j l)⟩

end Mnev.Geometry
