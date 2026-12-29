module

public import Proofs.Extend

@[expose] public noncomputable section

namespace Mnev.Geometry

variable {T J : Type} [Fintype J] {L : T → ℝ} {q : T → J → Quad}

structure State (L : T → ℝ) (q : T → J → Quad) where
  base : T
  param : J → Scale
  ok : ∀ i, accepted (L base) (q base) param i

namespace State

def clock (p : J × Bool) : ℕ := 2 * height p.1 + (if p.2 then 1 else 0)
def tick (p : J × Bool) (s : State L q) : ℝ :=
  if p.2 then (s.param p.1).a else (s.param p.1).ratio

def full (B : Seed T) : Seed (State L q) :=
  collect (pull State.base B) tick

lemma onto (hl : ∀ t, 0 ≤ L t) : Function.Surjective (base (L := L) (q := q)) := by
  intro t
  let c : J → Scale := fun _ => ⟨2,1,by norm_num,by norm_num⟩
  obtain ⟨b,hb,_⟩ := complete (hl t) (show ValidTo (L t) (q t) c 0 from fun _ h => (Nat.not_lt_zero _ h).elim)
  exact ⟨⟨t,b,hb⟩,rfl⟩

lemma clock_inj : Function.Injective (clock (J := J)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have same : height i = height j ∧ u = v := by
    cases u <;> cases v <;> simp [clock] at h ⊢ <;> omega
  rw [height_inj same.1,same.2]

lemma rat_point {q' : T → Quad} {a : T → Scale} {B : Seed T}
    (ratio : Rat B (fun s => (a s).ratio))
    (anchor : Rat B (fun s => (a s).a))
    (t : Side) (x : Rat B (fun s => (q' s).X t)) (z : Rat B (fun s => (q' s).Z t)) :
    Rat B (fun s => ((q' s).point (a s) t).x) ∧ Rat B (fun s => ((q' s).point (a s) t).z) := by
  exact ⟨(anchor.mul (ratio.mul x)).congr (fun s => congrArg H.x (actual (q' s) (a s) t)),
    (anchor.mul (Rat.one.add (ratio.mul z))).congr (fun s => congrArg H.z (actual (q' s) (a s) t))⟩

lemma coeff {B : Seed T}
    (top : Rat B L)
    (xs : ∀ i t, Rat B (fun s => (q s i).X t)) (zs : ∀ i t, Rat B (fun s => (q s i).Z t))
    (i : J) (b : Bool) :
    Coeff (prior (pull State.base B) tick clock (clock (i,b)))
      (fun s : State L q => L s.base) (fun s => q s.base) param i := by
  let C := prior (pull (State.base (L := L) (q := q)) B) tick clock (clock (i,b))
  have lift {f : T → ℝ} (h : Rat B f) : Rat C (fun s => f s.base) :=
    (h.pullback State.base).mono (fun _ z => .inl z)
  have both (j : J) (h : height j < height i) (t : Side) :
      Rat C (fun s => (raw (q s.base) s.param j t).x) ∧
      Rat C (fun s => (raw (q s.base) s.param j t).z) := by
    have old (u : Bool) : Rat C (tick (j,u)) :=
      .source (.inr ⟨(j,u),by simp only [clock]; split_ifs <;> omega,rfl⟩)
    exact rat_point (a := fun s : State L q => s.param j) (q' := fun s : State L q => q s.base j)
      (old false) (old true) t (lift (xs j t)) (lift (zs j t))
  exact ⟨lift top,fun t => lift (xs i t),fun t => lift (zs i t),
    fun j h t => (both j h t).1,fun j h t => (both j h t).2⟩

lemma keep {B : Seed T} {s : State L q} {b : J → Scale}
    {i : J} {u : Bool} (ok : ∀ j, accepted (L s.base) (q s.base) b j)
    (same : ∀ j, height j < height i → b j = s.param j)
    (tilt : u = true → (b i).ratio = (s.param i).ratio) :
    agree (prior (pull State.base B) tick clock (clock (i,u))) s ⟨s.base,b,ok⟩ := by
  rintro _ (⟨_,_,rfl⟩|⟨⟨j,v⟩,h,rfl⟩)
  · rfl
  by_cases e : height j < height i
  · simp [tick,same j e]
  have ord : height j = height i ∧ v = false ∧ u = true := by
    cases u <;> cases v <;> simp [clock] at h ⊢ <;> omega
  obtain rfl := height_inj ord.1
  obtain rfl := ord.2.1
  exact (tilt ord.2.2).symm

lemma tower {B : Seed T} (hl : ∀ t, 0 ≤ L t) (top : Rat B L)
    (xs : ∀ i t, Rat B (fun s => (q s i).X t)) (zs : ∀ i t, Rat B (fun s => (q s i).Z t)) :
    Adds (pull State.base B) (full (L := L) (q := q) B) := by
  apply schedule _ _ _ clock_inj
  rintro ⟨i,b⟩
  cases b
  · have c := coeff top xs zs i false
    apply IntervalStep.ofCuts ((AffineCuts.lower Rat.zero).and (incline_cuts c))
    · exact fun s => ⟨(s.param i).rpos,(s.ok i).1⟩
    intro s r h
    obtain ⟨z,hz,e⟩ := elevation_small (hl s.base)
      (show ValidTo _ _ _ (height i) from fun j _ => s.ok j) r
    obtain ⟨b,hb,hr,_,old⟩ := replace (hl s.base) s.ok h.1 hz h.2 e
    exact ⟨⟨s.base,b,hb⟩,keep hb old (by simp),hr⟩
  · have c := coeff top xs zs i true
    have hr : Rat (prior (pull State.base B) tick clock (clock (i,true)))
        (fun s : State L q => (s.param i).ratio) :=
      .source (.inr ⟨(i,false),by simp [clock],rfl⟩)
    apply IntervalStep.ofCuts ((AffineCuts.lower Rat.zero).and (elevation_cuts c hr))
    · exact fun s => ⟨(s.param i).pos,(s.ok i).2⟩
    intro s z h
    obtain ⟨b,hb,u,hz,old⟩ := replace (hl s.base) s.ok (s.param i).rpos h.1 (s.ok i).1 h.2
    exact ⟨⟨s.base,b,hb⟩,keep hb old (fun _ => u),hz⟩

end State
end Mnev.Geometry
