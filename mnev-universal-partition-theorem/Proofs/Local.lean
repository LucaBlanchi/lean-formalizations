module

public import Proofs.Flexible

@[expose] public noncomputable section

namespace Mnev
open Side
variable {X J K : Type} [LinearOrder X] [OrderBot X] [OrderTop X]
variable {W : Program X J K} {x : X → ℝ} {S : Lab X J K → Prop}

lemma Run.adapt (h : Run W x) (σ : K → Ordering) (s : Finset (Lab X J K)) (card : s.card ≤ 6) :
    ∃ x' q, Adapt h (fun i => i ∈ s) σ x' q := by
  by_cases f : ∃ k, Full W (fun b => b ∈ s) k
  · obtain ⟨k,hk⟩ := f
    let c := W.test k
    obtain ⟨r,hu,hw,hr⟩ := inside_choice (c.low h.mono) (show c.v x < x c.w from h.valid k) (σ k)
    let y := Function.update x c.s r
    have my : StrictMono y := c.replace h.mono hu hw
    have py (t : X) : 0 ≤ y t := by
      by_cases e : t = c.s
      · rw [e,show y c.s = r from Function.update_self _ _ _]
        exact (h.pos _).trans hu.le
      rw [show y t = x t from Function.update_of_ne e _ _]
      exact h.pos t
    have a₀ : y c.u = x c.u := Function.update_of_ne c.us.ne _ _
    have a₁ : y c.w = x c.w := Function.update_of_ne c.sw.ne' _ _
    have a₂ : y c.r = x c.r := Function.update_of_ne (c.ru.trans_lt c.us).ne _ _
    have a₃ : y c.l = x c.l := Function.update_of_ne (c.lr.trans (c.ru.trans_lt c.us)).ne _ _
    have l := slopes_at my h.mono py h.pos
    refine ⟨y,h.blocks,my,py,?_,?_⟩
    · intro i
      by_cases e : i = testId J k
      · subst i
        change Fit _ _ _ _ _ _ _ (c.quad h.mono) (c.quad h.mono)
        refine ⟨fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_,fun _ _ => .inl ⟨rfl,rfl⟩⟩
        · simpa only [a₃,Probe.quad] using l c.l (fun b => bar b ∈ s)
        · simp only [Probe.quad,add_sub_cancel]
          simpa only [a₂] using l c.r (fun b => bar b ∈ s)
        · simpa only [a₀,Probe.quad] using l c.u (fun b => bar b ∈ s)
        · exact slopes_probe c my h.mono py h.pos (by rw [a₀]; exact c.low h.mono)
            (by rw [a₁]; exact h.valid k) (c.low h.mono) (h.valid k)
            (fun _ hb eq => hb.2 ⟨k,rfl,eq.symm⟩)
      have no {m n} (hm : aux i m ∈ s) (hn : aux i n ∈ s) (mn : m ≠ n) : False :=
        e (sparse s card hk hm hn mn)
      exact ⟨fun a b => (no a b (by decide)).elim,fun a b => (no a b (by decide)).elim,
        fun a b => (no a b (by decide)).elim,fun a b => (no a b (by decide)).elim,
        fun a b => (no a b (by decide)).elim⟩
    · intro i hi
      have ei : testId J i = testId J k := sparse s card hk hi.2.1 hi.2.2 (by decide)
      obtain rfl : i = k := Sum.inr.inj ei
      change sgn (y c.s - c.v x) = _
      rw [show y c.s = r from Function.update_self _ _ _,hr]
  exact ⟨x,h.flex σ (not_exists.mp f)⟩

variable [Fintype J] [Fintype K]

lemma Run.localize (h : Run W x) (a : J ⊕ K → Scale)
    (d : Drawing level x (liftW h.blocks a) (x ⊤)) (σ : K → Ordering)
    (s : Finset (Lab X J K)) (card : s.card ≤ 6) :
    ∃ p, (∀ i, 0 < (p i : H).w) ∧ Align W.read (testId J) (h.image a) σ (· ∈ s) p := by
  obtain ⟨y,q,my,py,e,hq⟩ := h.adapt σ s card
  obtain ⟨a',d'⟩ := draw q my py (fun _ => my.monotone le_top)
  refine ⟨diagram y q a',d'.weight,frame_agree d'.shadow d.shadow e,?_⟩
  intro k hs hd hb
  exact (read_sign (q (.inr k)) (a' (.inr k)) (y (W.read k))).trans (hq k ⟨hs,hd,hb⟩)

def Match (W : Program X J K) (p : Lab X J K → H) (σ : K → Ordering)
    (χ : Lab X J K → Lab X J K → Lab X J K → Ordering) : Prop :=
  (∀ a b c, Ordinary W.read (testId J) a b c → χ a b c = Signs p a b c) ∧
  ∀ k, χ (bar (W.read k)) (aux (testId J k) D) (aux (testId J k) B) = σ k

lemma Run.tables (h : Run W x) (a : J ⊕ K → Scale)
    (d : Drawing level x (liftW h.blocks a) (x ⊤)) (σ : K → Ordering) :
    ∃ χ, Match W (h.image a) σ χ ∧
      (∀ s : Finset (Lab X J K), s.card ≤ 6 → ∃ p : Lab X J K → ℝ × ℝ,
        ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, orient (p i) (p j) (p k) = χ i j k) ∧
      (∀ (p : Lab X J K → H), Align W.read (testId J) (h.image a) σ (fun _ => True) p →
        Signs p = χ) := by
  classical
  choose q w f using h.localize a d σ
  have sm (i j k : Lab X J K) : ({i,j,k} : Finset _).card ≤ 6 := by
    have e := Finset.card_insert_le i ({j,k} : Finset _)
    have g := Finset.card_insert_le j ({k} : Finset _)
    simp only [Finset.card_singleton] at g
    omega
  let χ (i j k : Lab X J K) := Signs (q _ (sm i j k)) i j k
  refine ⟨χ,⟨fun i j k e => (f _ (sm i j k)).1 i j k (by simp) (by simp) (by simp) e,?_⟩,?_,?_⟩
  · intro k
    exact (f _ (sm (bar (W.read k)) (aux (testId J k) D) (aux (testId J k) B))).2 k
      (by simp) (by simp) (by simp)
  · intro s hs
    refine ⟨fun i => (q s hs i).pt,?_⟩
    intro i hi j hj k hk
    rw [tri_pt (w s hs i) (w s hs j) (w s hs k)]
    exact (f s hs).agree (f _ (sm i j k)) hi hj hk (by simp) (by simp) (by simp)
  · intro p hp
    funext i j k
    exact hp.agree (f _ (sm i j k)) trivial trivial trivial (by simp) (by simp) (by simp)

end Mnev
