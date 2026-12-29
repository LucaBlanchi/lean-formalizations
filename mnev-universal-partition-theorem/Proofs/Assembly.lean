module

public import Proofs.Separate

@[expose] public noncomputable section

namespace Mnev
variable {B J : Type} [LinearOrder B]

abbrev Label (B J : Type) := Option B ⊕ J

def horiz (x : B → ℝ) : Option B → H
  | none => I
  | some b => P (x b)

def plane (x : B → ℝ) (p : J → H) := Sum.elim (horiz x) p

structure Drawing (n : J → ℕ) (x : B → ℝ) (p : J → H) (L : ℝ) : Prop where
  ord : StrictMono x
  pos : ∀ b, 0 ≤ x b
  cap : ∀ b, x b ≤ L
  good : ∀ j, Good L (p j)
  sep : ∀ i j, n i < n j → Sep (p i) (p j)

variable {n : J → ℕ} {x x' : B → ℝ} {p p' : J → H} {L L' : ℝ}

lemma Drawing.weight (h : Drawing n x p L) (i : Label B J) : 0 < (plane x p i).w := by
  rcases i with (_|b)|j
  · simp [plane,horiz,I,H.w]
  · change 0 < (P (x b)).w
    simp [P,H.w]; linarith [h.pos b]
  · change 0 < (p j).w
    unfold H.w; linarith [(h.good j).x,(h.good j).y,(h.good j).z]

lemma mono_sub {x y : B → ℝ} (h : StrictMono x) (h' : StrictMono y) (a b : B) :
    sgn (x a - x b) = sgn (y a - y b) := by
  rcases lt_trichotomy a b with e|e|e
  · rw [neg_iff.mpr (sub_neg.mpr (h e)),neg_iff.mpr (sub_neg.mpr (h' e))]
  · rw [e,sub_self,sub_self]
  · rw [pos_iff.mpr (sub_pos.mpr (h e)),pos_iff.mpr (sub_pos.mpr (h' e))]

lemma angle_base {p : H} (hp : p.y = 1) (t u : ℝ) :
    tri (P t) p (P u) = sgn (u-t) := by simp [tri,P,det,hp,sub_eq_add_neg]

structure Shadow (n : J → ℕ) (x : B → ℝ) (p : J → H) (L : ℝ) : Prop where
  ord : StrictMono x
  pos : ∀ b, 0 ≤ x b
  cap : ∀ b, x b ≤ L
  good : ∀ j, Flat (p j)
  sep : ∀ i j, n i < n j → Falls L (p i) (p j)
  three : ∀ i j k, n i < n j → n j < n k →
    tri (p i) (p j) (p k) = if (p i).x = 0 then
      if (p j).x = 0 then if (p k).x = 0 then .eq else .lt else .gt else .lt

lemma Drawing.shadow [Nonempty B] (d : Drawing n x p L) : Shadow n x p L := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨d.ord,d.pos,d.cap,fun j => ⟨(d.good j).y,(d.good j).x,(d.good j).z⟩,?_,?_⟩
  · intro i j e
    have h := d.sep i j e
    exact ⟨by linarith [h.high,(d.good j).z],
      h.finite (d.good i) (d.good j) ((d.pos b).trans (d.cap b)) le_rfl,
      fun t => by linarith [h.wide t,(d.good j).x]⟩
  intro i j k e f
  exact (d.sep i j e).triangle (d.sep j k f) (d.good i) (d.good j) (d.good k)

lemma two_base (d : Shadow n x p L) (d' : Shadow n x' p' L') (a b : Option B) (j : J) :
    tri (horiz x a) (p j) (horiz x b) = tri (horiz x' a) (p' j) (horiz x' b) := by
  cases a <;> cases b
  · simp [horiz,tri,det,I]
  · simp [horiz,I,P,tri,det,(d.good j).y,(d'.good j).y]
  · simp [horiz,I,P,tri,det,(d.good j).y,(d'.good j).y]
  · simp only [horiz,angle_base (d.good j).y,angle_base (d'.good j).y,mono_sub d.ord d'.ord]

structure MatchPair (L L' : ℝ) (p q p' q' : H) : Prop where
  first : Paired L p q
  second : Paired L' p' q'
  infinity : tri I p q = tri I p' q'
  vertical : q.x = p.x → sgn (q.z - p.z) = sgn (q'.z - p'.z)

lemma MatchPair.flip {p q p' q' : H} (h : MatchPair L L' p q p' q') :
    MatchPair L L' q p q' p' := by
  refine ⟨h.first.flip,h.second.flip,?_,fun e => ?_⟩
  · rw [rot,rot I q',swap,swap q' p',← rot I p,← rot I p',h.infinity]
  · rw [← neg_sub q.z p.z,← neg_sub q'.z p'.z,sgn_neg,sgn_neg,h.vertical e.symm]

lemma match_off (d : Shadow n x p L) (d' : Shadow n x' p' L')
    (z : ∀ j, (p j).x = 0 ↔ (p' j).x = 0)
    (sel : J → Prop)
    (pair : ∀ i j, sel i → sel j → n i = n j → MatchPair L L' (p i) (p j) (p' i) (p' j))
    (localTri : ∀ i j k, sel i → sel j → sel k → n i = n j → n j = n k →
      tri (p i) (p j) (p k) = tri (p' i) (p' j) (p' k))
    {i j k : J} (si : sel i) (sj : sel j) (sk : sel k) :
    tri (p i) (p j) (p k) = tri (p' i) (p' j) (p' k) := by
  have one {a b c : J} (hab : n a < n b) (hbc : n b < n c) :
      tri (p a) (p b) (p c) = tri (p' a) (p' b) (p' c) := by
    rw [d.three a b c hab hbc,
      d'.three a b c hab hbc]
    simp only [z]
  have two {a b c : J} (sa : sel a) (sb : sel b) (hab : n a = n b) (hac : n a ≠ n c) :
      tri (p a) (p b) (p c) = tri (p' a) (p' b) (p' c) := by
    have e := pair a b sa sb hab
    apply Falls.pair_across (d.good a) (d.good b) (d.good c) (d'.good a) (d'.good b) (d'.good c)
      e.first e.second _ (z a) (z c) e.infinity e.vertical
    rcases hac.lt_or_gt with h|h
    · exact .inl ⟨d.sep a c h,d'.sep a c h⟩
    · exact .inr ⟨d.sep c a h,d'.sep c a h⟩
  by_cases ij : n i = n j
  · by_cases jk : n j = n k
    · exact localTri i j k si sj sk ij jk
    exact two si sj ij (ij ▸ jk)
  by_cases jk : n j = n k
  · rw [rot,rot (p' i),two sj sk jk (Ne.symm ij)]
  by_cases ki : n k = n i
  · rw [← rot (p k),← rot (p' k),two sk si ki (Ne.symm jk)]
  rcases Ne.lt_or_gt ij with e|e <;> rcases Ne.lt_or_gt jk with f|f <;> rcases Ne.lt_or_gt ki with g|g
  · omega
  · exact one e f
  · rw [← rot (p k),← rot (p' k),one g e]
  · rw [rot,rot (p' i),swap,swap (p' j),← rot (p i),← rot (p' i),one g f]
  · rw [rot,rot (p' i),one f g]
  · rw [swap,swap (p' i),one e g]
  · rw [swap,swap (p' i),← rot (p k),← rot (p' k),one f e]
  · omega

lemma match_one (d : Shadow n x p L) (d' : Shadow n x' p' L')
    (z : ∀ j, (p j).x = 0 ↔ (p' j).x = 0)
    (b : Option B) (i j : J)
    (h : n i = n j → tri (horiz x b) (p i) (p j) = tri (horiz x' b) (p' i) (p' j)) :
    tri (horiz x b) (p i) (p j) = tri (horiz x' b) (p' i) (p' j) := by
  have one {a c : J} (e : n a < n c) :
      tri (horiz x b) (p a) (p c) = tri (horiz x' b) (p' a) (p' c) := by
    cases b with
    | none =>
      rw [horiz,horiz,tri,tri,det_I (d.good a).y (d.good c).y,det_I (d'.good a).y (d'.good c).y]
      exact (d.sep a c e).infinity (d.good a) (d.good c) (d'.sep a c e) (d'.good a) (d'.good c)
        (z a) (z c)
    | some b =>
      rw [horiz,horiz,tri,tri,det_P (d.good a).y (d.good c).y,det_P (d'.good a).y (d'.good c).y,
        neg_iff.mpr ((d.sep a c e).finite (d.pos b) (d.cap b)),
        neg_iff.mpr ((d'.sep a c e).finite (d'.pos b) (d'.cap b))]
  rcases lt_trichotomy (n i) (n j) with e|e|e
  · exact one e
  · exact h e
  rw [rot,rot (horiz x' b),swap,swap (p' i),← rot (horiz x b),← rot (horiz x' b),one e]

end Mnev
