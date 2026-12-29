module

public import Proofs.Coordinates

/-! The several-bases extension with simultaneous eventual equality on
one family of positive monic parametrizations. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {d m q : ℕ} {a : ℕ → Fin d → ℕ} {z : Fin d → ℕ}

lemma output_one (x : Fin d → ℕ) : output x 0 = 1 := by simp [output]

lemma output_add (x z u : Fin d → ℕ) : output x (z+u) = output x z * output x u := by
  simp [output,pow_add,prod_mul_distrib]

lemma extra_vector (h : z ∈ AddSubmonoid.closure (a '' Set.Iio m)) :
    ∃ B, ∀ x : Fin d → ℕ, (∀ i, 0 < x i) → length (output x z) ≤ jointVector a m x+B := by
  let Q (v : Fin d → ℕ) : Prop := ∃ H, ∀ (x : Fin d → ℕ) (r : ℕ) (b : ℕ → ℕ), Chain b r →
    (∀ i < m, Holds b r (output x (a i))) →
    ∃ c l, r ≤ l ∧ l ≤ r+H ∧ Chain c l ∧ (∀ i ≤ r, c i = b i) ∧ Holds c l (output x v)
  have goal : Q z := by
    induction h using AddSubmonoid.closure_induction with
    | mem i hi =>
      obtain ⟨k,hk,rfl⟩ := hi
      exact ⟨0,fun _ r b hb h => ⟨b,r,le_rfl,le_rfl,hb,fun _ _ => rfl,h _ hk⟩⟩
    | zero =>
      exact ⟨0,fun _ r b hb _ =>
        ⟨b,r,le_rfl,le_rfl,hb,fun _ _ => rfl,0,by omega,by rw [hb.1,output_one]⟩⟩
    | add x y _ _ hx hy =>
      obtain ⟨H,hH⟩ := hx
      obtain ⟨K,hK⟩ := hy
      refine ⟨H+K+1,?_⟩
      intro n r b hb out
      obtain ⟨c,l,e,u,hc,v,i,hi,ei⟩ := hH n r b hb out
      obtain ⟨d,s,g,w,hd,z,j',hj,ej⟩ :=
        hK n l c hc (fun k hk => (out _ hk).extend e v)
      obtain ⟨a',ha',eq,ep⟩ := hd.append (hi.trans g) hj (.inr rfl)
      refine ⟨a',s+1,by omega,by omega,ha',fun k hk => ?_,s+1,le_rfl,?_⟩
      · rw [eq _ (by omega),z _ (by omega),v _ hk]
      rw [ep,z i hi,ei,ej,output_add]
  obtain ⟨H,hH⟩ := goal
  refine ⟨H,fun x hx => ?_⟩
  obtain ⟨b,hb,out⟩ := builds_optimal (u:=fun j => output x (a j)) (m:=m)
    (fun _ _ => out_pos hx _)
  obtain ⟨c,l,_,hl,hc,_,i,hi,ei⟩ := hH x _ b hb out
  exact (Reaches.le (n:=output x z) ⟨c,hc.take hi,ei⟩).trans (hi.trans hl)

lemma length_single {n : ℕ} (hn : 0 < n) :
    familyCost (fun _ => n) 1 = length n := by
  apply le_antisymm
  · obtain ⟨b,hb,e⟩ := minimal hn
    exact Builds.le ⟨b,hb,fun _ _ => ⟨_,le_rfl,e⟩⟩
  obtain ⟨b,hb,out⟩ := builds_optimal (u:=fun _ => n) (m:=1) (fun _ _ => hn)
  obtain ⟨i,hi,ei⟩ := out 0 (by decide)
  exact (Reaches.le (n:=n) ⟨b,hb.take hi,ei⟩).trans hi

lemma several (hm : 0 < m) (pos : ∀ i < m, a i ≠ 0) (ind : Independent a m)
    (B : ℕ) (hq : 0 < q) (r : Fin d → ℕ) :
    ∃ (U : Fin d → ℤ[X]) (g : ℕ → ℕ), (∀ i, Nice (U i)) ∧
      (∀ j, 0 < j → j < m → B < g j) ∧
      ∀ᶠ t : ℕ in atTop, (∀ i, tower t ≤ input (U i) t ∧ input (U i) t ≡ r i [MOD q]) ∧
        ∀ j, 0 < j → j < m → length (output (fun i => input (U i) t) (a j)) =
          jointVector a j (fun i => input (U i) t) + g j := by
  obtain ⟨U,V,un,vn,eq,ev⟩ := parametrized hm ind pos B hq r
  let x (t : ℕ) (i : Fin d) := input (U i) t
  have conv (j t : ℕ) : jointVector a j (x t) = familyCost (fun l => input (V l) t) j := by
    change familyCost (fun l => output (x t) (a l)) j = _
    rw [show (fun l => output (x t) (a l)) = (fun l => input (V l) t) from funext (fun l => eq l t)]
  have each (j : ℕ) : ∃ g : ℕ, B < g ∧ ∀ᶠ t : ℕ in atTop,
      0 < j → j < m → length (output (x t) (a j)) = jointVector a j (x t) + g := by
    by_cases ok : 0 < j ∧ j < m
    · obtain ⟨b,hb⟩ := stabilize_family (P:=V) ok.1 (fun i hi => vn i (hi.trans ok.2))
      obtain ⟨c,hc⟩ := stabilize_family (P:=fun _ => V j)
        (by decide : 0 < 1) (fun _ _ => vn j ok.2)
      have both : ∀ᶠ t : ℕ in atTop, jointVector a j (x t) = t+b ∧
          length (output (x t) (a j)) = t+c ∧ jointVector a j (x t)+B < length (output (x t) (a j)) := by
        filter_upwards [hb,hc,ev] with t eb ec et
        rw [length_single ((vn j ok.2).pos t)] at ec
        refine ⟨(conv _ _).trans eb,?_,et.2 _ ok.1 ok.2⟩
        exact (congrArg AMC.length (eq j t)).trans ec
      obtain ⟨t,eb,ec,lt⟩ := both.exists
      refine ⟨c-b,by omega,?_⟩
      filter_upwards [both] with s h
      intro _ _
      omega
    exact ⟨B+1,by omega,Eventually.of_forall (fun _ h h' => (ok ⟨h,h'⟩).elim)⟩
  choose g hg he using each
  refine ⟨U,g,un,fun j _ _ => hg j,?_⟩
  have all := eventually_all.mpr (fun j : Fin m => he j)
  filter_upwards [ev,all] with t ht ha
  exact ⟨fun i => ⟨((un i).bound t).1,ht.1 i⟩,fun j hj h => ha ⟨j,h⟩ hj h⟩

lemma vector_iff (hm : 0 < m) (pos : ∀ i < m, a i ≠ 0) :
    Independent a m ↔ ∀ B, ∃ x, (∀ i, 0 < x i) ∧ vectorGap a m x B := by
  constructor
  · intro ind B
    obtain ⟨U,_,ok,_,_,ev⟩ := parametrized hm ind pos B (by decide : 0 < 1) 0
    obtain ⟨t,_,gap⟩ := ev.exists
    exact ⟨fun i => input (U i) t,fun i => (ok i).pos t,gap⟩
  intro h j hj hjm bad
  obtain ⟨B,ub⟩ := extra_vector bad
  obtain ⟨x,hx,gap⟩ := h B
  exact (gap _ hj hjm).not_ge (ub x hx)

end PolyPowers
