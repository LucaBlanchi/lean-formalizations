module

public import Proofs.Several

/-! The scalar theorems are consequences of the several-bases construction.
A single separator suffices for comparison with unordered joint inputs. -/
@[expose] public noncomputable section
namespace PolyPowers
open AMC Polynomial Filter Finset

variable {a : ℕ → ℕ} {m b q : ℕ}

def embed (a : ℕ → ℕ) (j : ℕ) (_ : Fin 1) := a j

lemma embeds_iff :
    (fun _ : Fin 1 => b) ∈ AddSubmonoid.closure (embed a '' Set.Iio m) ↔ b ∈ Generated a m := by
  constructor
  · intro h
    let M : AddSubmonoid (Fin 1 → ℕ) :=
      { carrier := {x | x 0 ∈ Generated a m}
        zero_mem' := (Generated a m).zero_mem
        add_mem' := fun hx hy => (Generated a m).add_mem hx hy }
    have sub : AddSubmonoid.closure (embed a '' Set.Iio m) ≤ M := by
      apply AddSubmonoid.closure_le.mpr
      rintro x ⟨i,hi,rfl⟩
      change a i ∈ AddSubmonoid.closure (a '' Set.Iio m)
      exact AddSubmonoid.subset_closure ⟨i,hi,rfl⟩
    exact sub h
  intro h
  let M := AddSubmonoid.closure (embed a '' Set.Iio m)
  let N : AddSubmonoid ℕ :=
    { carrier := {x | (fun _ : Fin 1 => x) ∈ M}
      zero_mem' := M.zero_mem
      add_mem' := fun hx hy => M.add_mem hx hy }
  have sub : Generated a m ≤ N := by
    apply AddSubmonoid.closure_le.mpr
    rintro x ⟨i,hi,rfl⟩
    exact AddSubmonoid.subset_closure (s:=embed a '' Set.Iio m) ⟨i,hi,rfl⟩
  exact sub h

lemma embed_out (x : Fin 1 → ℕ) (b : ℕ) :
    output x (fun _ => b) = x 0 ^ b := by simp [output]

lemma embed_joint (x : Fin 1 → ℕ) (a : ℕ → ℕ) (m : ℕ) :
    jointVector (embed a) m x = joint a m (x 0) := by
  change familyCost (fun i => output x (embed a i)) m = _
  rw [show (fun i => output x (embed a i)) = (fun i => x 0 ^ a i)
    from funext (fun i => embed_out _ _)]
  rfl

lemma extra {j : ℕ} (h : j ∈ Generated a m) :
    ∃ B, ∀ n : ℕ, 0 < n → length (n^j) ≤ joint a m n+B := by
  obtain ⟨B,hB⟩ := extra_vector (embeds_iff.mpr h)
  refine ⟨B,fun n hn => ?_⟩
  specialize hB (fun _ => n) (fun _ => hn)
  rwa [embed_out,embed_joint] at hB

lemma prescribed (r B : ℕ) (hq : 0 < q)
    (hm : 0 < m) (pos : ∀ j < m, 0 < a j) (ob : ObstructionFree a m) :
    ∃ (P : ℤ[X]) (g : ℕ → ℕ), P.Monic ∧ 0 < P.natDegree ∧ Pos P ∧
      (∀ j, 0 < j → j < m → B < g j) ∧ ∀ᶠ t : ℕ in atTop,
        2 ≤ input P t ∧ input P t ≡ r [MOD q] ∧
        ∀ j, 0 < j → j < m → length (input P t ^ a j) = joint a j (input P t) + g j := by
  have p (j : ℕ) (hj : j < m) : embed a j ≠ 0 :=
    fun h => (pos _ hj).ne' (congrFun h 0)
  have ind : Independent (embed a) m :=
    fun j hj hjm bad => ob j hj hjm (embeds_iff.mp bad)
  obtain ⟨U,g,ok,hg,ev⟩ := several hm p ind B hq (fun _ => r)
  refine ⟨U 0,g,(ok 0).1,(ok 0).2.1,(ok 0).2.2,hg,?_⟩
  filter_upwards [ev] with t ht
  refine ⟨(tower_big _).trans (ht.1 0).1,(ht.1 0).2,?_⟩
  intro j hj hjm
  have key := ht.2 j hj hjm
  rw [embed_joint] at key
  simpa [embed,output] using key

lemma order_iff (hm : 0 < m) (pos : ∀ j < m, 0 < a j) :
    ObstructionFree a m ↔ Unbounded a m := by
  constructor
  · intro h B
    obtain ⟨P,g,_,_,_,hg,ev⟩ := prescribed 0 B (by decide : 0 < 1) hm pos h
    obtain ⟨t,ht,_,out⟩ := ev.exists
    refine ⟨input P t,by omega,?_⟩
    intro j hj hjm
    rw [out j hj hjm]
    exact Nat.add_lt_add_left (hg _ hj hjm) _
  intro h j hj hjm bad
  obtain ⟨B,hB⟩ := extra bad
  obtain ⟨n,hn,hu⟩ := h B
  exact (hu j hj hjm).not_ge (hB n hn)

lemma input_power (P : ℤ[X]) {t : ℕ} (h : (input P t:ℤ) = P.eval (tower t:ℤ)) (a : ℕ) :
    input (P^a) t = input P t ^ a := by
  change ((P^a).eval (tower t:ℤ)).toNat = _
  rw [eval_pow,← h,← Nat.cast_pow,Int.toNat_natCast]

lemma compare_all (hb : 0 < b) :
    (∃ B, ∀ n : ℕ, 0 < n → length (n^b) ≤ joint a m n+B) ↔ b ∈ Generated a m := by
  refine ⟨?_,extra⟩
  rintro ⟨B,hB⟩
  by_contra bad
  let S := {i : ℕ | i ∈ Generated a m ∨ b < i}
  have hs : Numerical S := by
    refine ⟨.inl (AddSubmonoid.zero_mem _),?_,b+1,by omega,fun k hk => .inr hk⟩
    rintro u (hu|hu) v (hv|hv)
    · exact .inl ((Generated a m).add_mem hu hv)
    all_goals exact .inr (by omega)
  obtain ⟨W,hw,_,_,dp,hp⟩ := monic_semigroup hs
  have good (i : ℕ) (hi : i < m) : Pos (W^a i) := by
    change a i ∈ expSet W
    rw [hp]
    exact .inl (AddSubmonoid.subset_closure ⟨i,hi,rfl⟩)
  have neg : ¬ Pos (W^b) := by
    change b ∉ expSet W
    rw [hp]
    exact fun h => h.elim bad (lt_irrefl _)
  obtain ⟨K,hK⟩ := uniform_budget id (range m)
    (fun j t => (W^a j).eval (tower t:ℤ)) (fun j hj => eval_pos_mem id (good _ (mem_range.mp hj)))
  have far := reject (hw.pow b) (by rw [natDegree_pow]; exact Nat.mul_pos hb dp) neg (1+m*K+B)
  obtain ⟨t,⟨eq,lo,_⟩,ht⟩ := ((grow hw dp 1).and far).exists
  have cost : Builds (fun j => input W t ^ a j) m (1+t+m*K) := by
    apply build_budget (fun _ _ => Nat.pow_pos (by omega : 0 < input W t))
    intro i hi
    rw [Nat.cast_pow,eq,←eval_pow]
    exact hK t i (mem_range.mpr hi)
  have le : joint a m (input W t) ≤ 1+t+m*K := cost.le
  rw [input_power W eq] at ht
  specialize hB (input W t) (by omega)
  omega

end PolyPowers
