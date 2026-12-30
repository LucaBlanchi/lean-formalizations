module

public import Proofs.TwistStable
public import Proofs.QuotientLevels

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
open ProfiniteFibres.Dilation SemidirectProduct
variable {A B D E G M : Type} [CommGroup A] [Group B] [Group D] [Group E] [Group G]
  [AddCommGroup M] {α : B →* MulAut A} {j : RankFour →* A} {m n N k : ℕ}
  {U : Subgroup (Ext α)} {p : U →* D} {s : U →* E} {u : E →* D}
  {ρ : Act U M} {w : B} {hU : Wide U N}

lemma Plan.up (hr : Plan ρ hU w k m n) {l : ℕ} (hd : n ∣ l) : Plan ρ hU w k m l := by
  induction k generalizing m with
  | zero => exact hr.dvd.trans hd
  | succ k ih =>
    obtain ⟨i,hi,hk⟩ := hr
    exact ⟨i,hi,ih hk⟩

lemma Pair.up (hr : Pair ρ hU w m n) {l : ℕ} (hd : n ∣ l) : Pair ρ hU w m l := by
  obtain ⟨d,i,ht,hi,hj⟩ := hr
  exact ⟨d,i,ht,hi,hj.up hd⟩

lemma wider (hU : Wide U N) (hd : N ∣ m) : Wide U m := by
  refine ⟨(fibreMod_le hd).trans hU.1,?_⟩
  obtain ⟨k,rfl⟩ := hd
  intro b; rw [pow_mul]; exact U.pow_mem (hU.2 _) _

lemma kills_at [AddGroup.FG M] (ha : ∀ a, α w a = a^2)
    (ρ : Act U M) (hU : Wide U N) (hN : N ≠ 0) : ∃ k, k ≠ 0 ∧ Kills ρ (N*k) := by
  obtain ⟨k,hk,h⟩ := killed ρ
  refine ⟨k,hk,?_⟩
  rintro ⟨_,hx⟩ ⟨_,⟨a,rfl⟩,rfl⟩
  let x : U := ⟨inl (a^N),hU.1 ⟨_,⟨a,rfl⟩,rfl⟩⟩
  have he : pulse hU w * x * (pulse hU w)⁻¹ = x^(2^N) := by
    apply Subtype.ext
    change (inr w ^ N : Ext α) * inl (a^N) * (inr w ^ N)⁻¹ = inl (a^N)^(2^N)
    rw [conjugate_inl,← map_pow,right_inr,map_pow α,pow_apply ha,map_pow inl]
  convert h x (pulse hU w) N hN he using 2
  apply Subtype.ext
  change (inl (a^(N*k)) : Ext α) = inl (a^N)^k
  rw [pow_mul,map_pow]

lemma Kills.up (ht : Kills ρ N) (hd : N ∣ m) : Kills ρ m :=
  fun _ hx => ht _ (fibreMod_le hd hx)

variable {I : Type} [Finite I] {L : I → Subgroup (Ext α)} {X : I → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddGroup.FG (X i)]

lemma wide_systems (ha : ∀ a, α w a = a^2) [∀ i, (L i).FiniteIndex] (r : ∀ i, Act (L i) (X i)) :
    ∃ N : ℕ, N ≠ 0 ∧ (∀ i, Wide (L i) N) ∧ ∀ i, Kills (r i) N := by
  let := Fintype.ofFinite I
  obtain ⟨N,hN,hL⟩ := width L
  choose f hf h using fun i => kills_at ha (r i) (hL i) hN
  exact ⟨N * ∏ i, f i,mul_ne_zero hN (Finset.prod_ne_zero_iff.mpr fun i _ => hf i),
    fun i => wider (hL i) (dvd_mul_right _ _),
    fun i => (h i).up (Nat.mul_dvd_mul_left N (Finset.dvd_prod_of_mem f (Finset.mem_univ _)))⟩

lemma pairs [IsMulTorsionFree A] (h : Localized j) (hw : ∀ b, Commute w b)
    (ha : ∀ a, α w a = a^2) (hL : ∀ i, Wide (L i) N) (hN : N ≠ 0)
    {r : ∀ i, Act (L i) (X i)} (ht : ∀ i, Kills (r i) N) (hm : m ≠ 0) (hd : N ∣ m) :
    ∃ n, n ≠ 0 ∧ m ∣ n ∧ ∀ i, Pair (r i) (hL i) w m n := by
  let := Fintype.ofFinite I
  choose f hf hr using fun i => pair_exists h hw ha (hL i) hN (ht i) hm hd
  exact ⟨m * ∏ i, f i,mul_ne_zero hm (Finset.prod_ne_zero_iff.mpr fun i _ => hf i),dvd_mul_right _ _,
    fun i => (hr i).up ((Finset.dvd_prod_of_mem f (Finset.mem_univ i)).trans (dvd_mul_left _ _))⟩

end ProfiniteFibres.Ordinary.Twisted
