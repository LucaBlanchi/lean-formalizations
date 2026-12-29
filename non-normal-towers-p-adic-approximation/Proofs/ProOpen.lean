module

public import Proofs.Wreath

@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

variable {Γ : Type} [Group Γ] {p : ℕ} [hp : Fact p.Prime]

def Basic (p : ℕ) (N : Subgroup Γ) := N.Normal ∧ ∃ n : ℕ, N.index = p^n

def IsOpenP (p : ℕ) (H : Subgroup Γ) := ∃ N : Subgroup Γ, Basic p N ∧ N ≤ H

namespace Basic

variable {N K : Subgroup Γ}

lemma top (p : ℕ) : Basic p (⊤ : Subgroup Γ) :=
  ⟨inferInstance, 0, by simp⟩

lemma inf (hn : Basic p N) (hk : Basic p K) : Basic p (N ⊓ K) := by
  obtain ⟨hn', n, en⟩ := hn
  obtain ⟨hk', k, ek⟩ := hk
  have hd := Subgroup.relIndex_dvd_index_of_normal K N
  rw [ek] at hd
  obtain ⟨l,-,hl⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  exact ⟨inferInstance, l+n, by rw [← Subgroup.relIndex_mul_index (inf_le_left (a := N) (b := K)),
    Subgroup.inf_relIndex_left, hl, en, pow_add]⟩

lemma finiteIndex (hn : Basic p N) : N.FiniteIndex := by
  obtain ⟨-,n,en⟩ := hn
  exact ⟨en ▸ (pow_ne_zero n hp.out.ne_zero)⟩

lemma quotient [N.Normal] (hn : Basic p N) : IsPGroup p (Γ ⧸ N) := by
  have := hn.finiteIndex
  exact IsPGroup.iff_card.mpr hn.2

lemma ker {Q : Type} [Group Q] [Finite Q] (f : Γ →* Q) (h : IsPGroup p f.range) :
    Basic p f.ker := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
  exact ⟨inferInstance,n,(Subgroup.index_ker f).trans hn⟩

end Basic

lemma open_index {H : Subgroup Γ} (ho : IsOpenP p H) : H.FiniteIndex := by
  obtain ⟨N,hn,hN⟩ := ho
  have := hn.finiteIndex
  exact Subgroup.finiteIndex_of_le hN

namespace Sheet

variable {ι : Type} {B : ι → Type} [∀ i, Group (B i)]
variable {Q : Type} [Group Q] (s : Sheet B p Q)

lemma exponent (g : CoprodI B) (hg : s.π g = 1) : s.action (g^p) = 1 := by
  apply Equiv.ext
  rintro ⟨x,z⟩
  obtain ⟨a,ha⟩ := s.shifts g x
  rw [hg, one_mul] at ha
  have h : ∀ n : ℕ, s.action (g^n) (x,z) = (x, (n : ZMod p)*a+z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih, ha, Nat.cast_add, Nat.cast_one, add_mul,
        one_mul, add_comm _ a, add_assoc]
  rw [h, ZMod.natCast_self, zero_mul, zero_add]
  rfl

lemma p_range (hq : IsPGroup p Q) : IsPGroup p s.action.range := by
  rintro ⟨_,g,rfl⟩
  obtain ⟨n,hn⟩ := hq (s.π g)
  refine ⟨n+1, Subtype.ext ?_⟩
  change s.action g ^ (p^(n+1)) = 1
  rw [pow_succ,← map_pow,pow_mul]
  exact s.exponent _ (by rw [map_pow,hn])

lemma isOpen [Finite Q] (hq : IsPGroup p Q) : IsOpenP p s.stabilizer := by
  refine ⟨_, Basic.ker s.action (s.p_range hq), ?_⟩
  intro g hg
  change s.action g (1,0) = (1,0)
  rw [MonoidHom.mem_ker.mp hg]; rfl

end Sheet

end NonNormalTower
