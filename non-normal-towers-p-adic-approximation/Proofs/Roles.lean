module

public import Proofs.Depth

/- The torus is indexed by none. There is one mapping torus when p is odd
and a second one at p = 2. At odd p the extra arithmetic slot is ignored. -/
@[expose] public noncomputable section

namespace NonNormalTower

open Classical Monoid

abbrev Roles (p : ℕ) := Option {b : Bool // b = false ∨ p = 2}

def primaryRole (p : ℕ) : Roles p := some ⟨false, Or.inl rfl⟩

def secondaryRole (p : ℕ) : Roles p :=
  if h : p = 2 then some ⟨true, Or.inr h⟩ else primaryRole p

def role (p : ℕ) (b : Bool) : Roles p :=
  if b then secondaryRole p else primaryRole p

lemma role_ne (p : ℕ) (b : Bool) : role p b ≠ none := by
  unfold role secondaryRole primaryRole
  split_ifs <;> simp

def assignment (p : ℕ) (r : Cut) : Roles p → ℕ
  | none => r.torus
  | some b => r.counts b.val

lemma assign_role (p : ℕ) (r : Cut) (v : {b : Bool // b = false ∨ p = 2}) :
    role p v.val = some v ∧ assignment p r (some v) = r.counts v.val := by
  refine ⟨?_,rfl⟩
  rcases v with ⟨(_|_),hv⟩
  · rfl
  · have h : p = 2 := hv.resolve_left (by decide)
    simp [role,secondaryRole,h]

variable {p n : ℕ} [hp : Fact p.Prime] {B : Roles p → Type} [∀ i, Group (B i)]

def Btwo (H : Subgroup (CoprodI B)) : ℕ := count H none

def Ttwo (φ : ∀ i, Height (B i)) (H : Subgroup (CoprodI B)) : ℕ :=
  combine p (cost p φ H (primaryRole p) false) (cost p φ H (secondaryRole p) true)

def stats (φ : ∀ i, Height (B i)) (N : Subgroup (CoprodI B)) [N.Normal] : Stage where
  torus := count N none
  counts b := count N (role p b)
  levels b := level p (φ (role p b)) (factor N (role p b))

lemma nontrivialRoles (p : ℕ) : Nontrivial (Roles p) :=
  ⟨none,primaryRole p,by simp [primaryRole]⟩

lemma statistics_deep {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    {N : Subgroup (CoprodI B)} [N.Normal] (hn : Basic p N)
    (hc : N ≤ (coordinate p (n+1) φ).ker) : Deep p n (stats φ N) := by
  have := nontrivialRoles p
  have hh (i : Roles p) : p^n < count N i := by
    obtain ⟨m,hm⟩ := count_power hn i
    exact (pow_lt_pow_right₀ hp.out.one_lt n.lt_succ_self).trans_le
      (Nat.le_of_dvd (hm.symm ▸ pow_pos hp.out.pos m) (many hφ hn hc i))
  exact ⟨hh _,fun _ => ⟨hh _,Nat.le_of_succ_le (high hφ hn hc _)⟩⟩

lemma realize_cut {φ : ∀ i, Height (B i)} (hφ : ∀ i, Function.Surjective (φ i))
    {N : Subgroup (CoprodI B)} [N.Normal] (hn : Basic p N) (hs : Deep p n (stats φ N))
    {r : Cut} (hr : Small p n r) :
    ∃ H : Subgroup (CoprodI B), IsOpenP p H ∧ H ≤ N ∧ H.relIndex N = p ∧ ¬H.Normal ∧
      Btwo H = betti p (stats φ N) r ∧ Ttwo φ H = torsion p (stats φ N) r := by
  have ha (i : Roles p) : 0 < assignment p r i ∧ assignment p r i < count N i := by
    cases i with
    | none => exact ⟨hr.1.1,hr.1.2.trans_lt hs.1⟩
    | some b =>
      have h := (hr.2 b.val).2.trans_lt (hs.2 b.val).1
      change _ < count N (role p b.val) at h
      rw [(assign_role p r b).1] at h
      exact ⟨(hr.2 b.val).1,h⟩
  obtain ⟨H,hH,hle,hrel,hnot,h⟩ := refinement hn φ hφ _ ha
  refine ⟨H,hH,hle,hrel,hnot,(h none).1,?_⟩
  rw [Ttwo, (h _).2, (h _).2, torsion, combine, combine]
  by_cases e : p = 2
  · simp [e,stats,role,secondaryRole,primaryRole,assignment]; rfl
  · simp [e,stats,role,primaryRole,assignment]; rfl

end NonNormalTower
