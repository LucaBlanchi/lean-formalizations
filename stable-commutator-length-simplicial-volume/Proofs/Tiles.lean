module
public import Proofs.Lamp
@[expose] public section
noncomputable section
namespace DiagonalAmalgam.Two
open Function Classical Set

open scoped commutatorElement

variable {G : Type} [Group G]

def tile (p q : ℕ → G) (x : ℤ) : G :=
  if x=0 then 1
  else if x%8=0 then tile (fun i => p (i+1)) (fun i => q (i+1)) (x/8)
  else if x%8=1 then p 0
  else if x%8=3 then q 0
  else 1
termination_by x.natAbs
decreasing_by omega

theorem tile_even (p q : ℕ → G) (i : ℤ) :
    tile p q (8*i) = tile (fun j => p (j+1)) (fun j => q (j+1)) i := by
  by_cases hi : i=0
  · subst i;rw [mul_zero,tile,ite_eq_left rfl,tile,ite_eq_left rfl]
  rw [tile,ite_eq_right (by omega),ite_eq_left (by omega),show 8*i/8=i by omega]

theorem tile_odd (p q : ℕ → G) (i : ℤ) (hi : i%8≠0) :
    tile p q i = if i%8=1 then p 0 else if i%8=3 then q 0 else 1 := by
  rw [tile,ite_eq_right (by omega),ite_eq_right hi]

theorem tile_values (p q : ℕ → G) (i : ℤ) :
    tile p q i=1 ∨ (∃ n, tile p q i=p n) ∨ ∃ n, tile p q i=q n := by
  by_cases hi : i=0
  · left;rw [tile,ite_eq_left hi]
  by_cases h : i%8=0
  · rw [tile,ite_eq_right hi,ite_eq_left h]
    rcases tile_values (fun j => p (j+1)) (fun j => q (j+1)) (i/8) with e|⟨n,e⟩|⟨n,e⟩
    · exact .inl e
    · exact .inr (.inl ⟨n+1,e⟩)
    · exact .inr (.inr ⟨n+1,e⟩)
  rw [tile_odd p q i h]
  split
  · exact .inr (.inl ⟨0,rfl⟩)
  split
  · exact .inr (.inr ⟨0,rfl⟩)
  exact .inl rfl
termination_by i.natAbs
decreasing_by omega

def thin : (ℤ → G) →* (ℤ → G) := MonoidHom.mk'
  (fun f i => if i%8=0 then f (i/8) else 1)
  (by intro a b;funext i;by_cases h : i%8=0 <;> simp [h])

theorem thin_apply (f : ℤ → G) (i : ℤ) : thin f i=if i%8=0 then f (i/8) else 1 := rfl
def pair (p q : ℕ → G) (k i : ℤ) := ⁅tile p q i,tile p q (i+k)⁆

theorem pair_succ (p q : ℕ → G) (k : ℤ) :
    pair p q (8*k) = thin (pair (fun i => p (i+1)) (fun i => q (i+1)) k) := by
  funext i
  rw [thin_apply]
  by_cases h : i%8=0
  · rw [ite_eq_left h]
    unfold pair
    have e : i=8*(i/8) := by omega
    rw [show i+8*k=8*(i/8+k) by omega,tile_even]
    exact congrArg (fun w => ⁅w,_⁆) ((congrArg (tile p q) e).trans (tile_even p q (i/8)))
  rw [ite_eq_right h]
  unfold pair
  rw [tile_odd _ _ i h,tile_odd _ _ (i+8*k) (by omega),show (i+8*k)%8=i%8 by omega]
  exact (Commute.refl _).commutator_eq

theorem pair_zero (p q : ℕ → G) :
    (fun i => pair p q 2 (i+1)) = thin (fun _ => ⁅p 0,q 0⁆) := by
  funext i
  rw [thin_apply]
  unfold pair
  by_cases h : i%8=0
  · rw [ite_eq_left h,tile_odd _ _ _ (by omega),tile_odd _ _ (i+1+2) (by omega),
      ite_eq_left (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  rw [ite_eq_right h]
  by_cases b : (i+1)%8=0
  · rw [tile_odd _ _ (i+1+2) (by omega),ite_eq_right (by omega),ite_eq_right (by omega)];simp
  by_cases c : (i+1+2)%8=0
  · rw [tile_odd _ _ (i+1) b,ite_eq_right (by omega),ite_eq_right (by omega)];simp
  rw [tile_odd _ _ (i+1) b,tile_odd _ _ (i+1+2) c]
  split_ifs <;> first | omega | simp

def Closed (S : Subgroup (ℤ → G)) := ∀ f ∈ S, ∀ n : ℤ, (fun i => f (i+n)) ∈ S

theorem closed_thin {S : Subgroup (ℤ → G)} (hs : Closed S) : Closed (S.comap thin) := by
  intro f hf n
  have e : thin (fun i => f (i+n)) = fun i => thin f (i+8*n) := by
    funext i;rw [thin_apply,thin_apply,show (i+8*n)%8=i%8 by omega,
      show (i+8*n)/8=i/8+n by omega]
  exact (show thin (fun i => f (i+n)) ∈ S from e.symm ▸ hs _ hf (8*n))

theorem fill {S : Subgroup (ℤ → G)} (hs : Closed S) {g : G}
    (h : thin (fun _ => g) ∈ S) : (fun _ => g) ∈ S := by
  let f (n : ℕ) (i : ℤ) := if i%8<n then g else 1
  have H (n : ℕ) (hn : n ≤ 8) : f n ∈ S := by
    induction n with
    | zero =>
      rw [show f 0=1 by funext i;change (if i%8<((0:ℕ):ℤ) then g else 1) = 1;rw [ite_eq_right (by omega)]]
      exact S.one_mem
    | succ n ih =>
      have e : f (n+1) = f n * fun i => thin (fun _ => g) (i+ -(n:ℤ)) := by
        funext i;rw [Pi.mul_apply,thin_apply];unfold f
        split_ifs <;> first | omega | simp
      rw [e];exact S.mul_mem (ih (by omega)) (hs _ h _)
  rw [show (fun _ : ℤ => g) = f 8 by funext i;unfold f;rw [ite_eq_left (by omega)]]
  exact H 8 le_rfl

theorem decode {S : Subgroup (ℤ → G)} (hs : Closed S) (p q : ℕ → G)
    (h : ∀ k : ℤ, pair p q k ∈ S) (n : ℕ) : (fun _ => ⁅p n,q n⁆) ∈ S := by
  induction n generalizing p q S with
  | zero =>
    apply fill hs
    rw [← pair_zero]
    exact hs _ (h 2) 1
  | succ n ih =>
    apply fill hs
    apply ih (closed_thin hs) (fun j => p (j+1)) (fun j => q (j+1))
    intro k
    rw [Subgroup.mem_comap,← pair_succ];exact h _

end DiagonalAmalgam.Two
end
