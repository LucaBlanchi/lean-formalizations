module

public import Proofs.PaddedSystem
public import Proofs.Bank
public import Proofs.Limit
public import Proofs.Tower

@[expose] public noncomputable section

namespace PadicBetti.Covers

open Classical Affine Filter
open scoped Topology

namespace Construction

variable {X T Q D K : Type} [Group Q] [Group D] [Field K]
  (S : Set (Expr X T)) (n : ℕ)

def load (ρ : T → D) : PresentedGroup (rels S n) →* D :=
  PresentedGroup.toGroup (killed S n ρ)

theorem load_left (ρ : T → D) (x : X) : load S n ρ (.of (.inl x)) = 1 := by
  simp [load]

theorem load_right (ρ : T → D) (t : Translators S n) :
    load S n ρ (.of (.inr t)) = extend S n ρ t := by
  simp [load]

theorem sol_eq (K : Type) [Field K] (ρ : T → Q) :
    Expr.sol (words S n) (Expr.trans K (extend S n ρ)) = Expr.sol S (Expr.trans K ρ) := by
  ext f
  change (∀ e ∈ words S n, Expr.eval _ _ e = 0) ↔ _
  rw [words,Set.forall_mem_image]
  simp only [Expr.eval_rename]
  rfl

theorem formula' [Fintype X] [Fintype T] [Fintype S] [Fintype Q] (K : Type) [Field K]
    (ρ : T → D) (π : D →* Q) (hs : Function.Surjective (π.comp (load S n ρ))) :
    bettiOne K (π.comp (load S n ρ)).ker + Fintype.card Q =
      Module.finrank K (Expr.sol S (Expr.trans K (π ∘ ρ))) +
      Fintype.card (Translators S n) * Fintype.card Q + 1 := by
  rw [← sol_eq S n]
  apply formula (realize S n K (π ∘ ρ)) _ _ hs
  · intro x
    simp [load_left]
  · rintro (t|d) <;> simp [load_right,extend]

end Construction

open Construction

variable {p : ℕ} [hp : Fact p.Prime] (n : ℕ)

abbrev GroupOf (p n : ℕ) := PresentedGroup (rels (system p) n)

def assign (r : ℕ) (b w u v : ℤ_[p]) : GroupOf p n →* Target p :=
  load (system p) n (marking r b w u v)

theorem onto (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :
    Function.Surjective ((Target.red M).comp (assign n r b w u v)) := by
  intro g
  obtain ⟨i,j,e⟩ := generated g
  let x : GroupOf p n := .of (.inr (.inl (letters p false).vert))
  let y : GroupOf p n := .of (.inr (.inl (letters p false).horiz))
  have A' : Target.red M (assign n r b w u v x) = a p M := by
    simp [x,assign,load_right,extend,letters,Target.red,marking,a]
  have H' : Target.red M (assign n r b w u v y) = h p M := by
    simp [y,assign,load_right,extend,letters,Target.red,marking,h]
  exact ⟨x^i * y^j,by rw [map_mul,map_pow,map_pow,MonoidHom.comp_apply,
    MonoidHom.comp_apply,A',H',e]⟩

theorem dense (r : ℕ) (b w u v : ℤ_[p]) : DenseRange (assign n r b w u v) :=
  Target.dense_of_surjective _ (onto n r b w u v)

theorem finite_formula [Fintype (system p)] (K : Type) [Field K]
    (r : ℕ) (b w u v : ℤ_[p]) (M : ℕ) :
    bettiOne K ((Target.red M).comp (assign n r b w u v)).ker + p^M * p^M =
      total K r b w u v M + Fintype.card (Translators (system p) n) * (p^M * p^M) + 1 := by
  have E := formula' (system p) n K (marking r b w u v) (Target.red M) (onto n r b w u v M)
  rw [regular_rank,card_G] at E
  exact E

theorem group_limit (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) (y : ℤ_[p])
    (hl : Tendsto (fun m => 1 + (total K r b w u v (m+4) : ℤ_[p])) atTop (𝓝 y)) :
    Tendsto (fun m => (bettiOne K ((Target.red m).comp (assign n r b w u v)).ker : ℤ_[p]))
      atTop (𝓝 y) := by
  let : Fintype (system p) := (system_finite p).fintype
  let d (m : ℕ) := (bettiOne K ((Target.red m).comp (assign n r b w u v)).ker : ℤ_[p])
  have e : Tendsto (fun m => d (m+4) - (1 + (total K r b w u v (m+4) : ℤ_[p])))
      atTop (𝓝 0) := by
    apply tends_of_residues
    intro m
    have hz : (p : ZMod (p^m))^(m+4) = 0 := by
      rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    have E := congrArg (fun z : ℕ => (z : ZMod (p^m))) (finite_formula n K r b w u v (m+4))
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow,hz,mul_zero,
      add_zero] at E
    simp only [d,map_sub,map_add,map_natCast,E,map_one,add_comm,sub_self,map_zero]
  apply (tendsto_add_atTop_iff_nat 4).mp
  simpa only [sub_add_cancel,zero_add] using e.add hl

end PadicBetti.Covers
