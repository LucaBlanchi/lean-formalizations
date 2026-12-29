module

public import Proofs.Bridge
public import Proofs.Invisible

@[expose] public noncomputable section

namespace PadicBetti.Covers.Bridge

open Classical Affine

variable {p m N : ℕ} [hp : Fact p.Prime] {K : Type} [Field K]
  {Q R : Type} [Group Q] [Fintype Q] [Group R] [Fintype R]
  (B : Bridge p m N Q) (C : Bridge p m N R)
  (r : ℕ) (b w u v : ℤ_[p])

def images (N r : ℕ) (b w u v : ℤ_[p]) := Target.red N ∘ marking r b w u v

def op (K : Type) [Field K] (r : ℕ) (b w u v : ℤ_[p]) :=
  Expr.trans K (B.out ∘ images N r b w u v)

omit [Fintype Q] in
theorem marked (c : Bool) :
    Marks (B.op K r b w u v) (shift K (B.out (a p N))) (shift K (B.out (h p N))) p
      (letters p c) (powers (if c then w else b) (if c then u else b) (if c then v else b) N) := by
  have E (t : Tokens p) : B.op K r b w u v t = shift K (B.out (images N r b w u v t)) := rfl
  constructor
  · simp [E,images,letters,marking,Target.red,h]
  · simp [E,images,letters,marking,Target.red,a]
  · rw [E,shift_pow,← map_pow,a_pow]
    simp [images,letters,marking,Target.red]
  · intro i
    rw [E,shift_pow,← map_pow,a_pow]
    simp only [images,Function.comp_apply,letters,marking,Target.red,MonoidHom.coe_mk,
      OneHom.coe_mk,map_zero,powers_reduce]

variable [NeZero (p : K)]

theorem divisible (j : ℕ) (c : Bool) :
    p^m ∣ Module.finrank K (Letters.hidden (script p j c) (letters p c) (B.op K r b w u v)) := by
  have : NeZero ((p^N:ℕ) : K) := ⟨by rw [Nat.cast_pow]; exact pow_ne_zero _ (NeZero.ne _)⟩
  apply Letters.hidden_dvd (B.marked r b w u v c) _
    (period_shift _ (n:=p^N) (by rw [← map_pow,a_period,map_one]))
    (period_shift _ (n:=p^N) (by rw [← map_pow,h_period,map_one]))
  · rw [shift_pow]
    apply shift_dvd B.via B.through
    rw [map_pow,B.vertical,← pow_mul,mul_comm,pow_mul,a_period,one_pow]
  · exact shift_dvd B.via B.through _ (by rw [B.vertical,a_period])
  · exact shift_dvd B.via B.through _ (by rw [B.horizontal,h_period])

variable {d : ℕ} (hB : Period (B.out (a p N)) (B.out (h p N)) d)
  (hC : Period (C.out (a p N)) (C.out (h p N)) d)

include hB hC

theorem readout_same {X : Type} (S : Set (Expr X (Tokens p))) (x : X) (c : Bool)
    (hf : Letters.diff (letters p c).horiz (Expr.atom x) ∈ S) :
    Module.finrank K (LinearMap.range (Expr.readout S (B.op K r b w u v) x)) =
      Module.finrank K (LinearMap.range (Expr.readout S (C.op K r b w u v) x)) := by
  have := B.ker_unit K
  have := C.ker_unit K
  apply Expr.readout_rank_eq B.out C.out B.onto C.onto _ _ generated d hB hC
  have H : images N r b w u v (letters p c).horiz = h p N := by
    simp [images,letters,marking,Target.red,h]
  rw [← H]
  exact Expr.fixed_of_row S _ _ _ hf

theorem gate_same (i : Fin (p^4)) :
    Module.finrank K (Expr.sol (gateRows i) (B.op K r b w u v)) =
      Module.finrank K (Expr.sol (gateRows i) (C.op K r b w u v)) := by
  have E := readout_same (K:=K) B C r b w u v hB hC (gateRows i) () false (by simp [gateRows])
  rw [op,op,Expr.unit_rank,Expr.unit_rank] at E
  exact E

theorem block_same (j : ℕ) (c : Bool) :
    (Module.finrank K (Expr.sol ((letters p c).rows (script p j c)) (B.op K r b w u v)) :
      ZMod (p^m)) =
    (Module.finrank K (Expr.sol ((letters p c).rows (script p j c)) (C.op K r b w u v)) :
      ZMod (p^m)) := by
  let S := (letters p c).rows (script p j c)
  let x := Letters.primary (script p j c)
  have E := readout_same (K:=K) B C r b w u v hB hC S x c (Set.mem_insert _ _)
  have H (U : Bridge p m N Q) := LinearMap.finrank_range_add_finrank_ker
    (Expr.readout S (U.op K r b w u v) x)
  have H' := LinearMap.finrank_range_add_finrank_ker (Expr.readout S (C.op K r b w u v) x)
  have Z (D : Type) [Group D] [Fintype D] (U : Bridge p m N D) :
      (Module.finrank K (LinearMap.ker (Expr.readout S (U.op K r b w u v) x)) : ZMod (p^m)) =
        0 := (ZMod.natCast_eq_zero_iff _ _).mpr (U.divisible r b w u v j c)
  rw [← H B,← H',Nat.cast_add,Nat.cast_add,Z _ B,Z _ C,E]

theorem same :
    (Module.finrank K (Expr.sol (system p) (B.op K r b w u v)) : ZMod (p^m)) =
    (Module.finrank K (Expr.sol (system p) (C.op K r b w u v)) : ZMod (p^m)) := by
  rw [system,Expr.stack_rank,Expr.stack_rank,Nat.cast_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  rintro ((i|j)|e) _
  · exact congrArg Nat.cast (gate_same B C r b w u v hB hC i (K:=K))
  · exact block_same B C r b w u v hB hC j.1.val false
  · exact block_same B C r b w u v hB hC 1 true

end PadicBetti.Covers.Bridge
