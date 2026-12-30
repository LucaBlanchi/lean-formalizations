module

public import Proofs.Fano

/-! A clean conditional on the parity of two bits. The two query
sectors are the opposite eigenspaces of a single swap. -/
@[expose] public section
noncomputable section
namespace ParityComposition
open Finset
open scoped Classical
variable {W A : Type} [Fintype W] [Fintype A] {q : ℕ}

def Gate.negate (G : Gate W) : Gate W :=
  ⟨-G.act,fun u v => by simp [inner];exact G.preserve _ _⟩

theorem Gate.negate_twice (M : Gate W) (hM : ∀ u,M.act (M.act u) = u) (u : Vec W) :
    M.negate.act (M.negate.act u) = u := by simp [Gate.negate,hM]

def pairOracle (i j : A) (M : Gate W) (hM : ∀ v,M.act (M.act v) = v) : Oracle A W :=
  (conditional i M hM).join (conditional j M.negate (M.negate_twice hM)) (by
    intro l m v
    by_cases h : i = l <;>by_cases e : j = m <;>simp [conditional,h,e]
    rw [negative_eq,negative_eq]
    simp [Gate.negate,hM,sub_eq_add_neg,add_comm])

theorem pairOracle_step (i j : A) (M : Gate W) (hM : ∀ v,M.act (M.act v) = v)
    (x : Cube A) (v : Vec W) : (pairOracle i j M hM).step x v =
      sign (x j) • (if Bool.xor (x i) (x j) then M.act v else v) := by
  rw [pairOracle,Oracle.join_step,conditional_step,conditional_step]
  cases x i <;>cases x j <;>simp [Gate.negate,hM]

theorem switch_pair (i j : A) (a : Vec W) (f g : Cube A → Bool)
    (hf : Clean W a q f) (hg : Clean W a q g) :
    Clean (Bool × W) (tensor (basis false) a) (q+2)
      (fun x => if Bool.xor (x i) (x j) then g x else f x) := by
  obtain ⟨V,hV,hv⟩ := hf
  obtain ⟨U,hU,hu⟩ := hg
  let R (b : Bool) := if b then U else V
  have hR : ∀ b, Circuit A W q (R b) := by intro b;cases b;exact hV;exact hU
  let P := pairOracle i j (swap W) swap_twice
  have h := ((Circuit.start.query P).append (bundled R hR)).query P
  rw [add_comm 1] at h
  refine ⟨_,h,fun x => ?_⟩
  have eq (b : Bool) : bundle R x (tensor (basis b) a) =
      sign (if b then g x else f x) • tensor (basis b) a := by
    ext ⟨c,j⟩
    change R c x (basis b c • a) j = _
    by_cases e : c=b
    · subst c;cases b <;>simp [basis,R,hu,hv,tensor]
    obtain ⟨G,hG⟩ := (hR c).gate x
    rw [hG];simp [basis,e,tensor]
  have es : (swap W).act (tensor (basis false) a) = tensor (basis true) a := by
    ext ⟨c,j⟩;cases c <;> simp [swap,tensor,basis]
  obtain ⟨G,hG⟩ := (bundled R hR).gate x
  have lin (c : ℝ) (u : Vec (Bool × W)) : bundle R x (c • u) = c • bundle R x u := by
    rw [hG,hG,map_smul]
  unfold P
  rw [pairOracle_step,pairOracle_step,lin]
  cases hx : Bool.xor (x i) (x j)
  · simp only [hx,Bool.false_eq_true,ite_false,eq,smul_smul,← mul_assoc,sign_mul,one_mul]
  simp only [hx,↓reduceIte,es,eq,map_smul]
  rw [← es,swap_twice,smul_smul,sign_mul,one_smul]

end ParityComposition
