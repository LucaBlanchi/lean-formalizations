module

public import Proofs.TwistQuot
public import Proofs.TwistCode

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
variable {G D E M N : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] {ρ : Act G M} {σ : Act G N}
  {p : G →* D} {q : G →* E} {u : E →* D} {F H : Mix D G M} {n : ℕ}

variable (ρ : Act G M) (m : ℕ)

abbrev Env (M : Type) [AddCommGroup M] (m : ℕ) := DoubleDual M × Chars (Modulo M m)

def envAct : Act G (Env M m) where
  toFun g := (op (second ρ) g).prodMap (op (charsShiftAct (onMod ρ m)) g)
  map_one' := by unfold op; rw [map_one,map_one]; rfl
  map_mul' x y := by rw [op_mul,op_mul]; rfl

def incl (M : Type) [AddCommGroup M] (m : ℕ) : M →+ Env M m :=
  (evDual M).prod ((mark _).comp (modOut M m))

lemma incl_inter : Inter ρ (envAct ρ m) (incl M m) := fun _ => rfl

lemma incl_inj (h : Separates M m) : Function.Injective (incl M m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply h
  · intro f; exact DFunLike.congr_fun (congrArg Prod.fst hx) f
  apply CharacterModule.eq_zero_of_character_apply
  intro c; exact congrFun (congrArg Prod.snd hx) c

lemma env_eq {a : G} (h : ρ a = 1) : envAct ρ m a = 1 := by
  have hh : onMod ρ m a = 1 := induced_eq ρ _ _ h
  change (both (op ρ a)).prodMap (charsShift (op (onMod ρ m) a)) = _
  unfold op; rw [h,hh]; rfl

def envMap (M Z : Type) [AddCommGroup M] [AddCommGroup Z] :
    Module.End ℤ M × ((Z →+ Z) →₀ ℤ) →+
      ((DoubleDual M × Chars Z) →+ (DoubleDual M × Chars Z)) :=
  AddMonoidHom.mk' (fun y => (dualMap M y.1).prodMap
    (Finsupp.linearCombination ℤ charsShift y.2)) (by
      intro a b; rw [Prod.fst_add,Prod.snd_add,map_add,map_add]
      ext x <;> rfl)

lemma env_code [AddGroup.FG M] (hm : m ≠ 0) : Nonempty (Code (envAct ρ m)) := by
  have : Module.Finite ℤ M := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Finite (Modulo M m) := mod_finite M hm
  let Z := Modulo M m
  have : Finite (Z →+ Z) := Finite.of_injective _ (DFunLike.coe_injective (F:=Z →+ Z))
  let W := Module.End ℤ M × ((Z →+ Z) →₀ ℤ)
  refine ⟨{ W := W, X := Env M m, f := envMap M Z, b := AddMonoidHom.id _,
            onto := Function.surjective_id, spans := ?_ }⟩
  intro g
  refine ⟨⟨(op ρ g).toIntLinearMap,Finsupp.single (op (onMod ρ m) g) 1⟩,?_⟩
  intro x
  simp only [envMap,AddMonoidHom.mk'_apply,Finsupp.linearCombination_single,one_smul]
  rfl

end ProfiniteFibres.Ordinary.Twisted
