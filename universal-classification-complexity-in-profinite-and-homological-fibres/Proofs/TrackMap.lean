module

public import Proofs.Track

@[expose] public noncomputable section

namespace ProfiniteFibres.Machine
open Classical
namespace Track
open Multiplicative SemidirectProduct
variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

variable (f : Port A B) (s : A →+ ℤ × ℤ) (b : Bool)

def forward : Multiplicative A →* Multiplicative (Ax B) :=
  AddMonoidHom.toMultiplicative (f.lin.prod s)

def send : FreeGroup A →* W B := FreeGroup.lift fun x =>
  q (f x) * (if b then δ B (s x) else 1)

@[simp] lemma send_of (x : A) :
    send f s b (FreeGroup.of x) = q (f x) * (if b then δ B (s x) else 1) :=
  FreeGroup.lift_apply_of

def embed : Domain A →* World B :=
  SemidirectProduct.map (send f s b) (forward f s) (by
    intro x
    ext y
    simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,shift_of,send_of,map_mul,
      slide_q,map_add,add_assoc]
    change _ = q (f.lin x.toAdd + f y) * _
    cases b <;> simp [forward])

def forget : W B →* FreeGroup B :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ => 1))

lemma forget_send (x : FreeGroup A) : forget (send f s b x) = FreeGroup.map f x := by
  have e : forget.comp (send f s b) = FreeGroup.map f := by
    ext y
    cases b <;> simp [forget,δ,q,r,l]
  exact DFunLike.congr_fun e x

lemma injective : Function.Injective (embed f s b) := by
  intro x y he
  refine SemidirectProduct.ext ?_ ?_
  · have eq : send f s b x.left = send f s b y.left :=
      congrArg (fun z : World B => z.left) he
    exact FreeGroup.map_injective f.one_one (by rw [← forget_send f s b,eq,forget_send])
  · exact Multiplicative.toAdd.injective (f.inj
      (congrArg (fun z : World B => z.right.toAdd.1) he))

lemma embed_inr (v : Multiplicative A) :
    embed f s b (inr v) = inr (forward f s v) := by simp [embed]

lemma embed_zero : embed f s b (inl (FreeGroup.of 0)) =
    inl (q f.off * if b then δ B 0 else 1) := by
  simp [embed]

end Track

end ProfiniteFibres.Machine
