module

public import Proofs.Doubling

@[expose] public noncomputable section

namespace ProfiniteFibres.Higman

open Monoid Doubling

def middle (i : Bool) : Z →* BS := if i then gen a else gen b
def outside (i : Bool) : Z →* BS := if i then gen b else gen a

lemma middle_inj (i : Bool) : Function.Injective (middle i) := by
  cases i; exact inject_b; exact inject_a

lemma separate (i : Bool) (x y : Z) (h : outside i x = middle i y) : x = 1 := by
  cases i
  · exact (independent _ _ h).1
  · exact (independent _ _ h.symm).2

abbrev W := PushoutI (G:=Family BS) middle
abbrev port (i : Bool) : BS →* W := PushoutI.of (G:=Family BS) (φ:=middle) i

def poles : PairZ →* W := CoprodI.lift (branch middle outside)

lemma poles_inj : Function.Injective poles := embedded_pair middle outside middle_inj separate

lemma pole_eval (i : Bool) (x : Z) :
    poles (CoprodI.of (i:=i) x) = port i (outside i x) := by
  simp [poles,branch,port]

def swapped : PairZ →* W := CoprodI.lift (M:=Family Z) (fun i => branch middle outside (!i))

lemma swap_eval (i : Bool) (x : Z) :
    swapped (CoprodI.of (i:=i) x) = port (!i) (outside (!i) x) := by
  simp [swapped,branch,port]

lemma swapped_inj : Function.Injective swapped := by
  let f : PairZ →* PairZ := CoprodI.lift (M:=Family Z) (fun i => CoprodI.of (M:=Family Z) (i:= !i))
  have hf : f.comp f = MonoidHom.id _ := by
    apply CoprodI.ext_hom; intro i; apply MonoidHom.ext
    intro x; cases i <;> simp [f]
  have hi : Function.Injective f :=
    Function.LeftInverse.injective (show Function.LeftInverse f f from fun x => DFunLike.congr_fun hf x)
  have he : swapped = poles.comp f := by
    apply CoprodI.ext_hom; intro i; apply MonoidHom.ext
    intro x; simp [f,swap_eval,pole_eval]
  rw [he]; exact poles_inj.comp hi

lemma link : port false b = port true a := by
  let e : Z := .ofAdd 1
  have he := (PushoutI.of_apply_eq_base (G:=Family BS) middle false e).trans
    (PushoutI.of_apply_eq_base (G:=Family BS) middle true e).symm
  change port false (gen b e) = port true (gen a e) at he
  simpa [e,gen] using he

abbrev H := Glue poles swapped

abbrev l : W →* H := Glue.left poles swapped
abbrev r : W →* H := Glue.right poles swapped

def x := l (port false a)
def y := l (port false b)
def z := r (port false a)
def u := r (port false b)

lemma bottom : z = l (port true b) := by
  let e : Z := .ofAdd 1
  have he := Glue.identify poles swapped (CoprodI.of (i:=true) e)
  rw [pole_eval,swap_eval] at he
  change l (port true (gen b e)) = r (port false (gen a e)) at he
  simpa [e,gen,z] using he.symm

lemma top : x = r (port true b) := by
  let e : Z := .ofAdd 1
  have he := Glue.identify poles swapped (CoprodI.of (i:=false) e)
  rw [pole_eval,swap_eval] at he
  change l (port false (gen a e)) = r (port true (gen b e)) at he
  simpa [e,gen,x] using he

lemma law (f : BS →* H) : f b * f a * (f b)⁻¹ = f a ^ 2 := by
  rw [← map_inv,← map_mul,← map_mul,rule,map_pow]

lemma xy : y*x*y⁻¹=x^2 := law (l.comp (port false))
lemma yz : z*y*z⁻¹=y^2 := by rw [bottom,y,link]; exact law (l.comp (port true))
lemma zu : u*z*u⁻¹=z^2 := law (r.comp (port false))
lemma ux : x*u*x⁻¹=u^2 := by rw [top,u,link]; exact law (r.comp (port true))

lemma x_inf : Function.Injective (zpowersHom H x) := by
  have h₁ : Function.Injective l :=
    PushoutI.of_injective (diagram_inj poles_inj swapped_inj) false
  have h₂ : Function.Injective (port false) := PushoutI.of_injective (G:=Family BS) middle_inj false
  intro i j he
  apply inject_a; apply h₂; apply h₁
  simpa [x,gen] using he

end ProfiniteFibres.Higman
