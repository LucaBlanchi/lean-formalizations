module

public import Proofs.Obstruction

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary
open Classical
variable {A M : Type} [CommGroup A] [AddCommGroup M] {n : ℕ}
variable {f g : Raw (Pair A) M}

lemma along (hp : Pure (n+1) g) (hi : Fixed g) (he : d g = 0) (m : ℤ) :
    Exact n (res (B A) (S m g) - res (B A) g) := by
  have hh : Pure n (H g) := hp.step_down _ _
  have hx : S m (res (P A) (res (B A) g)) = res (P A) (res (B A) g) :=
    (hi.down.restr _).slide _
  refine ⟨res (B A) (S m (H g) - H g),((hh.res _).sub hh).res _,
    ((hi.homotopy.shift m).sub hi.homotopy).down,show (0:M)-0=0 from sub_zero _,?_⟩
  change d (res _ _) = _
  rw [← res_d,map_sub,← S_d,H_eq he]
  simp only [map_sub,hx,sub_sub_sub_cancel_right]

def shifted (m : ℕ) (f : Raw (Pair A) M) :=
  res (B A) (S m (H f) - H f)

lemma edge_count (hf : Cycle (n+1) f) (m : ℕ) :
    Exact n (shifted m f - m • edge f) := by
  obtain ⟨hp,hi,he⟩ := cycle_defect hf
  induction m with
  | zero =>
    rw [shifted,Nat.cast_zero,S_zero,sub_self,map_zero,zero_smul,sub_zero]
    exact Exact.zero
  | succ m ih =>
    have hh := along hp hi he m
    convert ih.add hh using 1
    rw [edge,shifted,shifted,defect,Nat.cast_succ,S_add,succ_nsmul]
    simp only [map_sub]
    abel

variable (m : ℕ)
def raised (m : ℕ) (f : Raw A M) := res (powMonoidHom m) f

lemma H_raised (f : Raw (Pair A) M) : H (raised m f) = raised m (H f) := by
  unfold H raised
  rw [k_res,res_k]
  have he : (powMonoidHom (α:=Pair A) m) ∘ stay = stay ∘ (powMonoidHom m) := by
    funext x; ext <;> simp [stay]
  rw [he]; rfl

lemma restrict_raised (g : Raw (Pair A) M) :
    res (B A) (raised m g) = raised m (res (B A) g) := by
  rw [raised,raised,res_res,res_res]
  congr 2


lemma edge_raised (f : Raw (Pair A) M) : edge (raised m f) = raised m (shifted m f) := by
  rw [edge,defect,H_raised,shifted,← restrict_raised]
  unfold raised S
  congr 1
  rw [map_sub,res_res,res_res]
  have h : (powMonoidHom (α:=Pair A) m) ∘ slide 1 = slide m ∘ (powMonoidHom m) := by
    funext x
    ext <;> simp [slide,mul_pow]
  rw [h]

lemma edge_difference (f g : Raw (Pair A) M) :
    edge (f - m • g) = edge f - m • edge g := by
  simp only [edge,defect,map_sub,map_nsmul,nsmul_sub]
  abel

end ProfiniteFibres.Ordinary
