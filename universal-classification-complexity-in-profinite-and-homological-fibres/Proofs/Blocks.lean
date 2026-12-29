module

public import Proofs.Intertwine

@[expose] public noncomputable section

namespace ProfiniteFibres

variable {V R W : Type} [CommGroup V] [Group R] [Group W]

def units (a : Bool) : V →* V × V :=
  if a then MonoidHom.inr V V else MonoidHom.inl V V

def proj (a : Bool) : V × V →* V :=
  if a then MonoidHom.snd V V else MonoidHom.fst V V

@[simp] lemma same (a : Bool) (x : V) : proj a (units a x) = x := by cases a <;> rfl

def block (T : V × V →* V × V) (i j : Bool) := (proj j).comp (T.comp (units i))

lemma column [Nontrivial V] {T : V × V →* V × V} (h : Function.Injective T) (i : Bool) :
    block T i false ≠ 1 ∨ block T i true ≠ 1 := by
  by_contra! h'
  obtain ⟨x,hx⟩ := exists_ne (1 : V)
  have he : T (units i x) = 1 :=
    Prod.ext (DFunLike.congr_fun h'.1 x) (DFunLike.congr_fun h'.2 x)
  exact hx (by simpa using congrArg (proj i) (h (he.trans (map_one T).symm)))

lemma row [Nontrivial V] [IsMulTorsionFree V] {T : V × V →* V × V}
    {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (h : ∀ a, ∃ b, T b = (a ^ k) ^ m) (j : Bool) :
    block T false j ≠ 1 ∨ block T true j ≠ 1 := by
  by_contra! h'
  obtain ⟨x,hx⟩ := exists_ne (1 : V)
  obtain ⟨⟨a,b⟩,he⟩ := h (units j x)
  have e : proj j (T (a,b)) = 1 := by
    have hh : (a,b) = units false a * units true b := by
      change (a,b) = (a,1) * (1,b)
      simp
    rw [hh,map_mul,map_mul]
    change block T false j a * block T true j b = 1
    simp [h'.1,h'.2]
  rw [he,map_pow,map_pow,same] at e
  exact hx (pow_left_injective hk ((pow_left_injective hm
    (e.trans (one_pow m).symm)).trans (one_pow k).symm))

lemma matching [Nontrivial V] [IsMulTorsionFree V] {T : V × V →* V × V}
    (hin : Function.Injective T)
    {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0) (h : ∀ a, ∃ b, T b = (a ^ k) ^ m) :
    (block T false false ≠ 1 ∧ block T true true ≠ 1) ∨
    (block T true false ≠ 1 ∧ block T false true ≠ 1) := by
  have hc := column hin false
  have hc' := column hin true
  have hr := row hk hm h false
  have hr' := row hk hm h true
  grind

def doubled (σ : R →* MulAut V) : R × R →* MulAut (V × V) where
  toFun p := MulEquiv.prodCongr (σ p.1) (σ p.2)
  map_one' := by apply MulEquiv.ext; rintro ⟨a,b⟩; simp; rfl
  map_mul' := by
    intro x y; apply MulEquiv.ext; rintro ⟨a,b⟩; simp; rfl

def side (f g : W →* R) (i : Bool) := if i then g else f

lemma units_eq (σ : R →* MulAut V) (p q : W →* R) (i : Bool) (w : W) (x : V) :
    units i (σ (side p q i w) x) = doubled σ (p w,q w) (units i x) := by
  cases i
  · change (_,1) = (_,σ (q w) 1)
    rw [map_one]; rfl
  · change (1,_) = (σ (p w) 1,_)
    rw [map_one]; rfl

lemma proj_eq (σ : R →* MulAut V) (p q : W →* R) (i : Bool) (w : W) (x : V × V) :
    proj i (doubled σ (p w,q w) x) = σ (side p q i w) (proj i x) := by
  cases i <;> rfl

def Rigid (σ : R →* MulAut V) :=
  ∀ (W : Type) [Group W] (p q : W →* R), p.range.FiniteIndex → q.range.FiniteIndex →
    ∀ T : V →* V, T ≠ 1 → (∀ w a, T (σ (p w) a) = σ (q w) (T a)) →
      ∃ c : R, ∀ w, q w = MulAut.conj c (p w)

end ProfiniteFibres
