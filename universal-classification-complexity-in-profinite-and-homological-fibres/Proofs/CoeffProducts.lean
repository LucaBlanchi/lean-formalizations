module

public import Proofs.CoeffProduct

@[expose] public noncomputable section

namespace ProfiniteFibres.Ordinary.Twisted
open Classical
def Products {G D M N P : Type} [Group G] [Group D]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] (p : G →* D)
    (ρ : Act D M) (σ : Act D N) (τ : Act D P) (b : M →+ N →+ P) :=
  (Pairing (ρ.comp p) (σ.comp p) (τ.comp p) b ↔ Pairing ρ σ τ b) ∧
  ∀ k n (f : Raw D M) (g : Raw D N),
    pre p (cup b k f g) = cup b k (pre p f) (pre p g) ∧
    (Pairing ρ σ τ b → Cyc (MonoidHom.id D) ρ k f → Cyc (MonoidHom.id D) σ n g →
      Cyc (MonoidHom.id D) τ (k+n) (cup b k f g) ∧
      (Bound (MonoidHom.id D) ρ k f ∨ Bound (MonoidHom.id D) σ n g →
        Bound (MonoidHom.id D) τ (k+n) (cup b k f g)))
variable {G D E M N P : Type} [Group G] [Group D] [Group E]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] {ρ : Act G M} {θ : Act D M}
  {p : G →* D} {s : G →* E} {u : E →* D} {n : ℕ}
variable {σ : Act G N} {τ : Act G P} {b : M →+ N →+ P}
  {f : Raw D M} {g : Raw D N} {k : ℕ}

lemma cup_cyc (hb : Pairing ρ σ τ b) (hf : Cyc p ρ k f) (hg : Cyc p σ n g) :
    Cyc p τ (k+n) (cup b k f g) := by
  apply (Reg.cup' hb hf.1 hg.1).cyc
  rw [leibniz _ _ _ _ hg.1.2.2,hf.eq,hg.eq]
  funext l; simp [cup]

lemma Reg.signed (hf : Reg p ρ k f) (z : ℤ) : Reg p ρ k (z • f) := by
  refine ⟨fun l hl => by simp [hf.1 _ hl],?_,by simp [hf.2.2]⟩
  intro a l
  change z • pre (p a * ·) f l = op ρ a (z • f l)
  rw [hf.2.1,map_zsmul]; rfl

lemma cup_bound (hb : Pairing ρ σ τ b) (hf : Cyc p ρ k f) (hg : Cyc p σ n g)
    (he : Bound p ρ k f ∨ Bound p σ n g) : Bound p τ (k+n) (cup b k f g) := by
  rcases he with ⟨x,hx,rfl⟩ | ⟨y,hy,rfl⟩
  · cases k with
    | zero =>
      refine ⟨0,Reg.zero,?_⟩
      rw [hx.vanish,dx_zero,dx_zero]; funext l; simp [cup]
    | succ k =>
      rw [Nat.succ_add]
      refine ⟨_,Reg.cup' hb hx hg.1,?_⟩
      change d _ = _
      rw [leibniz _ _ _ _ hg.1.2.2,hg.eq]
      funext l; simp [cup]; rfl
  cases n with
  | zero =>
    refine ⟨0,Reg.zero,?_⟩
    rw [hy.vanish,dx_zero,dx_zero]; funext l; simp [cup]
  | succ n =>
    refine ⟨_,(Reg.cup' hb hf.1 hy).signed ((-1:ℤ)^k),?_⟩
    change d _ = _
    rw [map_zsmul,leibniz _ _ _ _ hy.2.2,hf.eq,
      show cup b (k+1) (0 : Raw D M) y = 0 from funext (fun l => by simp [cup]),
      zero_add,← mul_smul,← mul_pow,neg_mul_neg,one_mul,one_pow,one_smul]; rfl

theorem products (p : G →* D) (hp : Function.Surjective p)
    (ρ : Act D M) (σ : Act D N) (τ : Act D P) (b : M →+ N →+ P) :
    Products p ρ σ τ b := by
  refine ⟨⟨?_,fun h a => h (p a)⟩,fun k n f g => ⟨pull_cup _ _ _ _ _,fun hb hf hg =>
    ⟨cup_cyc hb hf hg,cup_bound hb hf hg⟩⟩⟩
  intro h a; obtain ⟨x,rfl⟩ := hp a; exact h x

end ProfiniteFibres.Ordinary.Twisted
