module
public import Proofs.RankSix
public import Proofs.Walk
@[expose] public section
noncomputable section
namespace Cheeger.Speed
open Finset Classical Filter

abbrev Label := Bool × Bool
def move (a : Label) : F := FreeGroup.mk [a]
def len (g : F) := g.toWord.length
def moves := univ.image move
def lazyMoves := insert (1:F) moves
def S := moves ×ˢ lazyMoves
def quotient : F × F →* F × Multiplicative C :=
  (MonoidHom.fst F F).prod (π.comp (MonoidHom.snd F F))

theorem front (a : Label) (g : F) :
    (move a*g).toWord = if g.toWord.head? = some (a.1,!a.2)
      then g.toWord.tail else a :: g.toWord :=
  FreeGroup.toWord_mk_mul_eq a.1 a.2 g

theorem single (a : Label) : (move a).toWord = [a] := by
  simpa using front a 1

theorem ne_one (a : Label) : move a ≠ 1 := by
  intro e
  have hh := single a
  simp [e] at hh

theorem inj : Function.Injective move := by
  intro a b e
  simpa [single] using congrArg FreeGroup.toWord e

theorem size : moves.card = 4 := by
  rw [moves,card_image_of_injective _ inj,card_univ]
  decide

theorem absent : (1:F) ∉ moves := by
  intro h; obtain ⟨a,_,e⟩ := mem_image.mp h; exact ne_one a e

theorem size_lazy : lazyMoves.card = 5 := by rw [lazyMoves,card_insert_of_notMem absent,size]

theorem size_S : S.card = 20 := by rw [S,card_product,size,size_lazy]

theorem has (a : Label) : move a ∈ moves := mem_image_of_mem _ (mem_univ _)

theorem inv_mem {g : F} (h : g ∈ moves) : g⁻¹ ∈ moves := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact has (a.1,!a.2)

theorem freePath (g : F) : Path moves (len g) g := by
  suffices hh : ∀ l : List Label, Path moves l.length (FreeGroup.mk l) by
    simpa [len,FreeGroup.mk_toWord] using hh g.toWord
  intro l
  induction l with
  | nil => exact .nil
  | cons a l ih => exact Path.step (has a) ih

theorem lower {n : ℕ} {g : F} (h : Path moves n g) : len g ≤ n := by
  induction h with
  | nil => simp [len]
  | @step n g s m _ ih =>
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    unfold len at *
    rw [front]
    split <;> simp <;> omega

theorem pathBound (g h : F) :
    ∃ n, Path S n (g,h) ∧ n ≤ max (len g) (len h) + 1 := by
  have a := freePath g
  have b : Path lazyMoves (len h) h := by
    exact (freePath h).map (MonoidHom.id F) (fun _ m => mem_insert_of_mem m)
  let k := (len h + 1 - len g)/2
  have m := has (false,false)
  exact ⟨_,(a.pad m (inv_mem m) k).pair (b.hold (mem_insert_self ..) (by unfold k; omega)),
    by unfold k; omega⟩

theorem mark : GoodMark S := by
  refine ⟨fun h => absent (mem_product.mp h).1,?_,?_⟩
  · rintro ⟨g,h⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    refine mem_product.mpr ⟨inv_mem a,?_⟩
    change h⁻¹ ∈ lazyMoves
    rcases mem_insert.mp b with e|e
    · change h = 1 at e; simp [e,lazyMoves]
    exact mem_insert_of_mem (inv_mem e)
  apply top_unique
  rintro ⟨g,h⟩ _
  obtain ⟨_,p,_⟩ := pathBound g h
  exact p.mem

end Cheeger.Speed
