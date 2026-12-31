module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.weight_list

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false
variable {k : Type} [Field k]
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "Q" X:max => (stackActionQuotient G (X).stack (X).action).X

/-- A constant rank presentation with positive twists gives a moving weight
presentation by negating the list of characters. -/
theorem exists_movingWeightBundle_const_neg (X : AffineEquivariantDMStack k 1)
    {Z : StackInGroupoids.{0}} (p : StackInGroupoids.Hom (Q X) Z)
    (B : StackFiniteLocallyFreeModule (Q X)) :
    (∃ (l : List (Fin 1 →₀ ℤ)) (n : ℕ) (E : StackFiniteLocallyFreeModule Z),
      (∀ χ ∈ l, χ ≠ 0) ∧ (∀ x, ∀ t : x.base, (E.pullback x).rank t = n) ∧
      ∃ C : StackFiniteLocallyFreeModule (Q X),
        Nonempty ((stackFiniteLocallyFree_biprod B C).carrier ≅
          ((l.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p E)
            (stackFiniteLocallyFree_pullback (stackActionQuotientForget G X.stack X.action).left
              (torusCharacterLine (splitTorusOverSpecIso k (ULift.{0} (Fin 1))).symm
                (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) i)))).foldr
              stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero (Q X))).carrier)) →
    ∃ (l : List (Fin 1 →₀ ℤ)) (n : ℕ) (E : StackFiniteLocallyFreeModule Z),
      (∀ χ ∈ l, χ ≠ 0) ∧ (∀ x, ∀ t : x.base, (E.pullback x).rank t = n) ∧
      ∃ C : StackFiniteLocallyFreeModule (Q X),
        Nonempty ((stackFiniteLocallyFree_biprod B C).carrier ≅
          (movingWeightBundle X p l fun _ => E).carrier) := by
  intro h
  refine h.elim fun l hh => hh.elim fun n hh => hh.elim fun E hh => hh.elim fun hl hh =>
    hh.elim fun hr hh => hh.elim fun C hi => ⟨l.map Neg.neg, n, E, ?_, hr, C, ?_⟩
  · intro χ hχ
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hχ
    exact neg_ne_zero.mpr (hl i hi)
  · rw [movingWeightBundle_const_eq]
    simp only [neg_neg]
    exact hi

end HodgeAtoms
