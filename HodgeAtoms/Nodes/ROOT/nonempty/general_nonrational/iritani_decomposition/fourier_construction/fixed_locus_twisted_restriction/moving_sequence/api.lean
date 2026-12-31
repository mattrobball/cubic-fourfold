module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The moving sequence predicate unfolds to the rank clauses and the
short exact sequence clause on every test. -/
theorem bigJFixedMovingSequence_def (X : AffineEquivariantDMStack ℂ 1)
    {Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stackActionQuotient T X.stack X.action).X Z)
    {Idx : Type} (l : List Idx) (V : Idx → StackFiniteLocallyFreeModule Z)
    (d : Idx → ℕ) (χ : Idx → ULift (Fin 1) →₀ ℤ)
    (E B : StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
    (e b : ℕ) :
    bigJFixedMovingSequence X p l V d χ E B e b =
      (let W := fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback p (V i))
        (stackFiniteLocallyFree_pullback
          (stackActionQuotientForget T X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))
      let A := (l.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
      (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = d i) ∧
        e = (l.map d).sum + b ∧
        ∀ (Y : StackOver (Spec (CommRingCat.of ℂ))) (_ : IsSeparatedDMFiniteType Y)
            (q : StackInGroupoids.Hom Y.X (stackActionQuotient T X.stack X.action).X),
          let P := stackFiniteLocallyFree_pullback q A
          let Q := stackFiniteLocallyFree_pullback q E
          let R := stackFiniteLocallyFree_pullback q B
          ∃ (f : stackFiniteLocallyFree_toEtale P ⟶ stackFiniteLocallyFree_toEtale Q)
            (g : stackFiniteLocallyFree_toEtale Q ⟶ stackFiniteLocallyFree_toEtale R)
            (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact) := by
  rfl

end HodgeAtoms
