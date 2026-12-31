module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle
import all HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The pullback of the zero finite locally free module on a stack to any test point is zero. -/
theorem stackFiniteLocallyFree_zero_pullback_obj_isZero {Z : StackInGroupoids.{u}}
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    IsZero (((stackFiniteLocallyFree_zero Z).pullback y).obj) :=
  (Scheme.Modules.isFiniteLocallyFree y.base).ι.map_isZero
    (isZero_zero (FiniteLocallyFreeSheaf y.base))

/-- The moving weight bundle is the foldr direct sum of its twisted pieces. -/
theorem movingWeightBundle_eq {k : Type u} [Field k] {r : ℕ}
    (X : AffineEquivariantDMStack k r) {Z : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).X Z)
    (characters : List (Fin r →₀ ℤ))
    (bundle : {χ // χ ∈ characters} → StackFiniteLocallyFreeModule Z) :
    movingWeightBundle X p characters bundle =
      (characters.attach.map fun χ => stackFiniteLocallyFree_tensor
        (stackFiniteLocallyFree_pullback p (bundle χ))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))) X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm
            (Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r))
              (-χ.val))))).foldr stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_zero _) := by
  rfl

end HodgeAtoms.Stack
