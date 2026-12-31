module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.actFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback

/-!
# Pullback of the action of a torus monomial along a map over the torus
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- The derived pullback along a map of products with a split torus that does not change the torus
coordinate takes the action of a torus monomial to the action of the same monomial. -/
theorem dmStackDerivedPullback_map_monomial_of_actFst {S : Scheme.{u}} {r : ℕ}
    (Y Z : StackOver S)
    (hY : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (hZ : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (w : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (hw : w.vcomp (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase) =
      actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Y.toBase)
    (χ : Fin r → ℤ)
    (M : DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)) :
    (dmStackDerivedPullback w hZ hY).map
        (derivedUnitAction (splitTorusMonomialMultiplication Z χ) M) =
      derivedUnitAction (splitTorusMonomialMultiplication Y χ)
        ((dmStackDerivedPullback w hZ hY).obj M) := by
  let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
  let i : StackInGroupoids.Hom P P := Pseudofunctor.StrongTrans.id P.toSchPseudofunctor
  have : (dmStackDerivedPullback i hY hY).Faithful :=
    Functor.Faithful.of_iso (dmDerivedPullbackIdentityIso P hY).symm
  apply (dmStackDerivedPullback i hY hY).map_injective
  refine (congrArg (dmStackDerivedPullback i hY hY).map
    (dmStackDerivedPullback_map_splitTorusMonomial Z hZ hY w χ M)).trans ?_
  rw [hw]
  refine (dmStackDerivedPullback_map_derivedUnitAction i hY hY
    (dmModulePullback_map_dmMonomialEndo i hY hY _ χ (𝟙_ _)) _).trans ?_
  exact (dmStackDerivedPullback_map_splitTorusMonomial Y hY hY i χ _).symm

end HodgeAtoms
