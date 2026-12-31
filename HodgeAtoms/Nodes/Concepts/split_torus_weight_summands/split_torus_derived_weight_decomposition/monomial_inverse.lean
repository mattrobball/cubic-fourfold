module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support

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

/-- On the derived category of the product of a split torus and a stack, the actions of a torus
monomial and of its inverse compose to the identity. -/
theorem derivedUnitAction_splitTorusMonomial_mul_inv {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S)
    (hP : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (M : DerivedCategory.{u + 1} (DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)) :
    derivedUnitAction (splitTorusMonomialMultiplication Y χ) M ≫
      derivedUnitAction (splitTorusMonomialMultiplication Y (χ⁻¹ : TauCeti.SplitTorus.characterGroup (Fin r))) M = 𝟙 M := by
  let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
  let i : StackInGroupoids.Hom P P := Pseudofunctor.StrongTrans.id P.toSchPseudofunctor
  have : (dmStackDerivedPullback i hP hP).Faithful :=
    Functor.Faithful.of_iso (dmDerivedPullbackIdentityIso P hP).symm
  apply (dmStackDerivedPullback i hP hP).map_injective
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id]
  refine (congrArg₂ (· ≫ ·) (dmStackDerivedPullback_map_splitTorusMonomial Y hP hP i χ M)
    (dmStackDerivedPullback_map_splitTorusMonomial Y hP hP i (χ⁻¹ : TauCeti.SplitTorus.characterGroup (Fin r)) M)).trans ?_
  refine (derivedUnitAction_comp _).symm.trans ?_
  have hneg : (((χ⁻¹ : TauCeti.SplitTorus.characterGroup (Fin r))) : Fin r → ℤ) = -(χ : Fin r → ℤ) := by
    funext j
    rfl
  rw [hneg]
  refine (congrArg (fun c => derivedUnitAction c _)
    (dmMonomialEndo_mul_neg _ (χ : Fin r → ℤ)).1).trans ?_
  exact derivedUnitAction_id _

end HodgeAtoms
