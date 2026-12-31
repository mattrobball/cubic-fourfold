module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The inverse of the derived projection-formula isomorphism: swap, identify `A[0]` with
`Rπ_* 𝒪_U`, apply the projection morphism and remove the unit. -/
theorem StackProjectionFormulaData.derivedProjectionIso_inv {U M : StackInGroupoids.{u}}
    {π : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {A : DifferentialStackModules M}
    (pf : StackProjectionFormulaData π hM hU A)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules M)) (hK : IsDmSmallQcoh hM K) :
    (pf.derivedProjectionIso K hK).inv =
      (((β_ ((DerivedCategory.singleFunctor (DifferentialStackModules M) 0).obj A) K).inv ≫
          (pf.derivedDirectImageUnitIso.inv ⊗ₘ 𝟙 K)) ≫
        (Sheaf.canonicalProjectionMorphism
          (structureSheafCommRing M.toSchPseudofunctor)
          (structureSheafCommRing U.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism π hM hU)).1
            (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules U))) K) ≫
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map
        (λ_ ((dmStackDerivedPullback π hM hU).obj K)).hom := by
  rfl

end HodgeAtoms
