module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_transpose
public section
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1



/-- The coefficient at `χ` of a section of the direct image of the pullback of `H`, read through
projection-formula data for the group algebra. -/
noncomputable def projectionFormulaCoefficient {U M : StackInGroupoids.{u}} (r : ℕ)
    (p : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)) (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hM hU)).obj
      ((dmModulePullback p hM hU).obj H) ⟶ H :=
  (pf.moduleProjectionIso H hH).hom ≫ groupAlgebraCoordApply (X := M) r H χ

/-- The module part of projection-formula data for the group algebra carries the basis vector `χ`
to the transpose of multiplication by the function `m χ`. -/
def ProjectionFormulaMatches {U M : StackInGroupoids.{u}} (r : ℕ)
    (p : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r))
    (m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))) : Prop :=
  ∀ (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H) (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
    (λ_ H).inv ≫ (groupAlgebraCoordIncl M r χ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H)
        ((λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
          (m χ ▷ (dmModulePullback p hM hU).obj H) ≫ (λ_ ((dmModulePullback p hM hU).obj H)).hom)

open scoped Classical in
/-- Reading the coefficient `χ` of the transpose of multiplication by `m ψ` gives the Kronecker
delta. -/
theorem ProjectionFormulaMatches.coefficient {U M : StackInGroupoids.{u}} {r : ℕ}
    {p : StackInGroupoids.Hom U M} {hM : IsDeligneMumford M} {hU : IsDeligneMumford U}
    {pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)}
    {m : TauCeti.SplitTorus.characterGroup (Fin r) →
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)) ⟶
        SheafOfModules.unit (ringCatSheaf (structureSheafCommRing U.toSchPseudofunctor)))}
    (h : ProjectionFormulaMatches r p hM hU pf m) (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H)
        ((λ_ ((dmModulePullback p hM hU).obj H)).inv ≫
          (m ψ ▷ (dmModulePullback p hM hU).obj H) ≫ (λ_ ((dmModulePullback p hM hU).obj H)).hom) ≫
      projectionFormulaCoefficient r p hM hU pf H hH χ = if ψ = χ then 𝟙 H else 0 :=
  monomialTranspose_coefficient r p hM hU pf H hH _ ψ χ (h H hH ψ)

/-- The weight projector is the transpose followed by the coefficient. -/
theorem dmModuleWeightProjectorOfProjFormula_eq_coefficient {U M : StackInGroupoids.{u}} (r : ℕ)
    (p : StackInGroupoids.Hom U M) (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (pf : StackProjectionFormulaData p hM hU (groupAlgebraSheaf M r)) (H : DifferentialStackModules M)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) H)
    (α : (dmModulePullback p hM hU).obj H ⟶ (dmModulePullback p hM hU).obj H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    dmModuleWeightProjectorOfProjFormula r p hM hU pf H hH α χ =
      (dmModulePullbackAdj p hM hU).homEquiv H ((dmModulePullback p hM hU).obj H) α ≫
        projectionFormulaCoefficient r p hM hU pf H hH χ := by
  rw [dmModuleWeightProjectorOfProjFormula_def, dmModuleCoactionOfProjFormula_def,
    dmModuleCoaction_def, Category.assoc]
  rfl

/-- The projection-formula data of the split torus, at the written projection. -/
noncomputable def splitTorusStackProjectionFormula {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X) :
    StackProjectionFormulaData (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ) (groupAlgebraSheaf Z.X r) :=
  splitTorusProjectionFormula r Z hZ

/-- The projection formula of the split torus matches the basis vectors with the monomials. -/
theorem splitTorusStackProjectionFormula_matches {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X) :
    ProjectionFormulaMatches r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)
      (splitTorusStackProjectionFormula r Z hZ) (fun χ => splitTorusMonomialMultiplication Z χ) := by
  have h := (moduleFormulaMatchesMonomials_iff (splitTorusProjectionFormula r Z hZ)).mp
      (isMonomialNormalized_moduleFormulaMatchesMonomials
        (splitTorusProjectionFormula_isMonomialNormalized r Z hZ))
  exact h

/-- The written form is the projection-formula data of the split torus. -/
theorem splitTorusStackProjectionFormula_eq {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X) :
    splitTorusStackProjectionFormula r Z hZ = splitTorusProjectionFormula r Z hZ := by
  rfl

end HodgeAtoms
