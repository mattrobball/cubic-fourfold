module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.sheaf_tensor_free
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coordinate_coefficient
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

open scoped Classical in
/-- Reading a coefficient of a transpose identified by the projection formula. -/
theorem monomialTranspose_coefficient {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (α : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (hm : (λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H) ≫
      (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hX hZ).homEquiv H ((dmModulePullback p hX hZ).obj H) α) :
    (dmModulePullbackAdj p hX hZ).homEquiv H ((dmModulePullback p hX hZ).obj H) α ≫
      (pf.moduleProjectionIso H hH).hom ≫ groupAlgebraCoordApply (X := X) r H χ =
        if ψ = χ then 𝟙 H else 0 := by
  rw [← hm, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact groupAlgebraCoordApply_incl (X := X) r H ψ χ

end HodgeAtoms
