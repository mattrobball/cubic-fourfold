module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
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
/-- A normalized coordinate injection followed by a coefficient map
is the Kronecker delta. -/
theorem groupAlgebraCoordApply_incl {X : StackInGroupoids.{u}} (r : ℕ)
    (H : DifferentialStackModules X) (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H) ≫ groupAlgebraCoordApply (X := X) r H χ =
      if ψ = χ then 𝟙 H else 0 := by
  classical
  have : MonoidalPreadditive (DifferentialStackModules X) :=
    TauCeti.SheafOfModules.monoidalPreadditive (structureSheafCommRing X.toSchPseudofunctor)
  have hd : groupAlgebraCoordIncl X r ψ ≫ groupAlgebraCoordProj X r χ =
      if ψ = χ then 𝟙 _ else 0 := by
    rw [groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def, Sigma.ι_π]
    simp
  rw [groupAlgebraCoordApply_def, ← Category.assoc (groupAlgebraCoordIncl X r ψ ▷ H),
    ← MonoidalCategory.comp_whiskerRight, hd]
  split <;> simp

end HodgeAtoms
