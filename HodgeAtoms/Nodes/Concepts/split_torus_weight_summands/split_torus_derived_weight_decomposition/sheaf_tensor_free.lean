module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free

/-!
# The group algebra sheaf tensor: the coproduct decomposition

The group algebra sheaf `𝒪_Y[Λ]` is a coproduct of copies of the structure-sheaf unit
indexed by the split torus character group. Tensoring it on either side with a sheaf of
modules is the coproduct of copies of that module.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

variable {S : Scheme.{u}}
variable (r : ℕ) (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
variable (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)

/-- Tensoring a sheaf of modules on the right with a fixed module sheaf preserves coproducts:
the braiding moves it to the left-tensor, a left adjoint in the closed monoidal category. -/
theorem tensorRight_preservesColimitsOfShape
    {X : StackInGroupoids.{u}} (I : Type (u + 1))
    (H : DifferentialStackModules X) :
    PreservesColimitsOfShape (Discrete I) (tensorRight H) := by
  have h : tensorLeft H ≅ tensorRight H :=
    NatIso.ofComponents (fun X => BraidedCategory.braiding H X)
      (fun {X Y} f => BraidedCategory.braiding_naturality_right H f)
  exact preservesColimitsOfShape_of_natIso h

/-- The group algebra sheaf tensor `𝒪_Y[Λ] ⊗ H` is a coproduct of copies of `H` indexed
by the split torus character group. -/
noncomputable def sheafTensorGroupAlgebraIso
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    groupAlgebraSheaf (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X r ⊗ H ≅
      ∐ (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) => H) := by
  let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  let R' := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  haveI : PreservesColimitsOfShape (Discrete I) (tensorRight H) :=
    tensorRight_preservesColimitsOfShape I H
  exact (isColimitOfPreserves (tensorRight H)
      (SheafOfModules.isColimitFreeCofan (R := R') I)).coconePointsIsoOfNatIso
    (coproductIsCoproduct _) (Discrete.natIso fun _ => λ_ H)

/-- The inclusion of the `χ`-summand of `A ⊗ H`. -/
def groupAlgebraTensorIncl
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    H ⟶ groupAlgebraSheaf (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X r ⊗ H :=
  (λ_ H).inv ≫ (groupAlgebraCoordIncl (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X r χ ▷ H)

/-- The inclusion of the `χ`-summand of `K ⊗^L A'`. -/
def derivedTensorGroupAlgebraIncl
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    K ⟶ K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) 0).obj
        (groupAlgebraSheaf (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X r) :=
  (ρ_ K).inv ≫ (K ◁ ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso (StackOver.ofSlice Y.val
    Y.property.1 Y.property.2).X).hom ≫
    (DerivedCategory.singleFunctor (DifferentialStackModules
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) 0).map
        (groupAlgebraCoordIncl (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X r χ)))

end HodgeAtoms
