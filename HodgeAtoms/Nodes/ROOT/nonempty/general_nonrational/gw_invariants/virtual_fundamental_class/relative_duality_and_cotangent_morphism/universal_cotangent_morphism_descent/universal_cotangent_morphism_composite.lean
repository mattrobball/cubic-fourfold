module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Algebra.Category.Grp.Zero

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Push the relative differential forward against the shifted dualizing line, use the
inverse projection morphism, and contract against the trace. -/
@[blueprint "universal_cotangent_morphism_composite"]
def universalCotangentMorphismComposite
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A H Lᵤ : D[U]) (Lₘ : D[M]) (d : A ⟶ Lᵤ)
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ) [IsIso c]
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)] :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H) ⟶ Lₘ :=
  let φ := inducedEtaleRingedToposMorphism π hM hU
  let R : D[U] ⥤ D[M] := unboundedTotalDirectImage φ
  let L : D[M] ⥤ D[U] := dmStackDerivedPullback π hM hU
  let step₁ : A ⊗ H ⟶ H ⊗ L.obj Lₘ :=
    (β_ A H).hom ≫ (H ◁ (d ≫ inv c))
  let step₂ : R.obj (H ⊗ L.obj Lₘ) ⟶ R.obj H ⊗ Lₘ :=
    @inv _ _ _ _ _ hγ
  let step₃ : R.obj H ⊗ Lₘ ⟶ Lₘ := (trace ▷ Lₘ) ≫ (λ_ Lₘ).hom
  R.map step₁ ≫ step₂ ≫ step₃


end HodgeAtoms.Stack
