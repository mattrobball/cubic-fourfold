module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Precomposing the target differential by any arrow precomposes the trace
composite by the direct image of that arrow tensored with the dualizing object. -/
theorem bigJFixed_trace_precomp
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H Lᵤ : D[U]) (Lₘ : D[M]) (α : A ⟶ A') (d : A' ⟶ Lᵤ)
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ) [IsIso c]
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)] :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map (α ▷ H) ≫
      universalCotangentMorphismComposite π hU hM A' H Lᵤ Lₘ d c trace =
      universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ (α ≫ d) c trace := by
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def]
  rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← Category.assoc (α ▷ H),
    BraidedCategory.braiding_naturality_left, Category.assoc (β_ A H).hom,
    ← MonoidalCategory.whiskerLeft_comp, Category.assoc α]
end HodgeAtoms.Stack
