module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_unit_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

local notation "SmallSheaf" X:max =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "EtaleRing" X:max =>
  ringCatSheaf (SmallSheaf X)

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure sheaf of the total small étale site of the Čech presentation. -/
local notation "CechSheaf" X:max hX:max a:max =>
  SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.2))

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)

set_option backward.isDefEq.respectTransparency false in
/-- Cohomological descent along the smooth Čech presentation for bounded-above complexes
with quasi-coherent cohomology: the derived adjunction unit is invertible. -/
@[blueprint "relative_dm_cotangent_descent_unit_iso"]
theorem relativeDmCotangentUnitIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))]
    (M : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing X)))
    (n : ℤ) (hM : M.IsLE n)
    (hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (EtaleRing X)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj M)) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX
    let F := ringedToposTotalLeftPullback (SmallSheaf X) (CechSheaf X hX A.source) ε
    letI := _root_.Child1 ε
    let G := unboundedTotalDirectImage ε
    ∀ adj : F ⊣ G, IsIso (adj.unit.app M) := by
  intro ε F G
  letI := _root_.Child1 ε
  intro adj
  exact relativeCechQuasicoherentUnitIso hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) A.source hX M n hM hqc adj

end HodgeAtoms.Stack
