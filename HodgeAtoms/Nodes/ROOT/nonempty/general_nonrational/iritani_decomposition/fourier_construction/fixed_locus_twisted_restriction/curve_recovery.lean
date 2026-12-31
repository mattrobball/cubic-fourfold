module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_restrict.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_on_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_baseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- Pulling the dual presentation of the obstruction morphism to the universal curve
and composing with the dual counit recovers the differential of its map. -/
def bigJFixed_curve_recovery
    {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]}
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    (Θ : DerivedCategory.Q.obj D.pot.resolution ≅ complexDual ((R*(π,D.hM,D.hU)).obj
      ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)))) : Prop :=
    let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c₀ := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm D.pot.presentation Q).val
    let V := (dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)
    ∃ (hbc : IsIso c₀) (hχ : IsIso (dualPullback D.hM D.hU π ((R*(π,D.hM,D.hU)).obj V))),
      pullbackToDual D.hU (SDM Y) D.F K ≫ complexDualMap ((adj(π,D.hM,D.hU)).counit.app V) ≫
        @inv _ _ _ _ (dualPullback D.hM D.hU π ((R*(π,D.hM,D.hU)).obj V)) hχ ≫
          (dmStackDerivedPullback π D.hM D.hU).map (Θ.inv ≫ D.pot.morphism) =
      (dmStackDerivedPullback D.F (SDM Y) D.hU).map φY.hom ≫
        (RelativeDmCotangentDescent (SDM Y) D.hU (SDM S).isAlgebraicStack D.hC
          (schemeStackMap y) ρ D.F D.h D.eF A Q).val ≫ @inv _ _ _ _ c₀ hbc

theorem bigJFixed_curve_recovery_iff
    {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {baseDim : ℤ} {M : StackOver S}
    {B C U : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {π : StackInGroupoids.Hom U M.X} {ρ : StackInGroupoids.Hom U C}
    {eComm : Cell(U, B; π.vcomp p, ρ.vcomp q)}
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]}
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    (Θ : DerivedCategory.Q.obj D.pot.resolution ≅ complexDual ((R*(π,D.hM,D.hU)).obj
      ((dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)))) :
    bigJFixed_curve_recovery D A φY Θ ↔
    let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c₀ := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm D.pot.presentation Q).val
    let V := (dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)
    ∃ (hbc : IsIso c₀) (hχ : IsIso (dualPullback D.hM D.hU π ((R*(π,D.hM,D.hU)).obj V))),
      pullbackToDual D.hU (SDM Y) D.F K ≫ complexDualMap ((adj(π,D.hM,D.hU)).counit.app V) ≫
        @inv _ _ _ _ (dualPullback D.hM D.hU π ((R*(π,D.hM,D.hU)).obj V)) hχ ≫
          (dmStackDerivedPullback π D.hM D.hU).map (Θ.inv ≫ D.pot.morphism) =
      (dmStackDerivedPullback D.F (SDM Y) D.hU).map φY.hom ≫
        (RelativeDmCotangentDescent (SDM Y) D.hU (SDM S).isAlgebraicStack D.hC
          (schemeStackMap y) ρ D.F D.h D.eF A Q).val ≫ @inv _ _ _ _ c₀ hbc := Iff.rfl

end HodgeAtoms.Stack
