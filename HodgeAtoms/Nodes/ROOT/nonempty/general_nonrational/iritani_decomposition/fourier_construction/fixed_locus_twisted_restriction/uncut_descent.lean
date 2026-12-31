module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh

public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An isomorphism over a square of augmented Čech nerves descends
to a pullback isomorphism of shifted source terms. Only their shifted
amplitudes are used for the descent units. -/
theorem bigJFixed_uncut_descent
    {X Y B : StackInGroupoids.{0}} {g : StackInGroupoids.Hom X B}
    {f : StackInGroupoids.Hom Y B}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (τ : StackInGroupoids.Hom Y X)
    (G : RelativeDmCotangentPresentation g) (F : RelativeDmCotangentPresentation f)
    (p : representedSmoothCech Y hY.isAlgebraicStack F.source ⟶
      representedSmoothCech X hX.isAlgebraicStack G.source)
    (K : DerivedCategory (DifferentialStackModules X))
    (L : DerivedCategory (DifferentialStackModules Y))
    (hK : PerfectAmplitudeComplex X hX (K⟦(1 : ℤ)⟧))
    (hL : PerfectAmplitudeComplex Y hY (L⟦(1 : ℤ)⟧)) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let η := inducedEtaleRingedToposMorphism τ hX hY
    ∀ (_ : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε'))
      (_ : (ringedToposTotalLeftPullback _ _ (Ringed p)).obj
        ((ringedToposTotalLeftPullback _ _ ε).obj K) ≅
        (ringedToposTotalLeftPullback _ _ ε').obj L),
      Nonempty ((dmStackDerivedPullback τ hX hY).obj (K⟦(1 : ℤ)⟧) ≅ L⟦(1 : ℤ)⟧) := by
  intro ε ε' η e i
  let U := ringedToposTotalLeftPullback _ _ ε
  let V := ringedToposTotalLeftPullback _ _ ε'
  let P := ringedToposTotalLeftPullback _ _ (Ringed p)
  let : U.CommShift ℤ := (ringedToposTotalLeftPullback_structures _ _ ε).1.choose
  let : V.CommShift ℤ := (ringedToposTotalLeftPullback_structures _ _ ε').1.choose
  let : P.CommShift ℤ := (ringedToposTotalLeftPullback_structures _ _ (Ringed p)).1.choose
  let M := (dmStackDerivedPullback τ hX hY).obj (K⟦(1 : ℤ)⟧)
  have hM := perfectAmplitudeComplex_dmPullback τ hX hY hK
  let A := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  have u := relativeDmCotangentUnitIso F hY hB M 0 (perfectAmplitudeComplex_isLE_zero hY M hM)
    (perfectAmplitudeComplex_qc_bounded hY M hM).1 A
  have v := relativeDmCotangentUnitIso F hY hB _ 0 (perfectAmplitudeComplex_isLE_zero hY _ hL)
    (perfectAmplitudeComplex_qc_bounded hY _ hL).1 A
  let j : V.obj M ≅ V.obj (L⟦(1 : ℤ)⟧) :=
    (ringedToposDerivedPullbackSquareIso.{1} ε ε' η (Ringed p) e).app _ ≪≫
    P.mapIso ((U.commShiftIso 1).app K) ≪≫ (P.commShiftIso 1).app _ ≪≫
    (shiftFunctor _ (1 : ℤ)).mapIso i ≪≫ ((V.commShiftIso 1).app _).symm
  exact ⟨asIso (A.unit.app M) ≪≫ (unboundedTotalDirectImage ε').mapIso j ≪≫
    (asIso (A.unit.app (L⟦(1 : ℤ)⟧))).symm⟩

end HodgeAtoms.Stack
