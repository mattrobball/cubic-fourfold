module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cech_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.api
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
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

/-- Descend the base-changed Čech cotangent to the matching stack along
a commuting triangle of nerves over the prestable source. -/
theorem bigJFixed_chart_unit
    {Q D C X S : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom Q D} {γ : StackInGroupoids.Hom D C}
    {w : StackInGroupoids.Hom X S}
    (hQ : IsDeligneMumford Q) (hD : IsAlgebraicStack D) (hC : IsAlgebraicStack C)
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {R : RelativeDmCotangentPresentation q} {G : RelativeDmCotangentPresentation (q.vcomp γ)}
    (W : StackCotangentTransitivityForComposite q γ hQ hD hC R G)
    (B : RelativeDmCotangentPresentation w) (z : StackInGroupoids.Hom Q X)
    (l : representedSmoothCech Q hQ.isAlgebraicStack R.source ⟶
      representedSmoothCech X hX.isAlgebraicStack B.source)
    (p : representedSmoothCech X hX.isAlgebraicStack B.source ⟶
      representedSmoothCech D hD R.base)
    (hl : l ≫ p = presentationCechMap hQ hD R) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) B.source hX
    let ε' := relativeCotangentAugmentation hQ.isAlgebraicStack (𝟙 Q.toSchPseudofunctor)
      (stackIdentity_isRepresentable Q) R.source hQ
    let a := smoothAtlasCechMap γ hD hC G.base R.base W.chartComparison.baseMap W.chartComparison.baseComm
    ∀ (_ : (ringedToposTotalLeftPullback _ _ ε').obj
          ((dmStackDerivedPullback z hX hQ).obj (B.cotangentObject hX hS)) ≅
        (ringedToposTotalLeftPullback _ _ (Ringed l)).obj
          ((ringedToposTotalLeftPullback _ _ ε).obj (B.cotangentObject hX hS)))
      (_ : (ringedToposTotalLeftPullback _ _ (Ringed p)).obj
        (ringedToposCotangentComplex.{1} (Ringed a)) ≅
          ringedToposCotangentComplex.{1} (Ringed (presentationCechMap hX hS B))),
    Nonempty ((dmStackDerivedPullback z hX hQ).obj (B.cotangentObject hX hS) ≅ W.pullback) := by
  intro ε ε' a e i
  let K := B.cotangentObject hX hS
  let M := (dmStackDerivedPullback z hX hQ).obj K
  let A := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  let L := ringedToposTotalLeftPullback _ _ (Ringed l)
  let N := ringedToposCotangentComplex.{1} (Ringed (presentationCechMap hX hS B))
  let c := (derivedPullbackDirectImageAdjunction.{1} _ _ ε).derivedAdj.counit.app N
  have hc : IsIso c := relativeDmCotangentDescent_counit_isIso B hX hS
  have hu : IsIso (A.unit.app M) := relativeDmCotangentUnitIso R hQ hD M 0
    (dmStackDerivedPullback_isLE_zero z hX hQ K (relativeDmCotangent_isLE B hX hS))
    (stacksTag08F4DerivedPullbackQcoh z hX hQ K
      (relativeDmCotangent_cohomology_isQuasicoherent B hX hS)) A
  obtain ⟨j⟩ := bigJFixed_uncut_cech l p _ hl (ringedToposCotangentComplex.{1} (Ringed a))
  obtain ⟨k,_⟩ := exists_cechDerivedPullbackToDm_iso hQ hD R a
  let r := smoothPullbackToCotangentPullback hQ hD hC R G W.chartComparison W.atlasLift
  have hr : IsIso r := smoothPullbackToCotangentPullback_isIso hQ hD hC R G W.chartComparison W.atlasLift
  rw [W.pullback_eq]
  exact ⟨asIso (A.unit.app M) ≪≫ (unboundedTotalDirectImage ε').mapIso
    (e ≪≫
      L.mapIso (asIso c ≪≫ i.symm) ≪≫ j) ≪≫ k ≪≫ (asIso r).symm⟩

/-- A single augmented square gives the comparison used by descent. -/
theorem bigJFixed_cech_descent
    {Q D C X S : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom Q D} {γ : StackInGroupoids.Hom D C}
    {w : StackInGroupoids.Hom X S}
    (hQ : IsDeligneMumford Q) (hD : IsAlgebraicStack D) (hC : IsAlgebraicStack C)
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {R : RelativeDmCotangentPresentation q} {G : RelativeDmCotangentPresentation (q.vcomp γ)}
    (W : StackCotangentTransitivityForComposite q γ hQ hD hC R G)
    (B : RelativeDmCotangentPresentation w) (z : StackInGroupoids.Hom Q X)
    (l : representedSmoothCech Q hQ.isAlgebraicStack R.source ⟶
      representedSmoothCech X hX.isAlgebraicStack B.source)
    (p : representedSmoothCech X hX.isAlgebraicStack B.source ⟶
      representedSmoothCech D hD R.base)
    (hl : l ≫ p = presentationCechMap hQ hD R) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) B.source hX
    let ε' := relativeCotangentAugmentation hQ.isAlgebraicStack (𝟙 Q.toSchPseudofunctor)
      (stackIdentity_isRepresentable Q) R.source hQ
    let η := inducedEtaleRingedToposMorphism z hX hQ
    let a := smoothAtlasCechMap γ hD hC G.base R.base W.chartComparison.baseMap W.chartComparison.baseComm
    ∀ (_ : RingedToposMorphism.Iso (ε.comp (Ringed l)) (η.comp ε'))
      (_ : (ringedToposTotalLeftPullback _ _ (Ringed p)).obj
        (ringedToposCotangentComplex.{1} (Ringed a)) ≅
          ringedToposCotangentComplex.{1} (Ringed (presentationCechMap hX hS B))),
    Nonempty ((dmStackDerivedPullback z hX hQ).obj (B.cotangentObject hX hS) ≅ W.pullback) := by
  intro ε ε' η a e i
  exact bigJFixed_chart_unit hQ hD hC hX hS W B z l p hl
    ((ringedToposDerivedPullbackSquareIso.{1} ε ε' η (Ringed l) e).app _) i

/-- A second refinement of the matching atlas is harmless. The square
over the identity is compared by the derived pullback identity iso. -/
theorem bigJFixed_refined_descent
    {Q D C X S : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom Q D} {γ : StackInGroupoids.Hom D C}
    {w : StackInGroupoids.Hom X S}
    (hQ : IsDeligneMumford Q) (hD : IsAlgebraicStack D) (hC : IsAlgebraicStack C)
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    {R : RelativeDmCotangentPresentation q} {G : RelativeDmCotangentPresentation (q.vcomp γ)}
    (W : StackCotangentTransitivityForComposite q γ hQ hD hC R G)
    (B : RelativeDmCotangentPresentation w) (z : StackInGroupoids.Hom Q X)
    (a₀ : SmoothAtlas Q.toSchPseudofunctor)
    (m : representedSmoothCech Q hQ.isAlgebraicStack R.source ⟶
      representedSmoothCech Q hQ.isAlgebraicStack a₀)
    (l : representedSmoothCech Q hQ.isAlgebraicStack a₀ ⟶
      representedSmoothCech X hX.isAlgebraicStack B.source)
    (p : representedSmoothCech X hX.isAlgebraicStack B.source ⟶
      representedSmoothCech D hD R.base)
    (hl : (m ≫ l) ≫ p = presentationCechMap hQ hD R) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) B.source hX
    let ε' := relativeCotangentAugmentation hQ.isAlgebraicStack (𝟙 Q.toSchPseudofunctor)
      (stackIdentity_isRepresentable Q) R.source hQ
    let ε₀ := relativeCotangentAugmentation hQ.isAlgebraicStack (𝟙 Q.toSchPseudofunctor)
      (stackIdentity_isRepresentable Q) a₀ hQ
    let ι := inducedEtaleRingedToposMorphism (𝟙 Q.toSchPseudofunctor) hQ hQ
    let η := inducedEtaleRingedToposMorphism z hX hQ
    let a := smoothAtlasCechMap γ hD hC G.base R.base W.chartComparison.baseMap W.chartComparison.baseComm
    ∀ (_ : RingedToposMorphism.Iso (ε.comp (Ringed l)) (η.comp ε₀))
      (_ : RingedToposMorphism.Iso (ε₀.comp (Ringed m)) (ι.comp ε'))
      (_ : (ringedToposTotalLeftPullback _ _ (Ringed p)).obj
        (ringedToposCotangentComplex.{1} (Ringed a)) ≅
          ringedToposCotangentComplex.{1} (Ringed (presentationCechMap hX hS B))),
    Nonempty ((dmStackDerivedPullback z hX hQ).obj (B.cotangentObject hX hS) ≅ W.pullback) := by
  intro ε ε' ε₀ ι η a e e₀ i
  let K := B.cotangentObject hX hS
  let M := (dmStackDerivedPullback z hX hQ).obj K
  let V := ringedToposTotalLeftPullback _ _ ε'
  let L := ringedToposTotalLeftPullback _ _ (Ringed m)
  obtain ⟨j⟩ := bigJFixed_uncut_cech m l (m ≫ l) rfl
    ((ringedToposTotalLeftPullback _ _ ε).obj K)
  exact bigJFixed_chart_unit hQ hD hC hX hS W B z (m ≫ l) p hl
    (V.mapIso ((dmDerivedPullbackIdentityIso Q hQ).app M).symm ≪≫
      (ringedToposDerivedPullbackSquareIso.{1} ε₀ ε' ι (Ringed m) e₀).app M ≪≫
      L.mapIso ((ringedToposDerivedPullbackSquareIso.{1} ε ε₀ η (Ringed l) e).app K) ≪≫ j) i

end HodgeAtoms.Stack
