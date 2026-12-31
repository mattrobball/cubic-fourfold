module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.kinjective_computation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_qcoh
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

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
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X))
        (stackIdentity_isRepresentable X) a n).1.2))

local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (CechSheaf X hX a)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- The unbounded total derived direct image of the class of a complex does not depend,
up to isomorphism, on the chosen derived category of the source. -/
private theorem unboundedTotalDirectImage_Q_obj_iso_of_instances
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u}} {S : Sheaf K CommRingCat.{u}}
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    (i₁ i₂ : HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S)))
    [hAdd : (Sheaf.moduleDirectImage φ).Additive]
    (Y : CochainComplex (SheafOfModules.{u} (ringCatSheaf S)) ℤ) :
    Nonempty ((@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₁ _ hAdd).obj
        ((@DerivedCategory.Q _ _ _ i₁).obj Y) ≅
      (@unboundedTotalDirectImage _ _ _ _ _ _ _ _ φ i₂ _ hAdd).obj
        ((@DerivedCategory.Q _ _ _ i₂).obj Y)) := by
  obtain ⟨_, _, I, i, hi, hI, h₁⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ i₁ _ Y
  obtain ⟨_, _, _, _, _, _, h₂⟩ := @kinjective_computation _ _ _ _ _ _ _ _ φ i₂ _ Y
  obtain ⟨_, c₁, _⟩ := h₁ I i hi hI
  obtain ⟨_, c₂, _⟩ := h₂ I i hi hI
  exact ⟨c₁ ≪≫ c₂.symm⟩

/-- For a compatible presentation, the total-site cotangent complex is isomorphic to
the derived pullback of its derived direct image along the Čech augmentation. -/
@[blueprint "relative_dm_cotangent_descent_comparison"]
theorem relativeDmCotangentDescentComparison
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (A : RelativeDmCotangentPresentation f) (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))] :
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack
      (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX
    let F := ringedToposTotalLeftPullback (SmallSheaf X) (CechSheaf X hX A.source) ε
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    let M := RelativeDmCotangentPresentation.cotangentObject hX hS A
    Nonempty (K ≅ F.obj M) := by
  intro cellF d ε F K M
  have := _root_.Child1 ε
  let G := unboundedTotalDirectImage ε
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj
  -- the cohomology sheaves of `K` are quasi-coherent on the total site
  have hqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent (CechRing X hX A.source)
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj K) :=
    relativeDmCotangentTotal_cohomology_isQuasicoherent A hX hS
  -- descent along the augmentation for bounded-above quasi-coherent complexes
  have hcounit : IsIso (adj.counit.app K) :=
    relativeCechQuasicoherentCounitIso hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) A.source hX K 0
      (ringedToposCotangentComplex_isLE (Ringed d)) hqc adj
  -- `M` is the derived direct image of `K`, for any choice of derived category
  have hM : Nonempty (G.obj K ≅ M) :=
    unboundedTotalDirectImage_Q_obj_iso_of_instances ε _ _ _
  obtain ⟨e⟩ := hM
  exact ⟨(asIso (adj.counit.app K)).symm ≪≫ F.mapIso e⟩

end HodgeAtoms.Stack
