module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cone_degree_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDmOfSquare_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relative_dm_cotangent_total_homology_epi_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.relativeCotangentAugmentation_homology_totalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.algebraicCechTotal_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.simplicial_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.represented_smooth_cech_module_pullback_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeDmCotangentModulePullback_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_quasicoherent_counit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

/-!
# The cotangent comparison of a 2-cartesian square on the test stack
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- Let `L ⊣ G` be adjoint functors between derived categories such that `L` is computed on homology
by a faithful functor, and let `κ : A ⟶ B` be a map between objects at which the counit is
invertible, with `A` in degrees at most `0`. If `κ` is an epimorphism on homology in degrees above
`-2` and a monomorphism in degrees above `-1`, then `G A` is in degrees at most `0` and `G κ` has
the same two properties. -/
theorem rightAdjoint_homology_epi_mono_of_counit
    {L : DerivedCategory D ⥤ DerivedCategory C} {G : DerivedCategory C ⥤ DerivedCategory D}
    (adj : L ⊣ G) {Φ : D ⥤ C} [Φ.Faithful] [Φ.PreservesZeroMorphisms]
    (e : ∀ i : ℤ,
      L ⋙ DerivedCategory.homologyFunctor C i ≅ DerivedCategory.homologyFunctor D i ⋙ Φ)
    {A B : DerivedCategory C} (κ : A ⟶ B)
    (hA : IsIso (adj.counit.app A)) (hB : IsIso (adj.counit.app B)) (hle : A.IsLE 0)
    (h : (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor C i).map κ)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor C i).map κ))) :
    (G.obj A).IsLE 0 ∧
      (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor D i).map (G.map κ))) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor D i).map (G.map κ))) :=
  ⟨isLE_of_adjunction_counit adj 0 e hA hle,
    fun i hi => (homology_epi_mono_of_adjunction_counit adj i (e i) κ hA hB).1
      (Functor.reflectsEpimorphisms_of_faithful _) (h.1 i hi),
    fun i hi => (homology_epi_mono_of_adjunction_counit adj i (e i) κ hA hB).2
      (Functor.reflectsMonomorphisms_of_faithful _) (h.2 i hi)⟩

end General

set_option backward.isDefEq.respectTransparency false in
/-- For a map of relative Deligne-Mumford cotangent presentations whose test source `X'` is
Deligne-Mumford, the total derived pullback of the cotangent complex of the first presentation to
the chart nerve of `X'` lies in degrees at most `0`, and the counit of the augmentation of that nerve
is invertible at it. -/
theorem cotangentSourcePullback_counit_isIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X') (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX A.source))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X' hX'.isAlgebraicStack A'.source))))] :
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let p := relativeCechSquareSourceMap hX hX'.isAlgebraicStack (𝟙 _) (𝟙 _)
      (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable X') g g cellX
      A.source A'.source P.sourceMap P.sourceComm
    let d := relativeCechSquareSourceMap hS hX (𝟙 _) (𝟙 _)
      (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f cellF
      A.base A.source A.chartMap A.chartComm
    let ε := relativeCotangentAugmentation hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
      (stackIdentity_isRepresentable X') A'.source hX'
    let KA := (Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)).obj
      (ringedToposCotangentComplex.{u + 1} (Ringed d))
    KA.IsLE 0 ∧ IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _
      ε).derivedAdj.counit.app KA) := by
  intro cellX cellF p d ε KA
  have hKle : KA.IsLE 0 :=
    (Sheaf.ringedToposTotalLeftPullback_structures _ _ (Ringed p)).2.1 0 _
      (ringedToposCotangentComplex_isLE.{u + 1} (Ringed d))
  have hKqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X' hX'.isAlgebraicStack A'.source)))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj KA) := by
    have h := simplicialDerivedPullback_isQuasicoherent_cohomology p
      (ringedToposCotangentComplex.{u + 1} (Ringed d))
      (relativeCotangentTotal_cohomology_isQuasicoherent_algebraic A hX hS)
      (fun k n φ => representedSmoothCech_modulePullback_exact X hX A.source k n φ)
      (fun k n φ => representedSmoothCech_modulePullback_exact X' hX'.isAlgebraicStack
        A'.source k n φ)
    exact fun i => h i
  exact ⟨hKle, relativeCechQuasicoherentCounitIso hX'.isAlgebraicStack (𝟙 X'.toSchPseudofunctor)
    (stackIdentity_isRepresentable X') A'.source hX' KA 0 hKle hKqc _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `ε` be the augmentation of the chart nerve of a smooth atlas of a Deligne-Mumford stack, and
let `κ : K ⟶ L` be a map of derived objects on the nerve at which the counit of `ε` is invertible,
with `K` in degrees at most `0`. If `κ` is an epimorphism on homology in degrees above `-2` and a
monomorphism in degrees above `-1`, then the total direct image of `K` is in degrees at most `0` and
that of `κ` has the same two properties. -/
theorem augmentationDirectImage_homology_epi_mono
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y) (a : SmoothAtlas Y.toSchPseudofunctor)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech Y hY.isAlgebraicStack a))))]
    {K L : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech Y hY.isAlgebraicStack a))))} (κ : K ⟶ L)
    (hK : IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _
      (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable Y) a hY)).derivedAdj.counit.app K))
    (hL : IsIso ((Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _
      (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable Y) a hY)).derivedAdj.counit.app L))
    (hle : K.IsLE 0)
    (h : (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map κ)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map κ))) :
    let F := unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack
      (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) a hY)
    (F.obj K).IsLE 0 ∧
      (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map (F.map κ))) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map (F.map κ))) := by
  have hfaith := relativeDmCotangentModulePullback_faithful hY a
  have hadd := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
    (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) a hY)).choose
  exact rightAdjoint_homology_epi_mono_of_counit
    (Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _
      (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
        (stackIdentity_isRepresentable Y) a hY)).derivedAdj
    (fun i => (relativeCotangentAugmentation_homologyFunctor_totalLeftPullback hY a i).some)
    κ hK hL hle h

set_option backward.isDefEq.respectTransparency false in
/-- For a map of relative Deligne-Mumford cotangent presentations over a 2-cartesian square of
algebraic stacks whose source `X'` is Deligne-Mumford, the comparison on `X'` from the descended
pullback of the cotangent complex of `f` to that of `f'` has source in degrees at most `0`; it is an
epimorphism on homology in degrees at least `-1` and a monomorphism on homology in degrees at least
`0`. -/
@[blueprint "cotangent_pullback_to_dm_homology_epi_mono"]
theorem cotangentPullbackToDm_homology_epi_mono
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsAlgebraicStack X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    let k := P.cotangentPullbackToDm hX hX' hS hS'
    k.1.IsLE 0 ∧
      (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map k.2)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map k.2)) := by
  let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X hX A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X' hX'.isAlgebraicStack A'.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  letI := derivedSheafLocallySmall R₂
  letI : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  have hκ := relativeDmCotangentTotalBaseChange_homology_epi_mono hcart P hX hX'.isAlgebraicStack
    hS hS'
  have hcA := cotangentSourcePullback_counit_isIso P hX hX' hS
  have hcB := relativeDmCotangentDescent_counit_isIso A' hX' hS'
  exact augmentationDirectImage_homology_epi_mono hX' A'.source _ hcA.2 hcB hcA.1 hκ

set_option backward.isDefEq.respectTransparency false in
/-- For a 2-cartesian square of algebraic stacks whose source is Deligne-Mumford, the comparison of
relative cotangent complexes on the source has its own source in degrees at most `0`; it is an
epimorphism on homology in degrees at least `-1` and a monomorphism on homology in degrees at least
`0`. -/
theorem cotangentPullbackToDmOfSquare_homology_epi_mono
    {X S Y Z : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (hY : IsDeligneMumford Y) (hZ : IsAlgebraicStack Z)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (q : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ q ≫ h) (hcart : HodgeAtoms.IsTwoCartesianWithCell p h g q γ)
    (A : RelativeDmCotangentPresentation p) (B : RelativeDmCotangentPresentation q)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))] :
    let k := cotangentPullbackToDmOfSquare (Y := Y) (Z := Z) hX hS hY hZ p q g h γ A B
    k.1.IsLE 0 ∧
      (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map k.2)) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map k.2)) := by
  let H := relativeDmCotangentCommonRefinement A B g h γ
  let P := H.choose_spec.1.some
  have hP := cotangentPullbackToDm_homology_epi_mono hcart P hX hY hS hZ
  rw [cotangentPullbackToDmOfSquare_eq]
  refine ⟨hP.1, fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := hP.2.1 i hi
    dsimp only
    rw [Functor.map_comp]
    exact epi_comp' h1 inferInstance
  · have h1 := hP.2.2 i hi
    dsimp only
    rw [Functor.map_comp]
    exact mono_comp' h1 inferInstance

end HodgeAtoms.Stack
