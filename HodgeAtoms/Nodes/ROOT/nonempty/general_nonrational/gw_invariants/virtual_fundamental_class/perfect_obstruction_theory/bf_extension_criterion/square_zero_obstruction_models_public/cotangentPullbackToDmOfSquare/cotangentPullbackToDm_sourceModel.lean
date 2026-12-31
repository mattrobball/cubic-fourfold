module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent.api.ofRingedTopos_eq_unboundedTotalDirectImage_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.adjunction_endpoint_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

set_option backward.isDefEq.respectTransparency false in
/-- Derived pullback between small étale sites preserves nonpositive objects. -/
private theorem dmStackDerivedPullback_preserves_isLE_zero
    {X X' : StackInGroupoids.{u}}
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    (L : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) (hLle : L.IsLE 0) :
    ((dmStackDerivedPullback g hX hX').obj L).IsLE 0 := by
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let adjg := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ φ).derivedAdj
  apply (DerivedCategory.TStructure.t.isLE_iff_orthogonal 0 1 (by decide)
    ((dmStackDerivedPullback g hX hX').obj L)).2
  intro N f₀ hN
  letI : N.IsGE 1 := hN
  have hGN : ((unboundedTotalDirectImage φ).obj N).IsGE 1 :=
    isGE_unboundedTotalDirectImage_obj φ N 1
  have hzero : (adjg.homEquiv L N) f₀ = 0 := by
    exact DerivedCategory.TStructure.t.zero_of_isLE_of_isGE
      (adjg.homEquiv L N f₀) 0 1 (by decide) hLle hGN
  exact (adjg.homEquiv L N).injective
    (hzero.trans
      (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE
        (adjg.homEquiv L N 0) 0 1 (by decide) hLle hGN).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The adjunction unit for the target presentation is invertible on the
pullback of the source cotangent object. -/
private theorem dmStackDerivedPullback_cotangentUnitIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    (A : RelativeDmCotangentPresentation f) (A' : RelativeDmCotangentPresentation f')
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X' hX'.isAlgebraicStack A'.source))))] :
    let idX' := (𝟙 X'.toSchPseudofunctor)
    let hIdX' := stackIdentity_isRepresentable X'
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let M := (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS)
    IsIso (((CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε').derivedAdj).unit.app M) := by
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let hIdX' := stackIdentity_isRepresentable X'
  let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
  let adjA' :=
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε').derivedAdj
  let L := A.cotangentObject hX hS
  have hLle : L.IsLE 0 := relativeDmCotangent_isLE A hX hS
  have hMle : ((dmStackDerivedPullback g hX hX').obj L).IsLE 0 :=
    dmStackDerivedPullback_preserves_isLE_zero g hX hX' L hLle
  have hLqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj L) := by
    intro i
    exact relativeDmCotangent_cohomology_isQuasicoherent A hX hS i
  have hMqc : ∀ i : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))
      ((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        ((dmStackDerivedPullback g hX hX').obj L)) := by
    intro i
    exact stacksTag08F4DerivedPullbackQcoh g hX hX' L hLqc i
  exact (relativeDmCotangentUnitIso A' hX' hS'
    ((dmStackDerivedPullback g hX hX').obj L) 0 hMle hMqc) adjA'

set_option backward.isDefEq.respectTransparency false in
/-- The descended source object for a presentation map is isomorphic to the
Čech source model, carrying the descended base-change map to the descended
ringed-topos comparison. -/
theorem sourceIso
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source))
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
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let Fp := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)
    let GB := unboundedTotalDirectImage ε'
    let adjA := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj
    let adjA' := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε').derivedAdj
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    let K' := ringedToposCotangentComplex.{u + 1} (Ringed d')
    let L := (unboundedTotalDirectImage ε).obj K
    let Gη := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ η
    let M := Gη.obj L
    let T := P.totalSquares hX hX' hS hS'
    let Hcech := P.totalCechRingedSquare
      hX.isAlgebraicStack hX'.isAlgebraicStack hS hS'
    let squareCell := T.2.choose_spec.choose_spec.choose
    let κ : Fp.obj K ⟶ ringedToposCotangentComplex.{u + 1} (Ringed d') :=
      ringedToposCotangentBaseChange.{u + 1}
        (Ringed d) (Ringed d') (Ringed q) (Ringed p) Hcech.choose_spec.choose
    ∃ i : M ≅ GB.obj (Fp.obj K),
      i.hom ≫ GB.map κ =
        ringedToposCotangentDescendedMap ε ε' η (Ringed p) (Ringed q) (Ringed d)
          (Ringed d') squareCell Hcech.choose_spec.choose := by
  intro R₁ M₁ R₂ M₂ idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS p q
    cellF cellF' d d' ε ε' η Fp GB adjA adjA' K K' L Gη M T Hcech squareCell κ
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  letI := derivedSheafLocallySmall R₂
  letI : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  have hL : A.cotangentObject hX hS = L :=
    relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj
      (Ringed d) ε
  have hPull : (dmStackDerivedPullback g hX hX').obj L = M := by
    rw [HodgeAtoms.dmStackDerivedPullback_eq]
  have hTarget : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) = M := by
    rw [hL]
    exact hPull
  have hunit : IsIso (adjA'.unit.app M) := by
    rw [← hTarget]
    exact dmStackDerivedPullback_cotangentUnitIso A A' g hX hX' hS hS'
  have hcounit : IsIso (adjA.counit.app K) :=
    relativeDmCotangentDescent_counit_isIso A hX hS
  exact ringedToposCotangentDescendedMap_sourceIso ε ε' η (Ringed p) (Ringed q)
    (Ringed d) (Ringed d') squareCell Hcech.choose_spec.choose hunit hcounit

set_option backward.isDefEq.respectTransparency false in
/-- Transported along an identification of the derived pullback with the
descended source object, the descended cotangent comparison is the descended
ringed-topos cotangent comparison for the total Čech ringed square. -/
theorem cotangentMap_eq_descendedMap
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source))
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
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    let L := (unboundedTotalDirectImage ε).obj K
    let Gη := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ η
    let M := Gη.obj L
    let T := P.totalSquares hX hX' hS hS'
    let Hcech := P.totalCechRingedSquare
      hX.isAlgebraicStack hX'.isAlgebraicStack hS hS'
    let squareCell := T.2.choose_spec.choose_spec.choose
    ∀ (hTarget : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) = M),
      eqToHom hTarget.symm ≫ P.cotangentMap hX hX' hS hS' =
        ringedToposCotangentDescendedMap ε ε' η (Ringed p) (Ringed q) (Ringed d)
          (Ringed d') squareCell Hcech.choose_spec.choose := by
  intro R₁ M₁ R₂ M₂ idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS p q
    cellF cellF' d d' ε ε' η K L Gη M T Hcech squareCell hTarget
  cases hTarget
  exact (Category.id_comp _).trans (by
    rw [P.cotangentMap_def hX hX' hS hS'])

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the descended source isomorphism along the identification of
the source object gives the source model isomorphism for a presentation map. -/
theorem sourceModel_of_sourceIso
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
      (representedSmoothCech X hX.isAlgebraicStack A.source))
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
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdX' := stackIdentity_isRepresentable X'
    let hIdS := stackIdentity_isRepresentable S
    let hIdS' := stackIdentity_isRepresentable S'
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
      idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
      A.base A'.base P.baseMap P.baseComm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
      hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack idX hIdX A.source hX
    let ε' := relativeCotangentAugmentation hX'.isAlgebraicStack idX' hIdX' A'.source hX'
    let η := inducedEtaleRingedToposMorphism g hX hX'
    let Fp := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (Ringed p)
    let GB := unboundedTotalDirectImage ε'
    let K := ringedToposCotangentComplex.{u + 1} (Ringed d)
    let L := (unboundedTotalDirectImage ε).obj K
    let Gη := CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ η
    let M := Gη.obj L
    let T := P.totalSquares hX hX' hS hS'
    let Hcech := P.totalCechRingedSquare
      hX.isAlgebraicStack hX'.isAlgebraicStack hS hS'
    let squareCell := T.2.choose_spec.choose_spec.choose
    let κ : Fp.obj K ⟶ ringedToposCotangentComplex.{u + 1} (Ringed d') :=
      ringedToposCotangentBaseChange.{u + 1}
        (Ringed d) (Ringed d') (Ringed q) (Ringed p) Hcech.choose_spec.choose
    ∀ (hTarget : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) = M)
      (i : M ≅ GB.obj (Fp.obj K))
      (hi : i.hom ≫ GB.map κ =
        ringedToposCotangentDescendedMap ε ε' η (Ringed p) (Ringed q) (Ringed d)
          (Ringed d') squareCell Hcech.choose_spec.choose)
      (hObj : (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1 =
        GB.obj (Fp.obj K))
      (hModel : eqToHom hObj.symm ≫
        (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 = GB.map κ),
      ∃ e : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) ≅
          (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1,
        e.hom ≫ (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 =
          P.cotangentMap hX hX' hS hS' := by
  intro R₁ M₁ R₂ M₂ idX idX' idS idS' hIdX hIdX' hIdS hIdS' cellX cellS p q
    cellF cellF' d d' ε ε' η Fp GB K L Gη M T Hcech squareCell κ
    hTarget i hi hObj hModel
  have ht2 := P.cotangentMap_eq_descendedMap hX hX' hS hS' hTarget
  exact eqToIso_trans_map_eq_of_hom_inv hTarget hObj hModel hi ht2

set_option backward.isDefEq.respectTransparency false in
/-- The source model furnished by a presentation map is canonically the étale
pullback of the original cotangent object, and its map is the descended
cotangent comparison. -/
theorem cotangentPullbackToDm_sourceModel
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))] :
    ∃ e₀ : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) ≅
        (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').1,
      e₀.hom ≫ (P.cotangentPullbackToDm hX.isAlgebraicStack hX' hS hS').2 =
        P.cotangentMap hX hX' hS hS' := by
  letI := derivedSheafLocallySmall (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (representedSmoothCech X hX.isAlgebraicStack A.source)))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
        (representedSmoothCech X hX.isAlgebraicStack A.source)))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have hTarget : (dmStackDerivedPullback g hX hX').obj (A.cotangentObject hX hS) =
      ((CategoryTheory.Sheaf.ringedToposTotalLeftPullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj ((unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX.isAlgebraicStack (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm))))) := by
    have hL : A.cotangentObject hX hS = ((unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX)).obj (ringedToposCotangentComplex.{u + 1} (Ringed (relativeCechSquareSourceMap hS hX.isAlgebraicStack (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)))) :=
      relativeCotangentDescentObject.ofRingedTopos_eq_unboundedTotalDirectImage_obj
        (Ringed (relativeCechSquareSourceMap hS hX.isAlgebraicStack (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable S) (stackIdentity_isRepresentable X) f f ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm) A.base A.source A.chartMap A.chartComm)) (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX)
    rw [hL, HodgeAtoms.dmStackDerivedPullback_eq]
  obtain ⟨i, hi⟩ := P.sourceIso hX hX' hS hS'
  exact P.sourceModel_of_sourceIso hX hX' hS hS' hTarget i hi rfl (Category.id_comp _)

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
