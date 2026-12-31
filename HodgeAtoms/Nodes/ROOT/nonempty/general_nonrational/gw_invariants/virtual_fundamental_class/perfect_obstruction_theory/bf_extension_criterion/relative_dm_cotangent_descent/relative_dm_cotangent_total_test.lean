module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map

@[expose] public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" Z:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z))

namespace RelativeDmCotangentPresentationMap

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent comparison of a compatible presentation square is invertible as
soon as its cotangent base-change map on the total étale sites is invertible. -/
@[blueprint "relative_dm_cotangent_total_test"]
theorem cotangentMap_isIso_of_totalBaseChangeIsIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing X'))]
    (hP : P.TotalBaseChangeIsIso hX hX' hS hS') :
    IsIso (P.cotangentMap hX hX' hS hS') := by
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (a : SmoothAtlas Z.toSchPseudofunctor) : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) a
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idZ a.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  letI := derivedSheafLocallySmall R₁
  letI : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X' hX'.isAlgebraicStack A'.source))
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
  let H := P.totalSquares hX hX' hS hS'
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
  let rd := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let rd' := SimplicialSpaceEtaleSite.ringedToposMorphism d'
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d')
  let rq := SimplicialSpaceEtaleSite.ringedToposMorphism q
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q)
  let rp := SimplicialSpaceEtaleSite.ringedToposMorphism p
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p)
  -- The cotangent comparison unfolds to the descended map of the total square.
  rw [RelativeDmCotangentPresentationMap.cotangentMap_def]
  refine (@ringedToposCotangentDescendedMap_isIso_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_).mpr ?_
  · -- The primed total derived pullback reflects isomorphisms.
    exact relativeDmCotangentPullback_reflectsIsomorphisms hX' A'.source
  · -- The counit of the derived augmentation adjunction is invertible at the
    -- cotangent complex of the source-to-base Čech map.
    convert relativeDmCotangentDescent_counit_isIso A hX hS using 3
  · convert relativeDmCotangentDescent_counit_isIso A' hX' hS' using 3
  · -- The base-change map at the comparison iso chosen by the total square is
    -- invertible: `hP` states it at the canonical iso, which has the same
    -- inverse-image comparison.
    have hw : p ≫ d = d' ≫ q := by
      rcases H.1 with ⟨w, _⟩
      exact w
    let β₁ := @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1
    let β₂ := @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
      (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.topology _)
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1
    let b : (rd.comp rp).geometric.R ≅ (rq.comp rd').geometric.R :=
      β₁ ≪≫ eqToIso (congrArg (fun m => (SimplicialSpaceEtaleSite.ringedToposMorphism m
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism m)).geometric.R) hw) ≪≫ β₂.symm
    have hδ' : ∃ δ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rq.comp rd'),
        δ.toGeometricIso.beta = b := by
      rcases H.1 with ⟨w, δ, hδ⟩
      exact ⟨δ, hδ⟩
    -- Geometric invertible 2-morphisms are determined by their inverse-image
    -- comparison, and ringed invertible 2-morphisms by their geometric one.
    have hgeomIsoEq : ∀ t₁ t₂ : GeometricMorphism.Iso (rd.comp rp).geometric
        (rq.comp rd').geometric, t₁.beta = t₂.beta → t₁ = t₂ := by
      intro t₁ t₂ hβ
      have hα : t₁.alpha = t₂.alpha := by
        have hconj : conjugateIsoEquiv (rd.comp rp).geometric.adj (rq.comp rd').geometric.adj
            t₁.alpha.symm =
            conjugateIsoEquiv (rd.comp rp).geometric.adj (rq.comp rd').geometric.adj
            t₂.alpha.symm := by
          rw [← Sheaf.geometricIso_beta_eq_conjugate t₁,
            ← Sheaf.geometricIso_beta_eq_conjugate t₂, hβ]
        simpa using congrArg Iso.symm
          ((conjugateIsoEquiv (rd.comp rp).geometric.adj
            (rq.comp rd').geometric.adj).injective hconj)
      cases t₁
      cases t₂
      dsimp only at hα hβ
      subst hα
      subst hβ
      rfl
    have hRingedIsoEq : ∀ t₁ t₂ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rq.comp rd'),
        t₁.toGeometricIso = t₂.toGeometricIso → t₁ = t₂ := by
      intro t₁ t₂ h
      cases t₁
      cases t₂
      dsimp only at h
      subst h
      rfl
    -- The beta of the canonical comparison iso `ringedToposIsoOfBeta` is `b`.
    have hβI : (ringedToposIsoOfBeta (rd.comp rp) (rq.comp rd') b hδ').toGeometricIso.beta = b := by
      have hproj := Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
        (((conjugateIsoEquiv (rd.comp rp).geometric.adj
          (rq.comp rd').geometric.adj).symm b).symm)
      exact hproj.2.trans
        ((conjugateIsoEquiv (rd.comp rp).geometric.adj
          (rq.comp rd').geometric.adj).apply_symm_apply b)
    -- The comparison iso chosen by the total square is the canonical one.
    have hIsoEq : H.1.choose_spec.choose =
        ringedToposIsoOfBeta (rd.comp rp) (rq.comp rd') b hδ' := by
      refine hRingedIsoEq _ _ ?_
      exact hgeomIsoEq _ _ (H.1.choose_spec.choose_spec.trans hβI.symm)
    rw [hIsoEq]
    exact hP

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
