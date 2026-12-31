module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u w

/-- The canonical invertible ringed-topos 2-morphism with a prescribed direct-image
isomorphism `b`, whenever some invertible ringed-topos 2-morphism realizes `b`.
Its inverse-image isomorphism is the adjoint conjugate of `b`, which is uniquely
determined by `b` via `Sheaf.geometricIso_beta_eq_conjugate`. -/
def ringedToposIsoOfBeta
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f₁ f₂ : Sheaf.RingedToposMorphism R S)
    (b : f₁.geometric.R ≅ f₂.geometric.R)
    (h : ∃ δ : Sheaf.RingedToposMorphism.Iso f₁ f₂, δ.toGeometricIso.beta = b) :
    Sheaf.RingedToposMorphism.Iso f₁ f₂ :=
  let t : GeometricMorphism.Iso f₁.geometric f₂.geometric :=
    Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
      ((conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj).symm b).symm
  Sheaf.RingedToposMorphism.Iso.mk t (by
    rcases h with ⟨δ, hδ⟩
    have hbeta : t.beta = δ.toGeometricIso.beta :=
      ((conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj).apply_symm_apply b).trans hδ.symm
    have hgeom_eq : ∀ {t₁ t₂ : GeometricMorphism.Iso f₁.geometric f₂.geometric},
        t₁.beta = t₂.beta → t₁ = t₂ := by
      intro t₁ t₂ hβ
      have hα : t₁.alpha = t₂.alpha := by
        have hconj : conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj t₁.alpha.symm =
            conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj t₂.alpha.symm := by
          rw [← Sheaf.geometricIso_beta_eq_conjugate t₁,
            ← Sheaf.geometricIso_beta_eq_conjugate t₂, hβ]
        simpa using congrArg Iso.symm
          ((conjugateIsoEquiv f₁.geometric.adj f₂.geometric.adj).injective hconj)
      cases t₁
      cases t₂
      dsimp only at hα hβ
      subst hα
      subst hβ
      rfl
    rw [hgeom_eq hbeta]
    exact δ.structureMap_compat)

namespace RelativeDmCotangentPresentationMap

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent base-change map of a compatible presentation square on the total
étale sites of the two source Čech presentations is invertible. This is the map
whose adjoint mate, composed with the source counit, gives `cotangentMap`. -/
@[blueprint "relative_dm_cotangent_total_base_change"]
def TotalBaseChangeIsIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') : Prop := by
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
  let rd := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let rd' := SimplicialSpaceEtaleSite.ringedToposMorphism d'
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d')
  let rq := SimplicialSpaceEtaleSite.ringedToposMorphism q
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q)
  let rp := SimplicialSpaceEtaleSite.ringedToposMorphism p
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p)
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
  have hδ : ∃ δ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rq.comp rd'), δ.toGeometricIso.beta = b := by
    rcases H.1 with ⟨w, δ, hδ⟩
    exact ⟨δ, hδ⟩
  exact IsIso (ringedToposCotangentBaseChange.{u + 1} rd rd' rq rp
    (ringedToposIsoOfBeta (rd.comp rp) (rq.comp rd') b hδ))

end RelativeDmCotangentPresentationMap

end HodgeAtoms.Stack
