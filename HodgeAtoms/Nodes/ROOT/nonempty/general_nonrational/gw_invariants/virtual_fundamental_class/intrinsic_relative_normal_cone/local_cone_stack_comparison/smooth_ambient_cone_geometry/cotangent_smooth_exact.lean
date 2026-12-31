module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.chart_short_exact_of_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.cotangent_smooth_exact.short_exact_of_flat_family

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For `q : P' ⟶ P` smooth over a smooth representable `p : P ⟶ S` into an
algebraic stack `S`, the degree-zero relative cotangent sequence
`0 → q^* Ω_{P/S} → Ω_{P'/S} → Ω_{P'/P} → 0` of the module models is short exact. -/
@[blueprint "cotangent_smooth_exact"]
theorem cotangentSmoothExact
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (q : P' ⟶ P)
    [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (a : SmoothAtlas S.toSchPseudofunctor)
    (atlasP : SmoothAtlas (schemeStack P).toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules) (Ωq : P'.Modules)
    (_hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (_hΩq : Scheme.Modules.isFiniteLocallyFree P' Ωq)
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj L'))
    (modelq :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let hArtinP := algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)
      let AQ := RelativeDmCotangentPresentation.ofSmoothAtlas
        (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) hP' hArtinP atlasP
      let Lq := @RelativeDmCotangentPresentation.cotangentObject
        (schemeStack P') (schemeStack P) (schemeStackMap q) hP' hArtinP AQ locP'
      uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ωq.val ≅
        schemeEtaleZariskiModulePresheaf P' ((H₀).obj Lq))
    (μ : (dmStackDerivedPullback (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP')
    (_hμ : μ = (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS hS p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP locP').val)
    (Ωmap : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (_hΩmap :
      Ωmap = ((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') Ω Ω' model model').choose_spec.choose_spec μ).exists.choose)
    (μq : (dmStackDerivedPullback (schemeStackMap (𝟙 P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP')
    (_hμq : μq = (@RelativeDmCotangentDescent (schemeStack P') S (schemeStack P') (schemeStack P) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) p' (schemeStackMap q) (schemeStackMap (𝟙 P')) p (whiskerRightIso (coneSchemeMapId P') p' ≪≫ (Bicategory.leftUnitor p') ≪≫ overS.symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP' locP').val)
    (Ωmapq : (Scheme.Modules.pullback (𝟙 P')).obj Ω' ⟶ Ωq)
    (_hΩmapq :
      Ωmapq = ((@flatSchemeDegreeZeroComparison P' P' (𝟙 P') inferInstance locP' locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') (schemeStack P) (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := schemeStack P) (f := schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) atlasP) locP') Ω' Ωq model' modelq).choose_spec.choose_spec μq).exists.choose) :
    ∃ (w : Ωmap ≫ (Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq = 0),
      (ShortComplex.mk Ωmap ((Scheme.Modules.pullbackId P').inv.app Ω' ≫ Ωmapq) w).ShortExact := by
  have h₁ : IsFlatDegreeZeroMap q inferInstance _ _ Ω Ω' model model' μ Ωmap := by
    rw [_hΩmap]
    exact ⟨rfl⟩
  rw [_hμ] at h₁
  have h₂ : IsFlatDegreeZeroMap (𝟙 P') inferInstance _ _ Ω' Ωq model' modelq μq Ωmapq := by
    rw [_hΩmapq]
    exact ⟨rfl⟩
  rw [_hμq] at h₂
  have h := fun y : P' => exists_chart_shortExact_of_cell hS p p' q overS (coneSchemeMapId P')
    (algebraicSpace_isArtinStack (AlgSpace.ofScheme.obj P)) a atlasP
    Ω Ω' Ωq model model' modelq Ωmap Ωmapq h₁ h₂ rfl y
  choose X r hr z hz hs using h
  exact shortExact_of_flat_family r (fun y => ⟨y, z y, hz y⟩) Ωmap _ hs

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
