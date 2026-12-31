module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api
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
/-- On a commutative square `i' ≫ q = h ≫ i` of closed immersions into smooth ambient
schemes over an algebraic stack `S` (with `q` smooth and `p ∘ q ≅ p'`), the conormal
comparison map `conormalSquareMap` commutes with the smooth-chart conormal differentials
and the degree-zero relative cotangent comparison morphism. -/
@[blueprint "HodgeAtoms.Stack.SmoothAmbientConeGeometry.conormalSquareCommutes_of_degreeZero"]
theorem conormalSquareCommutes_of_degreeZero
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    {P P' U U' : Scheme.{0}}
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (_hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (_hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    [IsClosedImmersion i] [IsClosedImmersion i'] [Etale h] [Smooth q]
    (overS :
      (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (eq : i' ≫ q = h ≫ i) (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (_hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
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
    (d : i.conormal.obj ⟶ (Scheme.Modules.pullback i).obj Ω)
    (d' : i'.conormal.obj ⟶ (Scheme.Modules.pullback i').obj Ω')
    (_chartLaw :
      @IsSmoothChartConormalDifferential S hS P U p
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) a locP i _ Ω model d)
    (_chartLaw' :
      @IsSmoothChartConormalDifferential S hS P' U' p'
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) a locP' i' _ Ω' model' d')
    (μ : (dmStackDerivedPullback (schemeStackMap q) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P'))).obj (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) ⟶ @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP')
    (hμ : μ = (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS hS p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor) (overS ≪≫ (Bicategory.rightUnitor p').symm) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP locP').val)
    (Ωmap : (Scheme.Modules.pullback q).obj Ω ⟶ Ω')
    (hz : @FlatSchemeDegreeZeroMapCondition P P' q locP locP'
      (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') Ω Ω' model model' μ Ωmap) :
    conormalSquareMap eq ≫ d' = (Scheme.Modules.pullback h).map d ≫
      pullbackAmbientDifferential i i' h q eq Ω Ω' Ωmap := by
  rw [pullbackAmbientDifferential_eq]
  refine @conormalSquareCommutes S hS P P' U U' p p' _hp _hp' i i' h q _ _ _ _
    overS eq a locP locP' Ω Ω' _hΩ _hΩ' model model' d d' _chartLaw _chartLaw' μ hμ Ωmap ?_
  obtain ⟨z, hz₀, hc⟩ := @FlatSchemeDegreeZeroMapCondition.chosen P P' q inferInstance
    locP locP' _ _ Ω Ω' model model' μ
  exact (@FlatSchemeDegreeZeroMapCondition.unique P P' q inferInstance locP locP'
    _ _ Ω Ω' model model' μ Ωmap z hz hc).trans hz₀

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
