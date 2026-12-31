module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.compatible_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.differential_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_law_of_absolute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.absolute_derivation_square

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On a commutative square `i' ≫ q = h ≫ i` of closed immersions into smooth ambient
schemes over an algebraic stack `S` (with `q` smooth and `p ∘ q ≅ p'`), the conormal
comparison map `conormalSquareMap` commutes with the smooth-chart conormal differentials
and the degree-zero relative cotangent comparison morphism. -/
@[blueprint "conormal_square_commutes"]
theorem conormalSquareCommutes
    {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P P' U U' : Scheme.{u}}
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
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P)))]
    [locP' : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (SmallRing P')))]
    (Ω : P.Modules) (Ω' : P'.Modules)
    (_hΩ : Scheme.Modules.isFiniteLocallyFree P Ω)
    (_hΩ' : Scheme.Modules.isFiniteLocallyFree P' Ω')
    (model :
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
      let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) hP hS a
      let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p hP hS A locP
      uliftModulePresheaf.{u + 1} P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf P ((H₀).obj L))
    (model' :
      let hP' := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')
      let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') hP' hS a
      let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' hP' hS A' locP'
      uliftModulePresheaf.{u + 1} P'.ringCatSheaf.obj Ω'.val ≅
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
    (_hΩmap :
      Ωmap = ((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') Ω Ω' model model').choose_spec.choose_spec μ).exists.choose) :
    let dq : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj Ω) ⟶
        (Scheme.Modules.pullback i').obj Ω' :=
      (Scheme.Modules.pullbackComp h i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫
        (Scheme.Modules.pullback i').map Ωmap
    conormalSquareMap eq ≫ d' = (Scheme.Modules.pullback h).map d ≫ dq := by
  have hpTrue : IsRepresentableWith (fun _ _ _ => True) p :=
    ⟨_hp.1, _hp.2.1, fun T t => ⟨(_hp.2.2 T t).choose, trivial⟩⟩
  have hp'True : IsRepresentableWith (fun _ _ _ => True) p' :=
    ⟨_hp'.1, _hp'.2.1, fun T t => ⟨(_hp'.2.2 T t).choose, trivial⟩⟩
  letI : P.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P⟩
  letI : P'.Over (Spec (.of (ULift.{u} ℤ))) := ⟨specULiftZIsTerminal.from P'⟩
  obtain ⟨tP, hlaw, htP⟩ := smoothChartConormalLawOfAbsolute hS p _hp hpTrue a i Ω model
  obtain ⟨tP', hlaw', htP'⟩ := smoothChartConormalLawOfAbsolute hS p' _hp' hp'True a i' Ω' model'
  have hd : d = (ExistsUnique.exists (existsOrdinaryConormalDifferential
      (R := ULift.{u} ℤ) i)).choose ≫ (Scheme.Modules.pullback i).map tP :=
    smoothChartConormalDifferentialUnique hS p _ _hp a i Ω _hΩ model _chartLaw hlaw
  have hd' : d' = (ExistsUnique.exists (existsOrdinaryConormalDifferential
      (R := ULift.{u} ℤ) i')).choose ≫ (Scheme.Modules.pullback i').map tP' :=
    smoothChartConormalDifferentialUnique hS p' _ _hp' a i' Ω' _hΩ' model' _chartLaw' hlaw'
  have hsq := cotangentAbsoluteDerivationSquare hS p p' q overS a Ω Ω' model model' _ _ _ _
    tP tP' htP htP'
  subst _hΩmap
  subst hμ
  rw [hd, hd']
  exact conormalSquareCompatibleDifferentials (T := ULift.{u} ℤ) (R := ULift.{u} ℤ) eq tP tP' _ hsq

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
