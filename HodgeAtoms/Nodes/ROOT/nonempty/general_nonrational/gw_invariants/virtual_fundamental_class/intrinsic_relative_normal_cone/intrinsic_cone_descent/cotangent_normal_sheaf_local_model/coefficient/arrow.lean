module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_cotangent_transition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Lift a commutative module square over a change of base to quasicoherent arrows. -/
private theorem arrowOfPullbackSquare {U V : Scheme.{0}} (h : V ⟶ U)
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H')
    (u : (Scheme.Modules.pullback h).obj E.obj ⟶ E'.obj)
    (v : (Scheme.Modules.pullback h).obj H.obj ⟶ H'.obj)
    (comm : u ≫ d'.hom = (Scheme.Modules.pullback h).map d.hom ≫ v) :
    let c := QuasicoherentSheaf.pullbackCompιIso h
    ∃ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk d) ⟶ Arrow.mk d',
      onQC.left.hom = c.hom.app E ≫ u ∧ onQC.right.hom = c.hom.app H ≫ v := by
  intro c
  refine ⟨⟨⟨c.hom.app E ≫ u⟩, ⟨c.hom.app H ≫ v⟩, ?_⟩, rfl, rfl⟩
  apply ObjectProperty.hom_ext
  change (c.hom.app E ≫ u) ≫ d'.hom =
    ((QuasicoherentSheaf.pullback h).map d).hom ≫ c.hom.app H ≫ v
  have nat : ((QuasicoherentSheaf.pullback h).map d).hom ≫ c.hom.app H =
      c.hom.app E ≫ (Scheme.Modules.pullback h).map d.hom :=
    c.hom.naturality d
  erw [Category.assoc, comm, ← Category.assoc _ (c.hom.app H), nat, Category.assoc]
  rfl

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For one chart change, the conormal arrow map on quotient cohomology sheaves with its two component identities -/
theorem cotangentNormalCoefficientArrow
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
    (_hΩmap :
      Ωmap = ((@flatSchemeDegreeZeroComparison P P' q inferInstance locP locP'
        (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a) locP) (@RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS (RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p') (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P')) hS a) locP') Ω Ω' model model').choose_spec.choose_spec μ).exists.choose)
    (hM : i.conormal.obj.IsQuasicoherent) (hM' : i'.conormal.obj.IsQuasicoherent)
    (hG : ((Scheme.Modules.pullback i).obj Ω).IsQuasicoherent)
    (hG' : ((Scheme.Modules.pullback i').obj Ω').IsQuasicoherent) :
    let dq : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj Ω) ⟶
        (Scheme.Modules.pullback i').obj Ω' :=
      (Scheme.Modules.pullbackComp h i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr eq.symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i' q).inv.app Ω ≫
        (Scheme.Modules.pullback i').map Ωmap
    let E : QuasicoherentSheaf U := ⟨i.conormal.obj, hM⟩
    let H : QuasicoherentSheaf U := ⟨(Scheme.Modules.pullback i).obj Ω, hG⟩
    let E' : QuasicoherentSheaf U' := ⟨i'.conormal.obj, hM'⟩
    let H' : QuasicoherentSheaf U' := ⟨(Scheme.Modules.pullback i').obj Ω', hG'⟩
    let c := QuasicoherentSheaf.pullbackCompιIso h
    ∃ onQC : (QuasicoherentSheaf.pullback h).mapArrow.obj (Arrow.mk (show E ⟶ H from ⟨d⟩)) ⟶
        Arrow.mk (show E' ⟶ H' from ⟨d'⟩),
      onQC.left.hom = c.hom.app E ≫ conormalSquareMap eq ∧
      onQC.right.hom = c.hom.app H ≫ dq := by
  intro dq E H E' H' c
  exact arrowOfPullbackSquare h (show E ⟶ H from ⟨d⟩) (show E' ⟶ H' from ⟨d'⟩)
    (conormalSquareMap eq) dq
    (SmoothAmbientConeGeometry.conormalSquareCommutes hS p p' _hp _hp' i i' h q overS eq a
      Ω Ω' _hΩ _hΩ' model model' d d' _chartLaw _chartLaw' μ hμ Ωmap _hΩmap)

end HodgeAtoms.Stack
