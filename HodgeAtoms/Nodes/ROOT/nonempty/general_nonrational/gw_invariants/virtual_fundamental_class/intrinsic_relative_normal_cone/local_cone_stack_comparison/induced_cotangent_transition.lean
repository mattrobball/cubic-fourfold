module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_scheme_cotangent_degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

local notation "DM" P:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)

/- The locally small derived category on the small étale site of a scheme, written as in
`IsChartCotangentDifferential`, so that the chosen cotangent sheaves agree. -/
set_option quotPrecheck false in
local notation "Loc" P:arg =>
  (letI := derivedSheafLocallySmall.{1} (ringCatSheaf (SmallRing P))
   MorphismProperty.hasLocalizationOfLocallySmall
    (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))
      (ComplexShape.up ℤ))
    (@DerivedCategory.Q _ _ _
      (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf (SmallRing P))))))

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- `dG` is the map of chosen degree-zero cotangent models induced by a map `q` of smooth
ambient schemes over `S`, restricted to the embedded charts. -/
@[blueprint "induced_cotangent_transition"]
structure IsInducedCotangentTransition {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor) {P P' U U' : Scheme.{0}}
    (i : U ⟶ P) (i' : U' ⟶ P') (h : U' ⟶ U) (q : P' ⟶ P)
    (p : (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (p' : (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (hp : IsRepresentableWith (HoldsViaSome @Smooth) p)
    (hp' : IsRepresentableWith (HoldsViaSome @Smooth) p')
    (overS : (show (schemeStack P').toSchPseudofunctor ⟶ S.toSchPseudofunctor from
        (schemeStackMap q).vcomp p) ≅ p')
    (sq : i' ≫ q = h ≫ i) (H : U.Modules) (H' : U'.Modules)
    (dG : (Scheme.Modules.pullback h).obj H ⟶ H') : Prop where
  induced :
  letI := Loc P
  letI := Loc P'
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S) (f := p)
    (DM P) hS a
  let A' := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P') (S := S) (f := p')
    (DM P') hS a
  let L := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P) S p (DM P) hS A (Loc P)
  let L' := @RelativeDmCotangentPresentation.cotangentObject (schemeStack P') S p' (DM P') hS A'
    (Loc P')
  let hΩ := @smoothSchemeCotangentDegreeZero S hS P p (DM P) hp (hS.diagonal P p) a (Loc P)
  let hΩ' := @smoothSchemeCotangentDegreeZero S hS P' p' (DM P') hp' (hS.diagonal P' p') a (Loc P')
  let Ω : P.Modules := hΩ.choose
  let Ω' : P'.Modules := hΩ'.choose
  let b : uliftModulePresheaf.{1} P.ringCatSheaf.obj Ω.val ≅ schemeEtaleZariskiModulePresheaf P
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc P) 0).obj L) := hΩ.choose_spec.2.some
  let b' : uliftModulePresheaf.{1} P'.ringCatSheaf.obj Ω'.val ≅ schemeEtaleZariskiModulePresheaf P'
      ((@DerivedCategory.homologyFunctor _ _ _ (Loc P') 0).obj L') := hΩ'.choose_spec.2.some
  let μ := (@RelativeDmCotangentDescent (schemeStack P) S (schemeStack P') S (DM P) (DM P') hS hS
    p p' (schemeStackMap q) (𝟙 S.toSchPseudofunctor)
    (overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p').symm)
    A A' (Loc P) (Loc P')).val
  ∃ dΩ : (Scheme.Modules.pullback q).obj Ω ⟶ Ω',
    @FlatSchemeDegreeZeroMapCondition P P' q (Loc P) (Loc P') L L' Ω Ω' b b' μ dΩ ∧
    ∃ (e : H = (Scheme.Modules.pullback i).obj Ω) (e' : H' = (Scheme.Modules.pullback i').obj Ω'),
      dG = (Scheme.Modules.pullback h).map (eqToHom e) ≫
        pullbackAmbientDifferential i i' h q sq Ω Ω' dΩ ≫ eqToHom e'.symm

end HodgeAtoms.Stack
