module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.simplicialPastes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.simplicial_exact
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cech_level_smooth
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_smooth
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_exact_cochain
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm
public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local instance] cechSiteHasDerivedCategory

/-- Smooth source maps over étale stack morphisms have invertible Čech cochain comparison. -/
theorem coneSpecialization_cechFlat
    {U V S T : StackInGroupoids.{0}}
    {q : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor}
    {k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {eh : h ≫ q ≅ v ≫ k}
    {B : RelativeDmCotangentPresentation q} {D : RelativeDmCotangentPresentation v}
    (hU : IsDeligneMumford U) (hV : IsDeligneMumford V)
    (H : RelativeDmCotangentPresentationMap B D h k eh)
    (hh : IsRepresentableWith (HoldsViaSome @Etale) h) [Smooth H.sourceMap] :
    let pH := relativeCechSquareSourceMap hU.isAlgebraicStack hV.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable U) (stackIdentity_isRepresentable V) h h (unitCell h)
      B.source D.source H.sourceMap H.sourceComm
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ (R pH)).choose
    IsIso (ringedToposPullbackCochainComparison.{1} _ _ (R pH)) := by
  intro pH
  have hs : ∀ n, smoothSpaceHom (pH.app n) :=
    coneSpecialization_cechLevelSmooth h hV.isAlgebraicStack hU.isAlgebraicStack
      B.source D.source H.sourceMap H.sourceComm hh
  obtain ⟨hl,hc⟩ := coneSpecialization_simplicialExact pH hs
  exact exactPullbackCochainComparison_isIso _ _ (R pH)

end HodgeAtoms.Stack
