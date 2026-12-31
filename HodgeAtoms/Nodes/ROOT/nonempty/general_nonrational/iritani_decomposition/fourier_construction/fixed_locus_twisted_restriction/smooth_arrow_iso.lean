module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_fold
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

set_option quotPrecheck false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "Coeff" A:arg => DerivedCategory (SheafOfModules.{1}
  (TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf A)))
local notation "Aug" G:arg h:arg => relativeCotangentAugmentation
  (IsDeligneMumford.isAlgebraicStack h) (𝟙 _) (stackIdentity_isRepresentable _)
  (RelativeDmCotangentPresentation.source G) h
local notation "Base" hB:arg G:arg => representedSmoothCech _ hB
  (RelativeDmCotangentPresentation.base G)
local notation "Site" hX:arg hB:arg G:arg => Ringed (presentationCechMap hX hB G)
local notation "Obj" hX:arg hB:arg G:arg L:arg =>
  (unboundedTotalDirectImage (Aug G hX)).obj
    ((ringedToposTotalLeftPullback _ _ (Site hX hB G)).obj L)
local notation "BaseMap" B:arg hB:arg G:arg F:arg P:arg =>
  smoothAtlasCechMap (𝟙 (St B)) hB hB
    (RelativeDmCotangentPresentation.base G) (RelativeDmCotangentPresentation.base F)
    (RelativeDmCotangentPresentationMap.baseMap P) (RelativeDmCotangentPresentationMap.baseComm P)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
attribute [local irreducible] ringedToposTotalLeftPullback unboundedTotalDirectImage


/-- The smooth coefficient comparison on a refinement of the source
atlas is invertible for the coefficient of the given smooth tower. -/
theorem bigJFixed_smooth_arrow_iso
    {Y B : StackInGroupoids.{0}} {S : Scheme.{0}} {f : St Y ⟶ St B}
    (h : St B ⟶ St (schemeStack S))
    (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    {F : RelativeDmCotangentPresentation f} {K : RelativeDmCotangentPresentation (f.vcomp h)}
    (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
    {Z : StackInGroupoids.{0}} (hZ : IsDeligneMumford Z) {j : St Z ⟶ St B}
    {F' : RelativeDmCotangentPresentation j} {k : St Z ⟶ St Y} {c : k ≫ f ≅ j ≫ 𝟙 (St B)}
    (R : RelativeDmCotangentPresentationMap F F' k (𝟙 (St B)) c)
    (ha : F'.base = F.base)
    (hq : HEq (BaseMap B hB F F' R) (𝟙 (Base hB F)))
    (M : Coeff (Base hB F)) (N : Coeff (Base hB F')) (hn : HEq N M)
    (hM : M = DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS K.base F.base
      V.chartComparison.baseMap V.chartComparison.baseComm))
    {T : DerivedCategory (DifferentialStackModules Y)} {T' : DerivedCategory (DifferentialStackModules Z)}
    (i : T = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hB F))).obj M))
    (j' : T' = (unboundedTotalDirectImage (relativeCotangentAugmentation hZ.isAlgebraicStack (𝟙 Z.toSchPseudofunctor)
      (stackIdentity_isRepresentable Z) F'.source hZ)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hZ hB F'))).obj N)) :
    IsIso (bigJFixed_smooth_arrow hY hZ hB hB R (congrArg (representedSmoothCech B hB) ha)
      hq M N hn i j') := by
  subst T T'
  simp only [bigJFixed_smooth_arrow, eqToHom_refl, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id]
  exact bigJFixed_smooth_fold h hY hB hS hs V hZ R ha hq M N hn hM

end HodgeAtoms.Stack
