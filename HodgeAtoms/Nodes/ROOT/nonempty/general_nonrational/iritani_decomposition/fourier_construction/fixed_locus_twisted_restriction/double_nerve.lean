module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_map_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_transport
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


open CategoryTheory.Bicategory
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
/-- The double atlas factors the two given lifts through the same
lift and fold, all inducing identities on the represented base nerves. -/
theorem bigJFixed_double_nerve
    {X Y B : StackInGroupoids.{0}} {g : St X ⟶ St B} {f : St Y ⟶ St B}
    (hB : IsAlgebraicStack B)
    {τ : St Y ⟶ St X}
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {c : τ ≫ g ≅ f ≫ 𝟙 (St B)}
    (P₀ P₁ : RelativeDmCotangentPresentationMap G F τ (𝟙 (St B)) c)
    (hm : P₀.baseMap = P₁.baseMap) (hz : HEq P₀.baseComm P₁.baseComm)
    (hx : HEq (BaseMap B hB G F P₀) (𝟙 (Base hB G))) :
    let e := (λ_ f) ≪≫ (ρ_ f).symm
    ∃ (O : RelativeDmCotangentPresentation f)
      (R : RelativeDmCotangentPresentationMap F O (𝟙 (St Y)) (𝟙 (St B)) e)
      (I J : RelativeDmCotangentPresentationMap O F (𝟙 (St Y)) (𝟙 (St B)) e)
      (E : RelativeDmCotangentPresentationMap F F (𝟙 (St Y)) (𝟙 (St B)) e)
      (L : RelativeDmCotangentPresentationMap G O τ (𝟙 (St B)) c),
      O.base = F.base ∧
      HEq (BaseMap B hB F O R) (𝟙 (Base hB F)) ∧
      HEq (BaseMap B hB O F I) (𝟙 (Base hB O)) ∧
      HEq (BaseMap B hB O F J) (𝟙 (Base hB O)) ∧
      HEq (BaseMap B hB F F E) (𝟙 (Base hB F)) ∧
      HEq (BaseMap B hB G O L) (𝟙 (Base hB G)) ∧
      (I.comp R).transport (λ_ (𝟙 (St Y))) (λ_ (𝟙 (St B))) e (bigJFixed_fold_unitor e) = E ∧
      (J.comp R).transport (λ_ (𝟙 (St Y))) (λ_ (𝟙 (St B))) e (bigJFixed_fold_unitor e) = E ∧
      (I.comp L).transport (λ_ τ) (λ_ (𝟙 (St B))) c (bigJFixed_fold_unitor c) = P₀ ∧
      (J.comp L).transport (λ_ τ) (λ_ (𝟙 (St B))) c (bigJFixed_fold_unitor c) = P₁ := by
  intro e
  let P : Bool → RelativeDmCotangentPresentationMap G F τ (𝟙 (St B)) c :=
    fun i => if i then P₁ else P₀
  have he (i : Bool) : (P i).baseMap = P₀.baseMap := by cases i; exact rfl; exact hm.symm
  have hd (i : Bool) : HEq (P i).baseComm P₀.baseComm := by cases i; exact HEq.rfl; exact hz.symm
  obtain ⟨src,n,C,cov,R,I,E,L,hr,hr',hj,hj',hl,hl',hI⟩ :=
    bigJFixed_double_transport P P₀.baseMap P₀.baseComm he hd
  let O : RelativeDmCotangentPresentation f := ⟨F.base,src,n,C,cov⟩
  refine ⟨O,R,I false,I true,E,L,rfl,
    bigJFixed_fold_map_identity hB F.base _ _ hr hr',
    bigJFixed_fold_map_identity hB F.base _ _ (hI false).1 (hI false).2.1,
    bigJFixed_fold_map_identity hB F.base _ _ (hI true).1 (hI true).2.1,
    bigJFixed_fold_map_identity hB F.base _ _ hj hj',?_,
    (hI false).2.2.1,(hI true).2.2.1,(hI false).2.2.2,(hI true).2.2.2⟩
  have aux (m : F.base.U ⟶ G.base.U) (z : SchemeMap m ≫ G.base.map ≅ F.base.map ≫ 𝟙 (St B))
      (h : m = P₀.baseMap) (k : HEq z P₀.baseComm) :
      HEq (smoothAtlasCechMap (𝟙 (St B)) hB hB G.base F.base m z) (𝟙 (Base hB G)) := by
    subst m
    cases eq_of_heq k
    exact hx
  exact aux L.baseMap L.baseComm hl hl'

end HodgeAtoms.Stack
