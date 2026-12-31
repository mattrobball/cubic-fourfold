module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_paste_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.square_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp_square_iso_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fold_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.double_nerve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_comp_unit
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

/-- Equality on two sections passes to composites and can be
recovered when the preceding arrow is invertible. -/
theorem bigJFixed_arrow_pair
    {X Y B : StackInGroupoids.{0}} {g : St X ⟶ St B} {f : St Y ⟶ St B}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    {τ : St Y ⟶ St X}
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {c : τ ≫ g ≅ f ≫ 𝟙 (St B)}
    {O : RelativeDmCotangentPresentation f}
    (I J : RelativeDmCotangentPresentationMap O F (𝟙 (St Y)) (𝟙 (St B)) ((λ_ f) ≪≫ (ρ_ f).symm))
    (R : RelativeDmCotangentPresentationMap G O τ (𝟙 (St B)) c)
    (P Q : RelativeDmCotangentPresentationMap G F τ (𝟙 (St B)) c)
    (hp : (I.comp R).transport (λ_ τ) (λ_ (𝟙 (St B))) c (bigJFixed_fold_unitor c) = P)
    (hq : (J.comp R).transport (λ_ τ) (λ_ (𝟙 (St B))) c (bigJFixed_fold_unitor c) = Q)
    (ha : O.base = G.base) (hb : F.base = O.base)
    (hr : HEq (BaseMap B hB G O R) (𝟙 (Base hB G)))
    (hi : HEq (BaseMap B hB O F I) (𝟙 (Base hB O)))
    (hj : HEq (BaseMap B hB O F J) (𝟙 (Base hB O)))
    (hx : HEq (BaseMap B hB G F P) (𝟙 (Base hB G)))
    (hy : HEq (BaseMap B hB G F Q) (𝟙 (Base hB G)))
    (L : Coeff (Base hB G)) (M : Coeff (Base hB O)) (N : Coeff (Base hB F))
    (hm : HEq M L) (hn : HEq N M)
    {A : DerivedCategory (DifferentialStackModules X)}
    {D E : DerivedCategory (DifferentialStackModules Y)}
    (i : A = (unboundedTotalDirectImage (relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hX hB G))).obj L))
    (j : D = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) O.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hB O))).obj M))
    (k : E = (unboundedTotalDirectImage (relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY)).obj
      ((ringedToposTotalLeftPullback _ _ (Ringed (presentationCechMap hY hB F))).obj N)) :
    let a := congrArg (representedSmoothCech B hB) ha
    let b := congrArg (representedSmoothCech B hB) hb
    let r := bigJFixed_smooth_arrow hX hY hB hB R a hr L M hm i j
    let p := bigJFixed_smooth_arrow hX hY hB hB P (b.trans a) hx L N (hn.trans hm) i k
    let q := bigJFixed_smooth_arrow hX hY hB hB Q (b.trans a) hy L N (hn.trans hm) i k
    let s := bigJFixed_smooth_arrow hY hY hB hB I b hi M N hn j k
    let t := bigJFixed_smooth_arrow hY hY hB hB J b hj M N hn j k
    (s = t → p = q) ∧ (IsIso r → p = q → s = t) := by
  intro a b r p q s t
  have H := bigJFixed_smooth_comp_unit hX hY hY hB hB hB I R P (λ_ τ) (λ_ (𝟙 (St B)))
    (bigJFixed_fold_unitor c) hp a hr b hi hx L M N hm hn i j k
  have K := bigJFixed_smooth_comp_unit hX hY hY hB hB hB J R Q (λ_ τ) (λ_ (𝟙 (St B)))
    (bigJFixed_fold_unitor c) hq a hr b hj hy L M N hm hn i j k
  let α := (dmEtaleDerivedTwoMorphism hX hY (λ_ τ)).inv.app A
  let β := (dmDerivedPullbackCompIso τ (𝟙 (St Y)) hX hY hY).hom.app A
  let F' := dmStackDerivedPullback (𝟙 (St Y)) hY hY
  change p = α ≫ β ≫ F'.map r ≫ s at H
  change q = α ≫ β ≫ F'.map r ≫ t at K
  constructor
  · intro h
    rw [H,K,h]
  · intro ir h
    rw [H,K] at h
    exact (cancel_epi (F'.map r)).mp ((cancel_epi β).mp ((cancel_epi α).mp h))

end HodgeAtoms.Stack
