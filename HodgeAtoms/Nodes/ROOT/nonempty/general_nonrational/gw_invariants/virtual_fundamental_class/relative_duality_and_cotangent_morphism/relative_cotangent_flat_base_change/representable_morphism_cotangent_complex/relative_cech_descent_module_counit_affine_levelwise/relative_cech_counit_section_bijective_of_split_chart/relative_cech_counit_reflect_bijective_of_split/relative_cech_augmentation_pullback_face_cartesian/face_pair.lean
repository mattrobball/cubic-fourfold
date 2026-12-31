module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_etale_augmentation_square_chart_compat.relativeCechDegreeAugmentation_ringed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.second_component.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeRestrictionSectionPair

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite
open Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false in
local notation "CechDiagram" X:arg hS:arg f:arg hf:arg a:arg =>
  strictifyRepresentedDiagram
    (relativeCechDiagram (C := AlgebraicGeometry.Scheme) f (SmoothAtlas.map a))
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels (X := X) hS f hf a n).1.2)
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Two ways of pasting a restricted comparison agree: in a bicategory, restricting a lift and
then cancelling the face comparison is pasting the lift with the face point. The two charts may
be given in either of two equal forms. -/
private theorem facePairPasting {B₀ C₀ : Type*} [Bicategory B₀] [Bicategory C₀]
    {u w d e l x : Pseudofunctor B₀ C₀}
    {U p : u ⟶ d} (eU : U = p) {W r : w ⟶ e} (eW : W = r) {q : u ⟶ w} {δ : d ⟶ e}
    {m : u ⟶ l} {L : w ⟶ l} {v : l ⟶ x} {αn : e ⟶ x} {αk : d ⟶ x}
    (κ : U ≫ δ ≅ q ≫ W) (η : p ≫ δ ≅ q ≫ r) (hsub : ∀ a b : p ≫ δ ≅ q ≫ r, a = b)
    (mc : m ≅ q ≫ L) (c : r ≫ αn ≅ L ≫ v) (γ : δ ≫ αn ≅ αk)
    (s₂ : L ≫ v ≅ W ≫ αn) (hs : HEq s₂ c.symm) (t₂ : m ≫ v ≅ U ≫ αk)
    (ν : p ≫ αk ≅ q ≫ r ≫ αn)
    (hν : ν = whiskerLeftIso p γ.symm ≪≫ (α_ p δ αn).symm ≪≫ whiskerRightIso η αn ≪≫ α_ q r αn)
    (ht : HEq t₂ (ν ≪≫ whiskerLeftIso q c ≪≫ (α_ q L v).symm ≪≫
      whiskerRightIso mc.symm v).symm) :
    (whiskerRightIso mc v ≪≫ Pseudofunctor.StrongTrans.associator q L v ≪≫
        whiskerLeftIso q s₂ ≪≫ (Pseudofunctor.StrongTrans.associator q W αn).symm ≪≫
        whiskerRightIso κ.symm αn ≪≫ Pseudofunctor.StrongTrans.associator U δ αn) =
      t₂ ≪≫ whiskerLeftIso U γ.symm := by
  change (whiskerRightIso mc v ≪≫ α_ q L v ≪≫ whiskerLeftIso q s₂ ≪≫ (α_ q W αn).symm ≪≫
    whiskerRightIso κ.symm αn ≪≫ α_ U δ αn) = t₂ ≪≫ whiskerLeftIso U γ.symm
  subst eU eW hν
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq ht
  obtain rfl := hsub η κ
  apply Iso.ext
  simp

/-- Pasting the section pair of a lift with a face point gives the section pair of the restricted
lift, after the augmentation comparison of the face map. -/
theorem etaleCompositeSectionPair_relativeCechDegreeLiftPair {X S : StackInGroupoids.{u}}
    (hS : IsAlgebraicStack S) (f : StackInGroupoids.Hom X S)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (a : SmoothAtlas S.toSchPseudofunctor) (hX : IsDeligneMumford X)
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((CechDiagram X hS f hf a).obj n)).toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject
      (ofAlgSpace ((CechDiagram X hS f hf a).obj k)).toSchPseudofunctor)
    (F : (degreeInclusion (CechDiagram X hS f hf a) k).obj U ⟶
      (degreeInclusion (CechDiagram X hS f hf a) n).obj W)
    (hF : F.hom.right = φ)
    (q : (sectionPairPresheaf (X := ofAlgSpace ((CechDiagram X hS f hf a).obj n))
      (X' := ofAlgSpace ((CechDiagram X hS f hf a).obj k))
      (SpaceMap ((CechDiagram X hS f hf a).map φ)) W
      (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj n))
      (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj k))).obj (op U))
    (hq : F.hom.left = q.1)
    (l : relativeCechEtaleLift hS f hf a
      ((degreeInclusion (CechDiagram X hS f hf a) n).obj W) V) :
    etaleCompositeSectionPair (X := X)
        (Y := ofAlgSpace ((CechDiagram X hS f hf a).obj n))
        (Z := ofAlgSpace ((CechDiagram X hS f hf a).obj k))
        (relativeCechSourceAugmentation hS f hf a n)
        (SpaceMap ((CechDiagram X hS f hf a).map φ)) hX
        (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj n))
        (algebraicSpace_isDeligneMumford ((CechDiagram X hS f hf a).obj k)) V W U
        (relativeCechDegreeLiftPair hX hS f hf a n V W l) q =
      ⟨(relativeCechDegreeLiftPair hX hS f hf a k V U
          ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l)).1,
        (relativeCechDegreeLiftPair hX hS f hf a k V U
          ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l)).2 ≪≫
          whiskerLeftIso U.v (relativeCechSourceAugmentationNaturality hS f hf a φ).symm⟩ := by
  subst hF
  obtain ⟨q1, q2⟩ := q
  change F.hom.left = q1 at hq
  subst hq
  have h1 := relativeCechDegreeLiftPair_fst hX hS f hf a n V W l
  have h2 := relativeCechDegreeLiftPair_snd hX hS f hf a n V W l
  generalize relativeCechDegreeLiftPair hX hS f hf a n V W l = s at h1 h2 ⊢
  obtain ⟨s1, s2⟩ := s
  change s1 = l.liftedMap at h1
  subst h1
  have h3 := relativeCechDegreeLiftPair_fst hX hS f hf a
    k V U ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l)
  have h4 := relativeCechDegreeLiftPair_snd hX hS f hf a
    k V U ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l)
  generalize relativeCechDegreeLiftPair hX hS f hf a
    k V U ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l) = t
    at h3 h4 ⊢
  obtain ⟨t1, t2⟩ := t
  change t1 = ((relativeCechEtalePullbackRepresentable hS f hf a V).map F.op l).liftedMap at h3
  subst h3
  rw [relativeCechEtalePullbackRepresentable_map_comparison] at h4
  refine Sigma.ext rfl (heq_of_eq ?_)
  refine (etaleCompositeSectionPair_snd _ _ _ _ _ _ _ _ _ _).trans ?_
  dsimp only
  exact facePairPasting
    (algebraicSpaceEtaleObject_v_eq_degreeInclusion (D := CechDiagram X hS f hf a) k U)
    (algebraicSpaceEtaleObject_v_eq_degreeInclusion (D := CechDiagram X hS f hf a) n W)
    q2.symm _ (fun a b => spCell_subsingleton a b) _ l.comparison _ s2 h2 t2 _
    (relativeCechEtaleAugmentationNaturality_eq hS f hf a F) h4

end HodgeAtoms.Stack
