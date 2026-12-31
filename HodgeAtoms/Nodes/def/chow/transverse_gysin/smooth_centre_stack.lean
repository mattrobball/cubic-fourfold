module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.transverse_gysin.smooth_centre
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.representable_etale_cancellation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- **Smooth centres are regular.** Let `X` be smooth of pure relative dimension `d` over a Deligne–Mumford
stack `V`, and `j : Z ⟶ X` a closed immersion such that `Z` is étale over `V`. Then `j` is a regular closed
immersion of codimension `d`. -/
theorem isStackRegularClosedImmersionOfCodimension_of_etale_over {S : Scheme.{0}} [IsLocallyNoetherian S]
    {X : StackOver S} {Z V : StackInGroupoids.{0}} (hX : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hV : IsDeligneMumford V) (j : StackInGroupoids.Hom Z X.X) (hj : IsClosedImmersion j)
    (q : StackInGroupoids.Hom X.X V) (hq : IsRepresentableWith (HoldsViaSome @Smooth) q) {d : ℕ}
    (hd : IsPureRelativeDimensionDMStacks q d)
    (hjq : IsRepresentableWith (HoldsViaSome @Etale) (j.vcomp q)) :
    IsStackRegularClosedImmersionOfCodimension d j := by
  obtain ⟨U, a, haE, haS⟩ := hV.exists_etale_atlas
  obtain ⟨⟨T, p, hpE, hpS⟩, hpure⟩ := hd U a
  let f₁ := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q a
  let f₂ := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q a
  let w : T ⟶ U := yoneda.preimage (homOfStrongTrans (X := yoneda.obj T) (Y := yoneda.obj U) (p.vcomp f₂))
  have hw : p.vcomp f₂ = schemeStackMap w := delta_flat_strongTrans_eq_schemeStackMap _
  have hws : SmoothOfRelativeDimension d w :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mpr
      ⟨smooth_preimage_homOfStrongTrans _ (compositionRepresentableEtaleSmooth p _ hpE
        (twoFibreProductSnd_isRepresentableWith q a hq)), hpure T p hpE hpS⟩
  have hcE : IsRepresentableWith (HoldsViaSome @Etale) (p.vcomp f₁) :=
    compositionRepresentableEtale _ _ hpE (twoFibreProductFst_isRepresentableWith q a haE)
  have hcS : IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp f₁) :=
    compositionRepresentableSurjective _ _ hpE hpS (twoFibreProductFst_isRepresentableWith q a haS)
  let c : SmoothAtlas X.X.toSchPseudofunctor :=
    ⟨T, p.vcomp f₁, isRepresentableWith_smooth_of_etale hcE, hcS⟩
  obtain ⟨Q, i, b, hi, hsq⟩ := exists_scheme_closed_chart j hj c.map
  have hbE : IsRepresentableWith (HoldsViaSome @Etale) b :=
    isRepresentableWith_fst_of_isTwoCartesian hsq hcE
  have hcomp : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap (i ≫ w)).vcomp a) := by
    obtain ⟨e⟩ := IsTwoCartesian.twoCell hsq
    refine isRepresentableWith_of_iso ?_ (compositionRepresentableEtale _ _ hbE hjq)
    rw [schemeStackMap_comp_eq, ← hw]
    exact (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ b j q).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e q ≪≫
      @Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (schemeStackMap i) (p.vcomp f₁) q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap i)
        (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p f₁ q ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p (twoFibreProductComm.{0, 1} q a) ≪≫
          (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ p f₂ a).symm) ≪≫
      (@Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _ (schemeStackMap i) (p.vcomp f₂) a).symm
  have hiw : Etale (i ≫ w) :=
    etale_of_isRepresentableWith_etale_schemeStackMap _ (isRepresentableEtale_of_comp _ a haE hcomp)
  have : SmoothOfRelativeDimension 0 (i ≫ w) := inferInstance
  exact isStackRegularClosedImmersionOfCodimension_of_smoothAtlas_square c i b hsq
    (ker_isLocallyRegular_of_smoothOfRelativeDimension i w d 0)
    (fun a => isLocallyNoetherian_smoothAtlas_of_isFiniteTypeStack hX a)

end HodgeAtoms.Stack
