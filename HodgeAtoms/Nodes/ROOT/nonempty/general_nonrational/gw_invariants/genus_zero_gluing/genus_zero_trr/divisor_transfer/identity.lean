module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_fundamental_rational_class
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.pushforward_flat_pullback_square
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_flat_pullback
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.Concepts.smooth_closed_substack_isIso_of_surjective_points.isIso_of_forall
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.section_divisor_descent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.etale_chart_regular_immersion
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_test
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Modules on a stack. -/
local notation "Mod(" X ")" =>
  SheafOfModules.{1} (structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X)))
local notation "Inv(" X "," L ")" => TauCeti.SheafOfModules.IsInvertible
  (R := structureSheaf (StackInGroupoids.toSchPseudofunctor (StackOver.X X))) L

/-- **Flat pullback of a divisor identity.** If the first Chern class of `L` on the smooth stack `B` is
represented by the image of `S`, then the first Chern class of the pullback of `L` along a flat map
`q : P ⟶ B` from a smooth stack is represented by the image of the pullback of `S`. -/
theorem divisorIdentity_flatPullback {B T S P Q : StackOver S₀} {b : ℤ}
    (hB : IsSeparatedDMFiniteType B) (hT : IsSeparatedDMFiniteType T) (hS : IsSeparatedDMFiniteType S)
    (hP : IsSeparatedDMFiniteType P) (hQ : IsSeparatedDMFiniteType Q)
    (sB : SmoothAlgebraicStackOfDimension B b)
    (ρ : StackOver.Hom T B) (fρ : IsFlatMorphismDMStacks ρ.left)
    (oρ : IsPureRelativeDimensionDMStacks ρ.left 1)
    (j : StackOver.Hom S T) (hj : IsStackRegularClosedImmersionOfCodimension 2 j.left)
    (hp : IsProperMorphismDMStacks hS hB cmp(j,ρ;S,B))
    (L : Mod(B)) [Inv(B,L)]
    (zB : rationalChowGroup B.X b) (fB : IsFundamentalRationalClass B hB b zB)
    (zS : rationalChowGroup S.X (b - 1)) (fS : IsFundamentalRationalClass S hS (b - 1) zS)
    (idB : firstChernChowOperation B hB L b zB = chowProperPushforward ℂ (b - 1) hS hB _ hp zS)
    (q : StackOver.Hom P B) (hq : IsFlatMorphismDMStacks q.left) (n : ℕ)
    (hn : IsPureRelativeDimensionDMStacks q.left n)
    (v : StackOver.Hom Q T) (ρ₁ : StackOver.Hom Q P)
    (sq : IsTwoCartesian v.left ρ₁.left ρ.left q.left)
    (LP : Mod(P)) (iLP : Inv(P,LP)) (eLP : Nonempty (rationalSectionPullbackTarget q.left hP.1 hB.1 L ≅ LP)) :
    let S₁ := StackOver.twoFibreProduct v j
    let hS₁ : IsSeparatedDMFiniteType S₁ := twoFibreProduct_dmFiniteType hS hT hQ j v
    ∃ (_ : IsStackRegularClosedImmersionOfCodimension 2 (StackOver.twoFibreProductFst v j).left)
      (hp₁ : IsProperMorphismDMStacks hS₁ hP cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P))
      (zP : rationalChowGroup P.X (b + n)) (zS₁ : rationalChowGroup S₁.X (b + n - 1)),
      IsFundamentalRationalClass P hP (b + n) zP ∧
      IsFundamentalRationalClass S₁ hS₁ (b + n - 1) zS₁ ∧
      firstChernChowOperation P hP LP (b + n) zP =
        chowProperPushforward ℂ (b + n - 1) hS₁ hP _ hp₁ zS₁ := by
  intro S₁ hS₁
  obtain ⟨hv, hvdim⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sq) hq hn
  have hj₁ : IsStackRegularClosedImmersionOfCodimension 2
      (StackOver.twoFibreProductFst v j).left :=
    isStackRegularClosedImmersionOfCodimension_twoFibreProductFst_of_flat hT.1 hQ j hj v hv
  have hp₁ : IsProperMorphismDMStacks hS₁ hP
      cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) :=
    isProper_pulledCentre hB hT hS hP hQ ρ j hp q ρ₁ v sq
  obtain ⟨hfS₁, hfS₁dim⟩ := isFlat_and_pure_of_isTwoCartesian_left
    (twoFibreProduct_cartesian v j) hv hvdim
  set zP : rationalChowGroup P.X (b + (n : ℤ)) :=
    rationalChowFlatPullback hP hB q hq n hn b zB with hzP
  set zS₁raw : rationalChowGroup S₁.X ((b - 1) + (n : ℤ)) :=
    rationalChowFlatPullback hS₁ hS (StackOver.twoFibreProductSnd v j) hfS₁ n hfS₁dim (b - 1) zS
    with hzS₁raw
  set zS₁ : rationalChowGroup S₁.X (b + (n : ℤ) - 1) :=
    rationalChowReindex (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega) zS₁raw with hzS₁
  have hFundTop : ∀ {X : StackOver S₀} (hX : IsSeparatedDMFiniteType X) (d : ℤ)
      (c : rationalChowGroup X.X d),
      c = closedSubstackFundamentalChowClass X hX (ClosedSubstack.top X.X) d →
      IsFundamentalRationalClass X hX d c := by
    intro X hX d c hc
    refine ⟨ClosedSubstack.top X.X, ?_, ?_, hc⟩
    · exact ClosedSubstack.isIso_inclusionOver_left_of_forall X _ (fun T w => by
        rw [ClosedSubstack.top_objects_prop]; trivial)
    · exact Exists.choose_spec (closedSubstackFundamentalCycle_existsUnique X hX _ d).exists
  have hReindexFund : ∀ {X : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (W : ClosedSubstack X.X) {d e : ℤ} (h : d = e),
      rationalChowReindex h (closedSubstackFundamentalChowClass X hX W d) =
        closedSubstackFundamentalChowClass X hX W e := by
    intro X hX W d e h
    subst h
    rfl
  have hReindexPush : ∀ {X Y : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (hY : IsSeparatedDMFiniteType Y) (p : StackOver.Hom X Y)
      (hp : IsProperMorphismDMStacks hX hY p) {a b : ℤ} (h : a = b)
      (x : rationalChowGroup X.X a),
      chowProperPushforward ℂ b hX hY p hp (rationalChowReindex h x) =
        rationalChowReindex h (chowProperPushforward ℂ a hX hY p hp x) := by
    intro X Y hX hY p hp a b h x
    subst h
    exact (congrArg (fun y => chowProperPushforward ℂ a hX hY p hp y)
      (rationalChowReindex_rfl x)).trans (rationalChowReindex_rfl _).symm
  have hisoP : IsIso (ClosedSubstack.inclusionOver P (ClosedSubstack.top P.X)).left :=
    ClosedSubstack.isIso_inclusionOver_left_of_forall P _ (fun T w => by
      rw [ClosedSubstack.top_objects_prop]; trivial)
  have hisoS₁ : IsIso (ClosedSubstack.inclusionOver S₁ (ClosedSubstack.top S₁.X)).left :=
    ClosedSubstack.isIso_inclusionOver_left_of_forall S₁ _ (fun T w => by
      rw [ClosedSubstack.top_objects_prop]; trivial)
  refine ⟨hj₁, hp₁, zP, zS₁, ?_, ?_, ?_⟩
  · apply hFundTop hP
    rw [hzP]
    exact flatPullbackFundamentalClass_of_isIsoClosedSubstack hB hP q hq hn
      (ClosedSubstack.top P.X) hisoP zB fB
  · apply hFundTop hS₁
    rw [hzS₁, hzS₁raw,
      flatPullbackFundamentalClass_of_isIsoClosedSubstack hS hS₁
        (StackOver.twoFibreProductSnd v j) hfS₁ hfS₁dim (ClosedSubstack.top S₁.X) hisoS₁ zS fS]
    exact hReindexFund hS₁ _ _
  · have hsqPaste : IsTwoCartesian (StackOver.twoFibreProductSnd v j).left
        cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P).left
        cmp(j,ρ;S,B).left q.left :=
      isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap sq)
        (twoFibreProduct_cartesian v j) rfl rfl)
    obtain ⟨Qp, hQp, hfQp, hsQp⟩ := hsqPaste
    set θ : @Iso (S₁.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (Pseudofunctor.StrongTrans.vcomp (StackOver.twoFibreProductSnd v j).left
          cmp(j,ρ;S,B).left)
        (Pseudofunctor.StrongTrans.vcomp
          cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P).left q.left) :=
      (TwoCartesianSquareAt.mk Qp hQp hfQp hsQp).comm with hθ
    have hE : (StackOver.twoFibreProductLiftWithCells cmp(j,ρ;S,B) q
        (StackOver.twoFibreProductSnd v j)
        cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) θ).1.left.IsFiberwiseEquiv := by
      rw [StackOver.twoFibreProductLiftWithCells_left,
        StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro T
      exact twoCartesianSquareAt_lift_app_isEquivalence Qp _ _ hQp hfQp hsQp (.mk (op T))
    have hpush := pushforward_flatPullback_of_square hB hP hS hS₁ hP
      cmp(j,ρ;S,B) hp q hq n hn
      (StackOver.twoFibreProductSnd v j) hfS₁ hfS₁dim
      cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) hp₁ θ hE
      (𝟙 (StackOver.toOver P)) (dmStackProperIdentity P hP)
      cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) hp₁
      (CategoryTheory.Category.comp_id _) (b - 1) zS
    have hpushID : ∀ x : rationalChowGroup P.X ((b - 1) + (n : ℤ)),
        chowProperPushforward ℂ ((b - 1) + (n : ℤ)) hP hP (𝟙 (StackOver.toOver P))
          (dmStackProperIdentity P hP) x = x :=
      fun x => LinearMap.congr_fun (chowProperPushforward_id ℂ _ hP).2 x
    have hbase : rationalChowFlatPullback hP hB q hq n hn (b - 1)
          (chowProperPushforward ℂ (b - 1) hS hB cmp(j,ρ;S,B) hp zS) =
        chowProperPushforward ℂ ((b - 1) + (n : ℤ)) hS₁ hP
          cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) hp₁
          (rationalChowFlatPullback hS₁ hS (StackOver.twoFibreProductSnd v j) hfS₁ n hfS₁dim
            (b - 1) zS) :=
      (hpushID _).symm.trans hpush
    obtain ⟨eLP'⟩ := eLP
    haveI : Inv(P, rationalSectionPullbackTarget q.left hP.1 hB.1 L) :=
      isInvertible_rationalSectionPullbackTarget q.left hP.1 hB.1 L inferInstance
    have hfcLP : firstChernChowOperation P hP LP (b + (n : ℤ)) zP =
        cast (congrArg (rationalChowGroup P.X)
            (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega))
          (rationalChowFlatPullback hP hB q hq n hn (b - 1)
            (firstChernChowOperation B hB L b zB)) := by
      rw [hzP]
      have hiso := LinearMap.congr_fun
        (@firstChernChowOperation_iso ℂ _ P hP _ LP
          (isInvertible_rationalSectionPullbackTarget q.left hP.1 hB.1 L inferInstance) iLP
          eLP' (b + (n : ℤ)))
        (rationalChowFlatPullback hP hB q hq n hn b zB)
      rw [← hiso]
      exact firstChow_flatPullback hP hB q hq n hn L b zB
    calc firstChernChowOperation P hP LP (b + (n : ℤ)) zP
        = cast (congrArg (rationalChowGroup P.X)
            (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega))
          (rationalChowFlatPullback hP hB q hq n hn (b - 1)
            (firstChernChowOperation B hB L b zB)) := hfcLP
      _ = cast (congrArg (rationalChowGroup P.X)
            (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega))
          (rationalChowFlatPullback hP hB q hq n hn (b - 1)
            (chowProperPushforward ℂ (b - 1) hS hB cmp(j,ρ;S,B) hp zS)) := by rw [idB]
      _ = rationalChowReindex (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega)
            (rationalChowFlatPullback hP hB q hq n hn (b - 1)
              (chowProperPushforward ℂ (b - 1) hS hB cmp(j,ρ;S,B) hp zS)) := rfl
      _ = rationalChowReindex (show (b - 1) + (n : ℤ) = b + (n : ℤ) - 1 by omega)
            (chowProperPushforward ℂ ((b - 1) + (n : ℤ)) hS₁ hP
              cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) hp₁
              (rationalChowFlatPullback hS₁ hS (StackOver.twoFibreProductSnd v j) hfS₁ n hfS₁dim
                (b - 1) zS)) := by rw [hbase]
      _ = chowProperPushforward ℂ (b + (n : ℤ) - 1) hS₁ hP
            cmp((StackOver.twoFibreProductFst v j),ρ₁;S₁,P) hp₁ zS₁ := by
          rw [hzS₁, hzS₁raw]
          exact (hReindexPush hS₁ hP _ hp₁ _ _).symm

end HodgeAtoms.Stack
