module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFreeOfRank
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_finite_locally_free_push_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.boundary_virtual_compatibility.finite_representable_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_eval
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.cartesian_finite
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.torsor_comparison
import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))
set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

/-- Pull the mixed space back along a finite locally free change of
classifying scheme, identifying the map on the quotient stack. -/
theorem bigJFixed_cover_square (Y X : AffineEquivariantDMStack ℂ 1)
    (D : StackOver.Hom (stackActionQuotient T Y.stack Y.action) (stackActionQuotient T X.stack X.action))
    (m : StackOver.Hom BT BT)
    (hm : IsTwoCartesian D.left (qMap Y).left (qMap X).left m.left)
    (j : ℤ)
    (a : EdidinGrahamStablePair (K := ℂ) 1 j Y.toStackOver.chowDimension)
    (b : EdidinGrahamStablePair (K := ℂ) 1 j X.toStackOver.chowDimension)
    (g : a.pair.quotient ⟶ b.pair.quotient) [IsFinite g.left] [Flat g.left] (d : ℕ)
    (hg : Stacks.Morphisms.IsFiniteLocallyFreeOfRank g.left d)
    (e : @Iso ((schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
          (BT).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
        (a.classifying.left.vcomp m.left) ((schemeStackMap g.left).vcomp b.classifying.left)) :
    let V := a.mixed (qMap Y)
    let W := b.mixed (qMap X)
    let hV := (Y.comparisons j).mixedDM a
    let hW := (X.comparisons j).mixedDM b
    ∃ (q : StackOver.Hom V W),
      IsTwoCartesian (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left q.left
        (schemeStackMap g.left) (StackOver.twoFibreProductSnd (qMap X) b.classifying).left ∧
      Nonempty ((q.left ≫ (b.toQuotient (qMap X)).left :
        V.X.toSchPseudofunctor ⟶ (stackActionQuotient T X.stack X.action).X.toSchPseudofunctor) ≅
          (a.toQuotient (qMap Y)).left ≫ D.left) ∧
      IsProperMorphismDMStacks hV hW q ∧ IsFlatMorphismDMStacks q.left ∧
      IsPureRelativeDimensionDMStacks q.left 0 ∧
      ∀ (U : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack U) W.X),
        ∃ (P : Scheme.{0}) (f : P ⟶ U) (qV : StackInGroupoids.Hom (schemeStack P) V.X),
          Stacks.Morphisms.IsFiniteLocallyFreeOfRank f d ∧
          IsTwoCartesian qV (schemeStackMap f) q.left t := by
  intro V W hV hW
  let u : StackInGroupoids.Hom V.X (schemeStack a.pair.quotient.left) :=
    (StackOver.twoFibreProductSnd (qMap Y) a.classifying).left
  let v : StackInGroupoids.Hom W.X (schemeStack b.pair.quotient.left) :=
    (StackOver.twoFibreProductSnd (qMap X) b.classifying).left
  have ha : IsTwoCartesian (a.toQuotient (qMap Y)).left u (qMap Y).left a.classifying.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (qMap Y).left a.classifying.left
  have hb : IsTwoCartesian (b.toQuotient (qMap X)).left v (qMap X).left b.classifying.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian (qMap X).left b.classifying.left
  have hc := isTwoCartesian_paste_left hm ha rfl rfl
  obtain ⟨q₀, hq₀, ⟨eq⟩⟩ := exists_isTwoCartesian_of_paste hb e.symm hc
  let L : StackOver.Hom V (stackActionQuotient T X.stack X.action) :=
    Over.homMk ((a.toQuotient (qMap Y)).left ≫ D.left)
      (by rw [Category.assoc, Over.w D, Over.w (a.toQuotient (qMap Y))])
  obtain ⟨q, rfl⟩ := exists_stackOver_hom_of_iso q₀ (b.toQuotient (qMap X)) L eq
  have hsq := isTwoCartesian_swap hq₀
  obtain ⟨hf, hd⟩ := isFlat_and_pure_of_isTwoCartesian_left hsq
    (schemeStackMap_isFlatMorphismDMStacks (φ := g.left))
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := g.left) (n := 0))
  have hr : IsRepresentableWith (HoldsViaSome @IsFinite) q.left :=
    isRepresentableWith_fst_of_isTwoCartesian hq₀
      (schemeMap_isRepresentableWith (P := @IsFinite) g.left inferInstance)
  have hp := isProperMorphismDMStacks_of_holdsViaSome_isFinite hV hW q hr
  refine ⟨q, hsq, ⟨eq⟩, hp, hf, hd, ?_⟩
  intro U t
  let φ : U ⟶ b.pair.quotient.left := yoneda.preimage
    (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj b.pair.quotient.left) (t.vcomp v))
  have hφ : schemeStackMap φ = t.vcomp v := schemeStackMap_preimage_homOfStrongTrans _
  have hpb := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback g.left φ)
  obtain ⟨w, hw, _⟩ := exists_isTwoCartesian_of_paste hsq (eqToIso hφ.symm) hpb
  exact ⟨Limits.pullback g.left φ, Limits.pullback.snd g.left φ, w,
    Stacks.Morphisms.IsFiniteLocallyFreeOfRank.of_isPullback
      (IsPullback.of_hasPullback g.left φ), hw⟩

end HodgeAtoms
