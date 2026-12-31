module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow
public import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_chart
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.principalCartierChowIntersection_existsUnique
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_unit_push
public import StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_chow.api
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.rational_push
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.gysin_scheme_push
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekind.GysinTrivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_chart_zero_fibre
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Chow.StacksHomotopyBridge
open Stacks.WeilCohomology
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct AlgebraicGeometry
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "C₀" => Stacks.Chow.fieldChowSituation ℂ
local notation "L₀(" X ")" => Stacks.AlgebraicGeometry.Scheme.unitModule X

/-- A scheme presentation by a fibrewise equivalence is representable by finite maps. -/
theorem bivariantChartFinite {D : StackOver S₀} {Z : Over S₀}
    (p : StackOver.Hom (schemeOverStack Z) D) (hp : p.left.IsFiberwiseEquiv) :
    IsRepresentableWith
      (fun {A : SchemePresheaf.{0}} {T : Scheme.{0}} (q : A ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{0}) (e : yoneda.obj U ≅ A), IsFinite (yoneda.preimage (e.hom ≫ q))) p.left := by
  refine IsRepresentableWith.of_fiberwiseEquiv p.left hp _ fun T => ?_
  refine ⟨T, Iso.refl _, ?_⟩
  have hid : yoneda.preimage ((Iso.refl (yoneda.obj T)).hom ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by simp
  rw [hid]
  infer_instance

/-- For any family over the affine line with a scheme presentation, the zero
scheme of the parameter on the presentation presents the zero fibre. -/
theorem bivariantZeroChart {D : StackOver S₀} (C : ClosedSubstack D.X)
    (hC : IsSeparatedDMFiniteType (C.toStackOver D))
    (t : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (z : StackInGroupoids.Hom C.toStack (schemeStack S₀))
    (hz : IsTwoCartesian z (C.inclusionOver D).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t)
    (Z : Over S₀) [LocallyOfFiniteType Z.hom] (hZ : IsSeparatedDMFiniteType (schemeOverStack Z))
    (p : StackOver.Hom (schemeOverStack Z) D) (hp : p.left.IsFiberwiseEquiv)
    (τ : Z.left ⟶ 𝔸(PUnit.{1}; S₀)) (hτ : p.left.vcomp t = schemeStackMap τ) :
    let g := τ.appTop (AffineSpace.coord S₀ PUnit.unit)
    let I := Stacks.Divisors.zeroScheme Z.left L₀(Z.left) g
    let A : Over S₀ := Over.mk (I.subschemeι ≫ Z.hom)
    ∃ (hI : IsSeparatedDMFiniteType (schemeOverStack A))
      (q : StackOver.Hom (schemeOverStack A) (C.toStackOver D)),
      IsProperMorphismDMStacks hI hC q ∧ q.left.IsFiberwiseEquiv ∧
      q.left.vcomp (C.inclusionOver D).left = (schemeStackMap I.subschemeι).vcomp p.left ∧
      IsTwoCartesian q.left (schemeStackMap I.subschemeι) (C.inclusionOver D).left p.left := by
  have : IsSeparated Z.hom := schemeStack_isSeparated_of_isSeparatedStack Z hZ.2.1
  have : QuasiCompact Z.hom := schemeStack_quasiCompact_of_isFiniteTypeStack Z hZ.2.2
  obtain ⟨σ, hσ, hs⟩ := exists_finiteChart_zeroFibre C hC t z hz Z.hom p (bivariantChartFinite p hp)
  have he : σ = τ := strictTransform_schemeStackMap_injective (hσ.symm.trans hτ)
  subst σ
  obtain ⟨hI,q,hq,hcomm,hsq⟩ := hs
  exact ⟨hI,q,hq,isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom hsq hp,hcomm,hsq⟩

/-- The inverse image of the zero fibre under any morphism is the zero fibre
of the composite parameter. -/
theorem bivariantParameterFibre {T H : StackOver S₀} (C : ClosedSubstack T.X)
    (t : StackInGroupoids.Hom T.X (schemeStack 𝔸(PUnit.{1}; S₀)))
    (hz : IsTwoCartesian (C.toStackOver T).toBase (C.inclusionOver T).left
      (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) t)
    (r : StackOver.Hom H T) :
    let K := C.inverseImage r.left
    ∃ z : StackInGroupoids.Hom K.toStack (schemeStack S₀),
      IsTwoCartesian z (K.inclusionOver H).left
        (schemeStackMap (AffineSpace.homOfVector (𝟙 S₀) fun _ => 0)) (r.left.vcomp t) := by
  obtain ⟨s, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian r C
  have hs : IsTwoCartesian s.left ((C.inverseImage r.left).inclusionOver H).left
      (C.inclusionOver T).left r.left := ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
  exact ⟨_, isTwoCartesian_paste_left hz hs rfl rfl⟩

end HodgeAtoms.Stack
