module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.fiberwise_equiv_flat_zero
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.equiv_pushforward_pullback_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.stack_flat_pullback_fundamental_class_from_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transfer a flat pullback calculation with a fundamental class across
equivalent presentations of a base change. -/
theorem flatPullback_fundamental_of_equivalent_base_change
    {k : Type u} [Field k] {A B W : StackOver (Spec (CommRingCat.of k))}
    {P Q D : StackInGroupoids.{u}} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (hW : IsSeparatedDMFiniteType W)
    (f : StackOver.Hom A W) (g : StackOver.Hom B W)
    (t : StackInGroupoids.Hom A.X P) (s : StackInGroupoids.Hom B.X Q)
    (p : StackInGroupoids.Hom P D) (q : StackInGroupoids.Hom Q D)
    (b : StackInGroupoids.Hom W.X D)
    (hf : IsTwoCartesian t f.left p b) (hg : IsTwoCartesian s g.left q b)
    (e : StackInGroupoids.Hom P Q) (he : e.IsFiberwiseEquiv)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (e.vcomp q) p)
    (ff : IsFlatMorphismDMStacks f.left) (fg : IsFlatMorphismDMStacks g.left)
    (d : ℕ) (df : IsPureRelativeDimensionDMStacks f.left d)
    (dg : IsPureRelativeDimensionDMStacks g.left d) (i : ℤ)
    (J : ClosedSubstack Q) (x : rationalChowGroup W.X i)
    (hx : rationalChowFlatPullback hA hW f ff d df i x =
      closedSubstackFundamentalChowClass A hA ((J.inverseImage e).inverseImage t) (i + d)) :
    rationalChowFlatPullback hB hW g fg d dg i x =
      closedSubstackFundamentalChowClass B hB (J.inverseImage s) (i + d) := by
  let idD := Pseudofunctor.StrongTrans.id D.toSchPseudofunctor
  have sq : IsTwoCartesian e p q idD := by
    let w := cell ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id D)
      w.hom.as ?_
    intro U
    rw [← Pseudofunctor.StrongTrans.isoApp_hom]
    infer_instance
  have hc : IsTwoCartesian (t.vcomp e) f.left q b :=
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) b)
      (isTwoCartesian_paste_left sq hf rfl rfl)
  obtain ⟨l, hl, ⟨j, hj⟩, ⟨τ⟩⟩ := exists_equiv_over_of_isTwoCartesian (t.vcomp e) f s g hc hg
  have iso : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.left.vcomp g.left) f.left :=
    Pseudofunctor.StrongTrans.isoMk (fun a => asIso (j.app a)) (fun h => j.naturality h)
  obtain ⟨hp, fl, dl⟩ := equiv_isProper_flat_pureDimensionZero hA hB l hl
  obtain ⟨flg, dlg, comp⟩ :=
    rationalChowFlatPullback_comp_zero hA hB hW l g fl fg d dl dg
  let lg : StackOver.Hom A W :=
    Over.homMk (l.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w l])
  have eq := dmFlatPullbackIsoInvariance hA hW lg f iso flg ff d dlg df i
  have heq : (J.inverseImage s).inverseImage l.left = (J.inverseImage e).inverseImage t := by
    have := J.isClosedUnderIsomorphisms
    apply closedSubstack_eq_of_pointwise
    intro T y
    refine ((ClosedSubstack.mem_inverseImage_iff _ _ T y).trans
      (ClosedSubstack.mem_inverseImage_iff J s T _)).trans ?_
    refine Iff.trans ?_ ((ClosedSubstack.mem_inverseImage_iff _ _ T y).trans
      (ClosedSubstack.mem_inverseImage_iff J e T _)).symm
    exact (J.objects.prop T).prop_iff_of_iso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp τ T)).app y)
  have cancel := chowProperPushforward_flatPullback_of_equiv hA hB l hl hp fl dl (i + d)
  refine (cancel _).symm.trans ((congrArg (chowProperPushforward k (i + d) hA hB l hp) ?_).trans (cancel _))
  rw [← eq, comp i x] at hx
  refine hx.trans ?_
  rw [rationalChowFlatPullback_closedSubstackFundamentalChowClass]
  exact ((closedSubstackFundamentalChowClass_reindex (X := A) hA
    ((J.inverseImage s).inverseImage l.left) (Int.add_zero (i + d))).trans
      (congrArg (fun V => closedSubstackFundamentalChowClass A hA V (i + d)) heq)).symm

end HodgeAtoms.Stack
