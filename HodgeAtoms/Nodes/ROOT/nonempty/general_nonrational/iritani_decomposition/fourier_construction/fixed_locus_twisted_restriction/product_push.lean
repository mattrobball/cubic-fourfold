module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_fundamental
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_first_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A flat-proper correspondence on a proper image of the whole fundamental
class is computed on any Cartesian presentation of their product. -/
theorem bigJFixed_product_push {K : Type} [Field K]
    {Y J R W P : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y) (hJ : IsSeparatedDMFiniteType J)
    (hR : IsSeparatedDMFiniteType R) (hW : IsSeparatedDMFiniteType W)
    (hP : IsSeparatedDMFiniteType P)
    (j : StackOver.Hom J Y) (hj : IsProperMorphismDMStacks hJ hY j)
    (f : StackOver.Hom R Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (v : StackOver.Hom W J) (u : StackOver.Hom W R)
    (hu : IsProperMorphismDMStacks hW hR u)
    (sq : IsTwoCartesian v.left u.left j.left f.left)
    (r : StackOver.Hom R P) (hr : IsProperMorphismDMStacks hR hP r)
    (w : StackOver.Hom W P) (hw : IsProperMorphismDMStacks hW hP w)
    (e : Nonempty ((u.left ≫ r.left : W.X.toSchPseudofunctor ⟶ P.X.toSchPseudofunctor) ≅ w.left))
    (a b : ℤ) (deg : a + n = b) :
    chowProperPushforward K b hR hP r hr
      (rationalChowReindex deg (rationalChowFlatPullback hR hY f hf n hn a
        (chowProperPushforward K a hJ hY j hj
          (closedSubstackFundamentalChowClass J hJ (ClosedSubstack.top _) a)))) =
    chowProperPushforward K b hW hP w hw
      (closedSubstackFundamentalChowClass W hW (ClosedSubstack.top _) b) := by
  subst b
  obtain ⟨hv, hd⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sq) hf hn
  have bc := chowProperPushforward_flatPullback_of_isTwoCartesian hJ hY hR hW
    j hj f hf n hn v hv hd u hu sq a
  have ht {U V : StackInGroupoids.{0}} (m : StackInGroupoids.Hom U V) :
      (ClosedSubstack.top V).inverseImage m = ClosedSubstack.top U := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T x
    apply propext
    exact (ClosedSubstack.mem_inverseImage_iff (ClosedSubstack.top V) m T x).trans (by
      change _ ↔ (ClosedSubstack.top U).objects.prop T x
      rw [ClosedSubstack.top_objects_prop, ClosedSubstack.top_objects_prop]
      exact Iff.rfl)
  have ht' := (rationalChowFlatPullback_closedSubstackFundamentalChowClass
    (d := a) hW hJ v hv hd (ClosedSubstack.top _)).trans
    (congrArg (fun Q => closedSubstackFundamentalChowClass W hW Q (a + n))
      (ht (U := W.X) (V := J.X) v.left))
  have bx := LinearMap.congr_fun bc
    (closedSubstackFundamentalChowClass J hJ (ClosedSubstack.top _) a)
  simp only [LinearMap.comp_apply] at bx
  rw [bx, ht', chowProperPushforward_comp_eq_of_iso hW hR hP u r w hu hr hw e,
    LinearMap.comp_apply]
  rfl

end HodgeAtoms
