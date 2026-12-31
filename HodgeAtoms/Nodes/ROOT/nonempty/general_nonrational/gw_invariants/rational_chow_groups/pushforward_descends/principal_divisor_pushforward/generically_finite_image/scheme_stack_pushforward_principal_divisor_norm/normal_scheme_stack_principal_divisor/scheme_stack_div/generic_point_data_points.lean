module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Triangulated.Subcategory
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import StacksFrontier.AlgebraicGeometry.Spaces.UniversalHomeomorphismRepresentable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A scheme automorphism induces a map to the scheme stack that sends the generic point
to the chart generic point, with image equal to the closure of that point. -/
@[blueprint "normalSchemeStack_genericPointData_points"]
theorem normalSchemeStack_genericPointData_points {K : Type u} [Field K]
    (S : Scheme.{u}) [S.Over (Spec (.of K))] [AlgebraicGeometry.IsIntegral S]
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) SW.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (p : StackInGroupoids.Hom (schemeStack S)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    {e : S ⟶ S} [IsIso e]
    (hp : p = schemeStackMap e)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left))) :
    ∃ hξS : StackPoints.ofScheme p (genericPoint S) = ξ,
      closure {ξ} = Set.range (StackPoints.ofScheme p) := by
  classical
  have hp_eq : StackPoints.ofScheme p =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ∘ e := by
    subst hp
    funext s
    have h := StackPoints.ofScheme_precomp
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) e s
    have he : (Pseudofunctor.ofPresheafMap (yoneda.map e)).vcomp
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) = schemeStackMap e := by
      apply strongTrans_eq_of_pt
      intro T x
      rfl
    rw [he] at h
    exact h
  -- Step 2: `Set.range (StackPoints.ofScheme (t ≫ incl)) = Set.univ`.
  have hrange_t : Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left)) = Set.univ := by
    obtain ⟨ι, -, hιmk⟩ := ClosedSubstack.exists_isClosedEmbedding_points SW.W
    have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
      ⟨ht.1, ht.2.1, fun A a => (ht.2.2 A a).imp fun R' hR' => hR'.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
        infer_instance⟩
    have hsurj : Function.Surjective (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_surjective SW.W.toStack ⟨U, t, hsmooth, hts⟩
    ext η
    simp only [Set.mem_univ, iff_true]
    refine Quot.inductionOn η fun a => ?_
    have ha_mem : SW.W.objects.prop ⟨op a.S⟩ a.x := by
      rw [hSW_top]
      trivial
    let aW : StackFieldPoint SW.W.toStack.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField, ⟨a.x, ha_mem⟩⟩
    obtain ⟨u, hu⟩ := hsurj (Quot.mk _ aW)
    refine ⟨u, ?_⟩
    have hcomp : ι (StackPoints.ofScheme t u) =
        StackPoints.ofScheme (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left) u :=
      hιmk ⟨Spec (U.residueField u), ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩, _⟩
    rw [← hcomp, hu]
    exact hιmk aW
  -- Step 3: Use the homeomorphism `S ≃ₜ StackPoints (schemeStack S)` to identify `genericPoint S` and `ξ`.
  have hhomeo : IsHomeomorph (StackPoints.ofScheme p) := by
    rw [hp_eq]
    exact (isHomeomorph_stackPointsOfScheme_id S).comp (Stacks.AlgebraicGeometry.isHomeomorph_of_isIso e)
  have hrange_p : Set.range (StackPoints.ofScheme p) = Set.univ :=
    hhomeo.surjective.range_eq
  have hcl_ξ : closure ({ξ} : Set _) = Set.univ := hξ.trans hrange_t
  obtain ⟨s, hs⟩ := hhomeo.surjective ξ
  have hcl_s : closure ({s} : Set S) = Set.univ := by
    have himg := hhomeo.isClosedMap.closure_image_eq_of_continuous hhomeo.continuous ({s} : Set S)
    rw [Set.image_singleton, hs, hcl_ξ] at himg
    apply Set.eq_univ_of_forall
    intro x
    have hx : StackPoints.ofScheme p x ∈ StackPoints.ofScheme p '' closure ({s} : Set S) := by
      rw [← himg]
      trivial
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [← hhomeo.injective hyx]
  have hs_eq : s = genericPoint S :=
    (show IsGenericPoint s (Set.univ : Set S) from hcl_s).eq (genericPoint_spec S)
  refine ⟨by rw [← hs_eq, hs], hcl_ξ.trans hrange_p.symm⟩

end HodgeAtoms.Stack
