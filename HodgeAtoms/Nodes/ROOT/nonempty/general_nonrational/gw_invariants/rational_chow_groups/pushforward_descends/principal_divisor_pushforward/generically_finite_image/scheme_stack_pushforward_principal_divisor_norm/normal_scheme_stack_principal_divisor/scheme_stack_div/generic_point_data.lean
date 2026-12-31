module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.generic_point_data_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.generic_point_data_field_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.generic_point_data_field_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a full-dimensional integral closed substack of the stack of a normal scheme,
a fiberwise equivalence from the scheme stack carries the generic point and gives
the stack-to-scheme function-field isomorphism by generic-point evaluation. -/
@[blueprint "normalSchemeStack_genericPointData"]
theorem normalSchemeStack_genericPointData {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (hS_dim : topologicalKrullDim S = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) SW.W.toStack)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (p : StackInGroupoids.Hom (schemeStack S)
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hp : StackInGroupoids.Hom.IsFiberwiseEquiv p)
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left))) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∃ hξS : StackPoints.ofScheme p (genericPoint S) = ξ,
      ∃ hclosure : closure {ξ} = Set.range (StackPoints.ofScheme p),
      ∃ hξSpec : ∀ z : Spec S.functionField,
      StackPoints.ofObj
        ((p.app
          (.mk (op (Spec S.functionField)))).toFunctor.obj
          (show (schemeStack S).toSchPseudofunctor.obj (.mk (op (Spec S.functionField))) from
            ⟨⟨S.fromSpecStalk (genericPoint S)⟩⟩)) z = ξ,
      ∃ b : functionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ ≃+*
        S.functionField,
      b.toRingHom = genericPointEvaluation
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X
          ξ S p hξSpec := by
  classical
  letI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  obtain ⟨e, he, -⟩ := schemeStackHom_representation
    (show StackInGroupoids.Hom (schemeStack S) (schemeStack S) from p)
  letI : IsIso e := by
    have hb (T : Scheme.{u}) : Function.Bijective (fun f : T ⟶ S => f ≫ e) := by
      letI : ((Pseudofunctor.ofPresheafMap.{u + 1}
          (yoneda.map e)).app (.mk (op T))).toFunctor.IsEquivalence := by
        rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff] at hp
        have h := hp T
        rw [he] at h
        exact h
      exact Pseudofunctor.bijective_app_of_isEquivalence_ofPresheafMap_app
        (yoneda.map e) (.mk (op T))
    obtain ⟨g, hg⟩ := (hb S).2 (𝟙 S)
    change g ≫ e = 𝟙 S at hg
    refine ⟨⟨g, (hb S).1 ?_, hg⟩⟩
    change (e ≫ g) ≫ e = 𝟙 S ≫ e
    rw [Category.assoc, hg, Category.id_comp, Category.comp_id]
  obtain ⟨hξS, hclosure⟩ :=
    normalSchemeStack_genericPointData_points S SW hSW_top U t ht hts p he ξ hξ
  have hξSpec := normalSchemeStack_genericPointData_fieldPoint S p he ξ hξS
  obtain ⟨b, hb⟩ := normalSchemeStack_genericPointData_fieldIso S p he ξ hξSpec
  exact ⟨hξS, hclosure, hξSpec, b, hb⟩

end HodgeAtoms.Stack
