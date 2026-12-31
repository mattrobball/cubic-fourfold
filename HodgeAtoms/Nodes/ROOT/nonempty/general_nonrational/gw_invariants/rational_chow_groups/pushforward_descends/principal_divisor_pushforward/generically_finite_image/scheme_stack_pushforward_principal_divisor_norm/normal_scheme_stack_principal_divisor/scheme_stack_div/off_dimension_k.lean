module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.off_dimension_k_stack_div_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.off_dimension_k_scheme_div_zero
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import TauCeti.AlgebraicGeometry.Chow.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Away from dimension `k`, the stack and scheme principal coefficients agree for any field
isomorphism. -/
@[blueprint "normal_scheme_stack_div_eq_scheme_div_off_dimension_k"]
theorem normalSchemeStack_div_eq_schemeDiv_offDimensionK {K : Type u} [Field K]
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
    (ξ : StackPoints
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
    (hξ : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left)))
    (b : functionField
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ ≃+*
      S.functionField) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∀ (g : (functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ)ˣ)
      (y : S),
      ¬ (∃ m : ℕ, @height _ (specializationPreorder
        (StackPoints (StackOver.ofAlgSpace
          (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X))
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) = m ∧
        (m : ℤ) = k) →
      div (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ g
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map b.toMonoidHom g) y := by
  intro g y hd
  have key := normalSchemeStack_stackDiv_eq_zero_offDimensionK k hk S hS_dim SW hSW_top hSW_dim
    U t ht hts ξ hξ g y hd
  have hy : y ∉ Chow.pointsOfDimension S k := by
    intro hmem
    obtain ⟨m, hm, hmk⟩ := Chow.mem_pointsOfDimension.mp hmem
    let e := (isHomeomorph_stackPointsOfScheme_id S).homeomorph
    let _ : Preorder (StackPoints (schemeStack S)) := specializationPreorder _
    let o : S ≃o StackPoints (schemeStack S) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ e.isInducing.specializes_iff (x := b) (y := a) }
    exact hd ⟨m, (Order.height_orderIso o y).trans hm, hmk⟩
  have key2 := normalSchemeStack_schemeDiv_eq_zero_offDimensionK k hk S hS_dim ξ b g y hy
  rw [key, key2]

end HodgeAtoms.Stack
