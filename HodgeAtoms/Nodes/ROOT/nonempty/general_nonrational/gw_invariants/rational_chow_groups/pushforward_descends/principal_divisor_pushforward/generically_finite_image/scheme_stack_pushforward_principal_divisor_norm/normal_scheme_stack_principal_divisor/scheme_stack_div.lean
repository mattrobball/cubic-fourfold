module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_div
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.dimension_k
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div.off_dimension_k

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- For a normal integral separated quasi-compact locally-of-finite-type scheme `S` of dimension
`k + 1` (`0 ≤ k`) over a field `K`, viewed as a stack over `Spec K`, and the generic point `ξ` of
the whole integral closed substack `SW` (the closure of `ξ` is the image of an étale surjective
scheme atlas of `SW`), there is a ring isomorphism `b : R(ξ) ≃+* K(S)` under which the stack
principal cycle `div ξ g` at the stack point of each scheme point `y` is the coefficient at `y` of
TauCeti's scheme principal cycle `AlgebraicCycle.div (b g)`. -/
@[blueprint "generically_finite_image.normal_scheme_stack_div_eq_scheme_div"]
theorem normalSchemeStack_div_eq_schemeDiv {K : Type u} [Field K]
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
      (t.vcomp (ClosedSubstack.inclusionOver _ SW.W).left))) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∃ b : functionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ ≃+*
      S.functionField,
      ∀ (g : (functionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ)ˣ)
        (y : S),
        div (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ξ g
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) =
          TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map b.toMonoidHom g) y := by
  classical
  obtain ⟨b, hdim⟩ := normalSchemeStack_div_eq_schemeDiv_atDimensionK
    k hk S hS_dim SW hSW_top hSW_dim U t ht hts ξ hξ
  refine ⟨b, ?_⟩
  intro g y
  by_cases hd : ∃ m : ℕ, @height _ (specializationPreorder
      (StackPoints (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X))
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y) = m ∧
      (m : ℤ) = k
  · exact hdim g y hd
  · exact normalSchemeStack_div_eq_schemeDiv_offDimensionK
      k hk S hS_dim SW hSW_top hSW_dim U t ht hts ξ hξ b g y hd

end HodgeAtoms.Stack
