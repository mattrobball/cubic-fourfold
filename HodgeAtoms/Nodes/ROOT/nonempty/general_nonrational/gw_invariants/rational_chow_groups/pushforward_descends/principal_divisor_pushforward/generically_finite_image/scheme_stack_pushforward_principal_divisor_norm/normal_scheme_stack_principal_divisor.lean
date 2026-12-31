module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.principal_cycle_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor.scheme_stack_div
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TensorProduct
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- For a normal integral separated quasi-compact locally-of-finite-type scheme `S` of dimension
`k + 1` (`0 ≤ k`) over a field `K`, viewed as a stack over `Spec K`, the pushforward of the
principal divisor of a rational function from any normalization agrees pointwise, under the cycle
basis comparison `e` and the canonical isomorphism `s : K(S_stack) ≃+* K(S)`, with TauCeti's
scheme principal cycle `AlgebraicCycle.div (s r)`. -/
@[blueprint "generically_finite_image.normal_scheme_stack_principal_divisor"]
theorem normalSchemeStack_principalDivisor_pointCoefficient {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (S : Scheme.{u}) [S.Over (Spec (.of K))]
    [IsIntegral S] [IsNormalScheme S]
    [IsSeparated (S ↘ Spec (.of K))]
    [LocallyOfFiniteType (S ↘ Spec (.of K))]
    [QuasiCompact (S ↘ Spec (.of K))]
    (hS_dim : topologicalKrullDim S = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (hS : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (SW : IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))))
    (hSW_top : SW.W.objects.prop = ⊤)
    (hSW_dim : SW.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νS : normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)
    (e : rationalCycleGroupDMStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K)))))
        hS.1 hS.2.1 hS.2.2 k ≃ₗ[ℚ]
      (ℚ ⊗[ℤ] cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X k))
    (he : ∀ (W : {W : IntegralClosedSubstack
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.1.W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Surjective) t →
        ∃ (ξ : StackPoints
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)
          (α : cyclesOfDimension
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X k),
          closure {ξ} = Set.range (StackPoints.ofScheme
            (t.vcomp (ClosedSubstack.inclusionOver _ W.1.W).left)) ∧
          (∀ η : StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X,
            closure {η} = closure {ξ} → η = ξ) ∧
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints
              (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).X)) ℤ) =
            Function.locallyFinsuppWithin.single ξ 1 ∧
          e (Finsupp.single W 1) = (1 : ℚ) ⊗ₜ[ℤ] α) :
    haveI := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
    ∃ s : substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW ≃+*
      S.functionField,
      ∀ (r : (substackFunctionField
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))) SW)ˣ)
        (y : S),
        rationalCyclePointCoefficient
          (StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) y)
          (e (cyclePushforward
            ⟨νS.sourceWhole.isDeligneMumford, νS.sourceWhole.isSeparated,
              νS.sourceWhole.isFiniteType⟩
            hS
            (show νS.source.toOver ⟶
                (StackOver.ofAlgSpace
                  (Over.mk (AlgSpace.ofScheme.map (S ↘ Spec (.of K))))).toOver from
              νS.nu ≫ ClosedSubstack.inclusionOver _ SW.W)
            (normalization_pushforward_proper _ SW νS) k
            (principalDivisor K _ k SW hSW_dim νS r))) =
          ((TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom r) y : ℤ) : ℚ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian (S ↘ Spec (.of K))
  obtain ⟨U, t, ht, hts⟩ := SW.etaleAtlas_exists
  obtain ⟨ξ, hξ⟩ := rationalCycleBasisGenericPoint _ hS SW
  obtain ⟨a, ha⟩ := principalCycleNormalization _ hS k e he hk SW hSW_dim U t ht hts ξ
    (hξ U t ht hts)
  obtain ⟨b, hb⟩ := normalSchemeStack_div_eq_schemeDiv k hk S hS_dim SW hSW_top hSW_dim
    U t ht hts ξ (hξ U t ht hts)
  refine ⟨a.trans b, fun r y => ?_⟩
  obtain ⟨α, hα, -, hpush⟩ := ha νS r
  rw [hpush]
  erw [rationalCyclePointCoefficient_tmul, hα, hb]
  simp

end HodgeAtoms.Stack
