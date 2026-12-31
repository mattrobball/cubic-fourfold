module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.scheme_stack_pushforward_principal_divisor_norm.normal_scheme_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.api
import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.ext

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For a normal integral scheme `Z` over `Spec K` of topological Krull dimension `m + 1`,
viewed as its associated stack `X_Z`, the pushforward of the principal divisor of a nonzero
rational function on a whole integral closed substack corresponds, under the rational cycle basis
comparison, to the scheme principal cycle of the transported rational function: there are a ring
isomorphism `s` of function fields, an `m`-cycle `β` on `Z` which is the principal cycle
`div (s g)`, and an `m`-cycle `γ` on `X_Z` with the same coefficients at scheme points, such that
the basis comparison sends the pushed-forward principal divisor to `1 ⊗ γ`. -/
@[blueprint "normal_scheme_stack_principal_divisor_basis_comparison"]
theorem normalSchemeStack_principalDivisor_basisComparison
    {K : Type u} [Field K]
    (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left]
    [IsNormalScheme Z.left]
    [IsSeparated Z.hom]
    [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom]
    [IsLocallyNoetherian Z.left]
    (hZ : IsDeligneMumford
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (m : ℤ) (hm : 0 ≤ m)
    (hZ_dim : topologicalKrullDim Z.left =
      if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ZW : IntegralSubstack.IntegralClosedSubstack
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (hZW_top : ZW.W.objects.prop = ⊤)
    (hZW_dim : ZW.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (νZ : IntegralSubstack.normalizationDatum
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)
    (g : (substackFunctionField
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)ˣ) :
    ∃ (s : substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW ≃+*
      Z.left.functionField)
      (β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left m)
      (γ : cyclesOfDimension
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X m),
      (β : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) =
          TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom g) ∧
        (∀ y : Z.left, (β : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y =
          (γ : Function.locallyFinsuppWithin
              (Set.univ : Set (StackPoints
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)) ℤ)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y)) ∧
        (rationalCycleBasisComparison
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ m).choose
          (cyclePushforward
            ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
              νZ.sourceWhole.isFiniteType⟩
            hZ
            (show νZ.source.toOver ⟶
                (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).toOver from
              νZ.nu ≫ ClosedSubstack.inclusionOver _ ZW.W)
            (normalization_pushforward_proper _ ZW νZ) m
            (IntegralSubstack.principalDivisor K _ m ZW hZW_dim νZ g)) =
          (1 : ℚ) ⊗ₜ[ℤ] γ := by
  classical
  let : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType Z.hom)
  have : IsSeparated (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (IsSeparated Z.hom)
  have : QuasiCompact (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (QuasiCompact Z.hom)
  have heB := (rationalCycleBasisComparison
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ m).choose_spec
  obtain ⟨s, hs⟩ := normalSchemeStack_principalDivisor_pointCoefficient m hm Z.left hZ_dim hZ
    ZW hZW_top hZW_dim νZ
    (rationalCycleBasisComparison
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ m).choose heB
  have hn : topologicalKrullDim Z.left = ((m + 1).toNat : WithBot ℕ∞) := by
    rw [hZ_dim, ite_eq_left (by omega)]
  have hmem : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom g) ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left m := by
    rw [TauCeti.AlgebraicGeometry.Chow.mem_cyclesOfDimension_iff]
    intro x hx
    have hx0 : TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom g) x ≠ 0 :=
      hx
    have hco : Order.coheight x = 1 := by
      by_contra hne
      apply hx0
      rw [TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply]
      exact Scheme.ord_eq_zero_of_coheight_neq_one hne _
    have hmemx := (TauCeti.AlgebraicGeometry.Chow.coheight_eq_one_iff_mem_pointsOfDimension
      K hn).1 hco
    rwa [show ((m + 1).toNat : ℤ) - 1 = m by
      have hcast : ((m + 1).toNat : ℤ) = m + 1 := Int.toNat_of_nonneg (by omega)
      omega] at hmemx
  obtain ⟨eCyc, heCyc⟩ := exists_addEquiv_cyclesOfDimension_schemeStack Z.left m
  let β : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension Z.left m :=
    ⟨TauCeti.AlgebraicGeometry.AlgebraicCycle.div (Units.map s.toMonoidHom g), hmem⟩
  let γ : cyclesOfDimension (schemeStack Z.left) m := eCyc.symm β
  have hγeq : eCyc γ = β := AddEquiv.apply_symm_apply _ _
  have hγ : ∀ y : Z.left, (β : AlgebraicGeometry.AlgebraicCycle Z.left ℤ) y =
      (γ : Function.locallyFinsuppWithin
          (Set.univ : Set (StackPoints (schemeStack Z.left))) ℤ)
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y) := by
    intro y
    rw [← hγeq]
    exact heCyc γ y
  refine ⟨s, β, γ, rfl, hγ, ?_⟩
  apply rationalCyclePointCoefficient_ext
  intro x
  obtain ⟨y, hy⟩ := (isHomeomorph_stackPointsOfScheme_id Z.left).surjective x
  rw [← hy]
  refine (hs g y).trans ?_
  refine Eq.trans ?_ (rationalCyclePointCoefficient_tmul (StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y) 1 γ).symm
  rw [mul_one]
  exact congrArg (fun n : ℤ => (n : ℚ)) (hγ y)

end HodgeAtoms.Stack
