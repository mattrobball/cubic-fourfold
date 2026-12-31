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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient.ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_coefficient

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u
/-- Recognize a prescribed cycle as one normalized principal generator by testing its
coefficients on the scheme. The rational function is prescribed on the scheme side. -/
@[blueprint "normal_scheme_principal_cycle_of_coefficients"]
theorem normalScheme_principalCycle_of_coefficients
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
    (t : Z.left.functionFieldˣ)
    (a : rationalCycleGroupDMStack (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      hZ.1 hZ.2.1 hZ.2.2 m)
    (ha : ∀ y : Z.left, rationalCyclePointCoefficient
        (StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack Z.left).toSchPseudofunctor) y)
        ((rationalCycleBasisComparison
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ m).choose a) =
        ((TauCeti.AlgebraicGeometry.AlgebraicCycle.div t y : ℤ) : ℚ)) :
    ∃ g : (substackFunctionField
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) ZW)ˣ,
      cyclePushforward
        ⟨νZ.sourceWhole.isDeligneMumford, νZ.sourceWhole.isSeparated,
          νZ.sourceWhole.isFiniteType⟩
        hZ
        (show νZ.source.toOver ⟶
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).toOver from
          νZ.nu ≫ ClosedSubstack.inclusionOver _ ZW.W)
        (normalization_pushforward_proper _ ZW νZ) m
        (IntegralSubstack.principalDivisor K _ m ZW hZW_dim νZ g) = a := by
  letI : Z.left.Over (Spec (CommRingCat.of K)) := ⟨Z.hom⟩
  have : LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (LocallyOfFiniteType Z.hom)
  have : IsSeparated (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (IsSeparated Z.hom)
  have : QuasiCompact (Z.left ↘ Spec (CommRingCat.of K)) :=
    inferInstanceAs (QuasiCompact Z.hom)
  let e := (rationalCycleBasisComparison
    (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) hZ m).choose
  obtain ⟨s, hs⟩ := normalSchemeStack_principalDivisor_pointCoefficient m hm Z.left hZ_dim hZ
    ZW hZW_top hZW_dim νZ e (rationalCycleBasisComparison _ hZ m).choose_spec
  let g := Units.map s.symm.toMonoidHom t
  have hg : Units.map s.toMonoidHom g = t := Units.ext (s.apply_symm_apply t.val)
  refine ⟨g, e.injective ?_⟩
  apply rationalCyclePointCoefficient_ext
  intro x
  obtain ⟨y, hy⟩ := (isHomeomorph_stackPointsOfScheme_id Z.left).surjective x
  rw [← hy]
  refine (hs g y).trans ?_
  rw [hg]
  exact (ha y).symm

end HodgeAtoms.Stack
