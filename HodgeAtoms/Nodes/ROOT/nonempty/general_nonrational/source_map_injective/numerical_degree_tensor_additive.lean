module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import TauCeti.AlgebraicGeometry.LineBundle.Power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.numerical_degree_tensor_additive.one_cycle_pairing_laws
public import Hironaka.AnalyticSpace.KSpace

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The numerical degree `degreeOnNumericalQuotient` respects isomorphism, tensor product,
dual and tensor powers of invertible sheaves. This is the curve-level Euler-degree calculus
(`curveDegreeLaws`) transferred to numerical curve classes via the basis description of
`oneCyclePairing`. -/
@[blueprint "numerical_degree_tensor_additive"]
theorem numericalDegreeTensorAdditive
    {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f] :
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V)
      (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
        (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)),
      degreeOnNumericalQuotient f (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) β =
        degreeOnNumericalQuotient f L β + degreeOnNumericalQuotient f M β) ∧
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf V),
      Nonempty (L ≅ M) →
      ∀ (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
        (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)),
        degreeOnNumericalQuotient f L β = degreeOnNumericalQuotient f M β) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V)
      (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
        (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)),
      degreeOnNumericalQuotient f (TauCeti.AlgebraicGeometry.InvertibleSheaf.dual L) β =
        - degreeOnNumericalQuotient f L β) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V) (n : ℕ)
      (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
        (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)),
      degreeOnNumericalQuotient f (TauCeti.tensorPow L n) β =
        (n : ℤ) * degreeOnNumericalQuotient f L β) ∧
    (∀ (β : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸
        (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker)),
      degreeOnNumericalQuotient f (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial V) β =
        0) := by
  classical
  obtain ⟨hTensor, hIso, hDual, hPow, hTrivial⟩ :=
    oneCyclePairingLaws f
  refine ⟨?_, ⟨?_, ⟨?_, ⟨?_, ?_⟩⟩⟩⟩
  · intro L M β
    refine QuotientAddGroup.induction_on β ?_
    intro z
    simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk]
    exact congrArg (fun φ => φ z) (hTensor L M)
  · intro L M hLM β
    refine QuotientAddGroup.induction_on β ?_
    intro z
    simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk]
    exact congrArg (fun φ => φ z) (hIso L M hLM)
  · intro L β
    refine QuotientAddGroup.induction_on β ?_
    intro z
    simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk]
    exact congrArg (fun φ => φ z) (hDual L)
  · intro L n β
    refine QuotientAddGroup.induction_on β ?_
    intro z
    simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk]
    exact congrArg (fun φ => φ z) (hPow L n)
  · intro β
    refine QuotientAddGroup.induction_on β ?_
    intro z
    simp only [degreeOnNumericalQuotient, QuotientAddGroup.lift_mk]
    exact congrArg (fun φ => φ z) hTrivial

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective
