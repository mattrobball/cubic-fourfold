module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.detecting_of_fg_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family.pairing_spans_fg.projective
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing

@[expose] public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- On a smooth projective complex variety, finitely many invertible sheaves detect numerical
triviality of one-cycles. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_ring_domains.bounded_energy_support.numerical_detecting_family"]
theorem HodgeAtoms.exists_finite_numerical_detecting_family
    (V : SmoothProjectiveComplexVariety) :
    ∃ (b : ℕ) (M : Fin b → TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme),
      ∀ z : oneCycleGroup V.scheme, (∀ j, oneCyclePairing V.structureMap (M j) z = 0) →
        ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme,
          oneCyclePairing V.structureMap L z = 0 := by
  have hfg := pairing_spans_fg_of_isProjective V.structureMap
  have hdet := detecting_of_fg_span (oneCyclePairing V.structureMap) hfg
  obtain ⟨b, j, hj⟩ := hdet
  exact ⟨b, j, fun z hz L => hj z hz L⟩
