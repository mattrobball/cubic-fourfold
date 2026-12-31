module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.coefficient_hom
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- If `Y` and `Y'` are smooth connected projective varieties over `ℂ` and
`e : Y.scheme ≅ Y'.scheme` is an isomorphism compatible with the structure
morphisms to `Spec ℂ`, then `Y` having the Euler triple-root property `P`
implies `Y'` has property `P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance"]
theorem isomorphismInvariance
    (Y Y' : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap)
    (hY : TripleRootProperty Y) : TripleRootProperty Y' := by
  intro A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb'
  obtain ⟨A, hA, φ, hφ, hunit, eb, Φ, hf, hg, _, _⟩ :=
    isomorphismTransportData Y Y' e he A' hA' s m hms φ' deg hφ' hunit' hdeg2' hdeg' L eb'
  have hStarY := hY A hA s m hms φ deg hφ hunit hdeg2' hdeg' L eb
  let R' := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    (↥(effectiveNumericalCurveClasses Y'.structureMap))
    (energyOnEffectiveNumericalClasses Y'.structureMap A')
  have hStarMap := (StarCondition.coefficient_hom (R' := R') Φ.toRingHom _ _).2.2 hStarY
  simpa only [StarCondition, hf, hg] using hStarMap

end HodgeAtoms
