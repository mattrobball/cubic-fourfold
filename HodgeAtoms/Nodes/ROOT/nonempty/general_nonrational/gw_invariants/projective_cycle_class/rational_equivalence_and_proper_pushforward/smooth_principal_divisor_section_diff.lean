module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.line_bundle_section_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.projective_function_as_section_ratio
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_ratio_order

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- On an integral, locally Noetherian, connected complex scheme `W` that is projective and
smooth of relative dimension `d`, every nonzero rational function `g` admits an invertible
sheaf with nonzero global sections `s` and `t` whose Weil divisor coefficients differ by
`ord_E(g)` at each codimension-one point `E`. -/
@[blueprint "smooth_principal_divisor_section_diff"]
theorem smoothPrincipalDivisorSectionDiff
    (d : ℕ) (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsLocallyNoetherian W.left]
    [SmoothOfRelativeDimension d W.hom]
    [IsProjective W.hom] [ConnectedSpace W.left]
    (g : W.left.functionFieldˣ) :
    ∃ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf W.left)
      (s t : Γ(L.obj, ⊤)) (hs : s ≠ 0) (ht : t ≠ 0),
      ∀ E : TauCeti.AlgebraicGeometry.CodimensionOnePoint W.left,
        W.left.ord (g : W.left.functionField) E =
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff
            (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := d) L.obj s hs) E -
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff
            (OfflineLineSectionDivisor.lineBundleSectionDivisor (d := d) L.obj t ht) E := by
  let P : ProjectiveSpace.Presentation W.hom :=
    Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := W.hom))
  obtain ⟨L, s, t, hs, ht, U, hU, e, hRatio⟩ :=
    projectiveFunctionAsSectionRatio (R := ℂ) W P g
  refine ⟨L, s, t, hs, ht, ?_⟩
  intro E
  exact sectionDivisorRatioOrder d W L s t hs ht U hU e g hRatio E

end HodgeAtoms
