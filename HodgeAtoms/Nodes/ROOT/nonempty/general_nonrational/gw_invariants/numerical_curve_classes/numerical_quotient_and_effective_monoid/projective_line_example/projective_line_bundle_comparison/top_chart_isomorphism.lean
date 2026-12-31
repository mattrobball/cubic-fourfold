module
public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/-- For an affine scheme, the top affine chart embeds isomorphically into the projective bundle glued from its affine charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.top_chart_isomorphism"]
theorem HodgeAtoms.projectiveBundle_topChart_isIso (X : Scheme.{u}) [IsAffine X]
    (F : X.Modules) [F.IsQuasicoherent] :
    IsIso (colimit.ι ((projectiveBundleGluingData F).functor) ⟨⊤, isAffineOpen_top X⟩) := by
  apply (colimit.isColimit ((projectiveBundleGluingData F).functor)).isIso_ι_app_of_isTerminal
  exact IsTerminal.ofUniqueHom (fun (U : X.affineOpens) => homOfLE (show U.1 ≤ ⊤ from le_top))
    (fun _ _ => rfl)
