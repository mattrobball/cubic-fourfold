module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry Opposite

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.basic_open_localization"]
theorem basicOpenSections_localize {X : Scheme} (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent] :
    (∀ f : Γ(X, U), IsLocalization.Away f Γ(X, X.basicOpen f)) ∧
      IsLocalizing (modulesSpecToSheaf.obj (F.restrict hU.fromSpec)) := by
  constructor
  · intro f
    exact hU.isLocalization_basicOpen f
  · let G := F.restrict hU.fromSpec
    change IsLocalizing (modulesSpecToSheaf.obj G)
    rw [← isLocalizing_iff_of_iso (modulesSpecToSheaf.mapIso (asIso G.fromTildeΓ))]
    exact isLocalizing_tilde _
