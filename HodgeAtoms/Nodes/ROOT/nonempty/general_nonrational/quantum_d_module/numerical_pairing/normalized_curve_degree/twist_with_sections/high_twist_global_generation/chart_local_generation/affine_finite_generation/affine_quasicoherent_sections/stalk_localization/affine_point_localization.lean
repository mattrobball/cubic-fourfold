module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme

open AlgebraicGeometry

public section

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.affine_quasicoherent_sections.stalk_localization.affine_point_localization"]
theorem affine_point_localization
    {X : AlgebraicGeometry.Scheme} {U : X.Opens}
    (hU : AlgebraicGeometry.IsAffineOpen U) (x : U) :
    ∃ e :
        Localization.AtPrime (hU.primeIdealOf x).asIdeal ≃+*
          ↑(X.presheaf.stalk (x : X)),
      Ideal.under _
          (IsLocalRing.maximalIdeal (↑(X.presheaf.stalk (x : X)))) =
        (hU.primeIdealOf x).asIdeal ∧
      ∀ (a : Γ(X, U)) (s : (hU.primeIdealOf x).asIdeal.primeCompl),
        e (IsLocalization.mk' _ a s) =
          @IsLocalization.mk' (Γ(X, U)) _
            ((hU.primeIdealOf x).asIdeal.primeCompl)
            (↑(X.presheaf.stalk (x : X))) _ _
            (hU.isLocalization_stalk x) a s := by
  let S := ↑(X.presheaf.stalk (x : X))
  let p := (hU.primeIdealOf x).asIdeal
  let hLoc : IsLocalization.AtPrime S p := hU.isLocalization_stalk x
  let e : Localization.AtPrime p ≃+* S :=
    (@IsLocalization.algEquiv _ _ p.primeCompl (Localization.AtPrime p) _ _
      inferInstance S _ _ hLoc).toRingEquiv
  refine ⟨e, ?_, ?_⟩
  · exact @IsLocalization.AtPrime.under_maximalIdeal _ _ S _ _ p
      inferInstance hLoc inferInstance
  · intro a s
    exact @IsLocalization.algEquiv_mk' _ _ p.primeCompl
      (Localization.AtPrime p) _ _ inferInstance S _ _ hLoc a s
