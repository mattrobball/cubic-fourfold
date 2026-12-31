module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
import Hironaka.Scheme.BlowUpSequence.Remark33Iso
import Hironaka.Scheme.BlowUpSequence.PullbackInduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_ring

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry TensorProduct

namespace HodgeAtoms

/-- On `Spec R`, the saturation of the ideal sheaf of `P` by the principal ideal `(g)`, with
`g` a nonzerodivisor, is the ideal sheaf of the union of the colon ideals `(P : g^i)`. -/
theorem specIdealSheaf_saturate_span {R : Type*} [CommRing R] (P : Ideal R) {g : R}
    (hg : g ∈ nonZeroDivisors R) :
    (AlgebraicGeometry.specIdealSheaf P).saturate
        (AlgebraicGeometry.specIdealSheaf (Ideal.span {g})) =
      AlgebraicGeometry.specIdealSheaf
        (⨆ i : ℕ, P.colon {g ^ i}) := by
  have hpow : ∀ i : ℕ, g ^ i ∈ nonZeroDivisors R := fun i => pow_mem hg i
  have hcolon : ∀ i : ℕ,
      (AlgebraicGeometry.specIdealSheaf P).colon
          ((AlgebraicGeometry.specIdealSheaf (Ideal.span {g})) ^ i) =
        AlgebraicGeometry.specIdealSheaf (P.colon {g ^ i}) := by
    intro i
    rw [← AlgebraicGeometry.specIdealSheaf_pow, Ideal.span_singleton_pow]
    rw [AlgebraicGeometry.Remark33.specIdealSheaf_colon P (Ideal.span {g ^ i})
      (AlgebraicGeometry.isInvertible_specIdealSheaf_span_singleton (hpow i))]
    rw [Ideal.colon_span]
  have hiSup : ∀ (Q : ℕ → Ideal R),
      AlgebraicGeometry.specIdealSheaf (⨆ i, Q i) =
        ⨆ i, AlgebraicGeometry.specIdealSheaf (Q i) := by
    intro Q
    apply le_antisymm
    · let J : (AlgebraicGeometry.Spec (CommRingCat.of R)).IdealSheafData :=
        ⨆ i, AlgebraicGeometry.specIdealSheaf (Q i)
      have hJ : J = AlgebraicGeometry.specIdealSheaf
          ((J.ideal ⟨⊤, isAffineOpen_top _⟩).comap
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) :=
        AlgebraicGeometry.eq_specIdealSheaf J
      change AlgebraicGeometry.specIdealSheaf (⨆ i, Q i) ≤ J
      rw [hJ, AlgebraicGeometry.specIdealSheaf_le_iff]
      refine iSup_le fun i => ?_
      have hle : AlgebraicGeometry.specIdealSheaf (Q i) ≤
          AlgebraicGeometry.specIdealSheaf
            ((J.ideal ⟨⊤, isAffineOpen_top _⟩).comap
              (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom) := by
        rw [← hJ]
        exact le_iSup (fun i => AlgebraicGeometry.specIdealSheaf (Q i)) i
      exact (AlgebraicGeometry.specIdealSheaf_le_iff _ _).mp hle
    · exact iSup_le fun i => (AlgebraicGeometry.specIdealSheaf_le_iff _ _).mpr (le_iSup _ i)
  rw [Scheme.IdealSheafData.saturate]
  simp_rw [hcolon]
  exact (hiSup (fun i : ℕ => P.colon {g ^ i})).symm

/-- The chart ideal of the strict transform along `I` of an ideal sheaf `J`, on the chart of
`a ∈ I(U)`, is the saturation by `a` of the extended ideal `J(U)`. -/
theorem chartIdeal_strictTransform {X : Scheme.{u}} (I J : X.IdealSheafData)
    (U : X.affineOpens) (a : I.ideal U) :
    AlgebraicGeometry.chartIdeal I (J.strictTransform I) U a =
      ⨆ i : ℕ,
        (((J.ideal U).map
          (algebraMap Γ(X, U.1) (affineBlowUpAlgebra (I.ideal U) a))).colon
          { (algebraMap Γ(X, U.1) (affineBlowUpAlgebra (I.ideal U) a) a) ^ i }) := by
  let A := affineBlowUpAlgebra (I.ideal U) a
  let g : A := algebraMap Γ(X, U.1) A a
  let chart := AlgebraicGeometry.Scheme.IdealSheafData.blowUp.chart I U a
  have hg : g ∈ nonZeroDivisors A := affineBlowUpGenMemNonZeroDivisors (I.ideal U) a
  have hflat : AlgebraicGeometry.Flat chart := by infer_instance
  have hsat : (((J.comap I.blowUpπ).saturate (I.exceptionalDivisor)).comap chart) =
      ((J.comap I.blowUpπ).comap chart).saturate
        ((I.exceptionalDivisor).comap chart) :=
    AlgebraicGeometry.saturate_comap_of_flat chart
      (J.comap I.blowUpπ)
      (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.isInvertible_comap_π I)
  have htotal : ((J.comap I.blowUpπ).comap chart) =
      AlgebraicGeometry.specIdealSheaf
        ((J.ideal U).map (algebraMap Γ(X, U.1) A)) := by
    simpa [A, chart] using (AlgebraicGeometry.comap_comap_chart
      (I := I) (U := U) (a := a) J)
  have hexc : ((I.exceptionalDivisor).comap chart) =
      AlgebraicGeometry.specIdealSheaf (Ideal.span {g}) := by
    simpa [g, A, chart] using
      (AlgebraicGeometry.Scheme.IdealSheafData.blowUp.comap_exceptionalDivisor_chart
        (I := I) (U := U) (a := a))
  apply AlgebraicGeometry.specIdealSheaf_inj
  rw [← AlgebraicGeometry.comap_chart_eq_specIdealSheaf (I := I)
    (J' := J.strictTransform I) (U := U) (a := a)]
  change ((J.strictTransform I).comap chart) =
    AlgebraicGeometry.specIdealSheaf
      (⨆ i : ℕ,
        (((J.ideal U).map (algebraMap Γ(X, U.1) A)).colon {g ^ i}))
  rw [Scheme.IdealSheafData.strictTransform, Scheme.IdealSheafData.strictTransformAlong]
  rw [hsat, htotal, hexc, specIdealSheaf_saturate_span _ hg]

end HodgeAtoms
