module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.cochain_coefficient_naturality.pullback_cup_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Coefficient extension preserves the Alexander–Whitney cup on homogeneous classes (homogeneous step of the rational/complex comparison). -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison.cup_compatibility"]
theorem cup_compatibility (N : ℕ)
    (Y : Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [AlgebraicGeometry.SmoothOfRelativeDimension N Y.hom]
    [AlgebraicGeometry.IsProjective Y.hom] [ConnectedSpace Y.left] :
    let X := AlgebraicGeometry.ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    let HQmod : ℕ → ModuleCat.{0} ℚ := fun k => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k).obj (Opposite.op T)
    let HCmod : ℕ → ModuleCat.{0} ℂ := fun k => (TauCeti.singularCohomologyFunctor
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).obj (Opposite.op T)
    let HQ : ℕ → Type := fun k => T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC := fun k => ↑(HCmod k)
    let V_Q := DirectSum ℕ HQ
    let V_C := DirectSum ℕ (fun k => Cohomology ℂ T k)
    letI : AlgebraicGeometry.Smooth Y.hom :=
      AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℚ) T))).toLinearEquiv
    let e_C : ∀ j, HC j ≃ₗ[ℂ] Cohomology ℂ T j := fun j =>
      ((Iso.refl _).trans
        ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
          (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
    let j_QC : V_Q →+ V_C :=
      DirectSum.map (fun k =>
        ((e_C k).toAddEquiv.toAddMonoidHom).comp
          (((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.toAddEquiv.toAddMonoidHom).comp
            (((rationalToComplexBettiCoefficients T).1.2.1 k).hom.toAddMonoidHom.comp
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm.toAddEquiv.toAddMonoidHom))))
    ∀ (p q : ℕ) (a : HQ p) (b : HQ q) (h : p + q = 2 * N),
      h ▸ e_C (p + q) (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
        (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
        (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
        (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
        ((e_C p).symm ((j_QC (DirectSum.of HQ p a)) p))
        ((e_C q).symm ((j_QC (DirectSum.of HQ q b)) q)))
      = (j_QC (DirectSum.of HQ (2 * N)
          (h ▸ T.singularCup ℚ (R := ModuleCat.of ℚ ℚ) (S := ModuleCat.of ℚ ℚ)
            (T := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) (N := ModuleCat.of ℚ ℚ)
            (P := ModuleCat.of ℚ ℚ) (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b))) (2 * N) := by
  intro X T _HQmod HCmod HQ HC VQ VC _e_Q eQ eC p q a b h
  obtain ⟨-, hcup, -⟩ := HodgeAtoms.rationalToComplex_pullback_cup_unit (𝟙 T)
  letI : AlgebraicGeometry.Smooth Y.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  let j : ∀ k, HQ k → HC k := fun k x =>
    (actualComplexPointSingularCohomologyULiftIso Y ℂ k).hom
      (((rationalToComplexBettiCoefficients T).1.2.1 k).hom
        ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).inv x))
  let BQ := ModuleCat.of ℚ ℚ
  let BC := ModuleCat.of ℂ ℂ
  let R := ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)
  let j0 : ∀ k, HQ k → HC k := fun k x =>
    (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) k).mapIso
          (singularCochainULiftIso ℚ T).1).inv ≫
        (singularCoefficientChange (algebraMap ℚ ℂ) T).1.2 k ≫
          R.map ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ) (ComplexShape.up ℕ)
            k).mapIso (singularCochainULiftIso ℂ T).1).hom).hom x
  have hj0 : ∀ k (x : HQ k), j k x = j0 k x := by
    intro k x
    rfl
  have hj : ∀ k (x : HQ k),
      (eC (DirectSum.of HQ k x)) k = eQ k (j k x) := by
    intro k x
    let f : ∀ i, HQ i →+ ↑H^i(T; ℂ) := fun i =>
      (eQ i).toAddEquiv.toAddMonoidHom.comp
        ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv.toAddEquiv.toAddMonoidHom.comp
          ((ModuleCat.Hom.hom ((rationalToComplexBettiCoefficients T).1.2.1 i)).toAddMonoidHom.comp
            (actualComplexPointSingularCohomologyULiftIso Y ℚ i).toLinearEquiv.symm.toAddEquiv.toAddMonoidHom))
    change (DirectSum.map f (DirectSum.of HQ k x)) k = eQ k (j k x)
    calc
      (DirectSum.map f (DirectSum.of HQ k x)) k = f k ((DirectSum.of HQ k x) k) :=
        DirectSum.map_apply f k (DirectSum.of HQ k x)
      _ = f k x := by simp
      _ = eQ k (j k x) := by rfl
  simp only [hj, LinearEquiv.symm_apply_apply]
  let cq : HQ (p + q) :=
    T.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ)
      (P := BQ) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      p q (p + q) rfl a b
  let cc : HC (p + q) :=
    T.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC)
      (P := BC) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
      p q (p + q) rfl (j p a) (j q b)
  have hRaw : j (p + q)
      (T.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ)
        (P := BQ) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q (p + q) rfl a b) =
      T.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC)
        (P := BC) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q (p + q) rfl (j p a) (j q b) := by
    change j0 (p + q)
        (T.singularCup ℚ (R := BQ) (S := BQ) (T := BQ) (M := BQ) (N := BQ)
          (P := BQ) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
          p q (p + q) rfl a b) =
      T.singularCup ℂ (R := BC) (S := BC) (T := BC) (M := BC) (N := BC)
        (P := BC) (MonoidalCategory.leftUnitor _).inv (MonoidalCategory.leftUnitor _).hom
        p q (p + q) rfl (j0 p a) (j0 q b)
    exact hcup p q a b
  have jTransport {n m : ℕ} (e : n = m) (x : HQ n) :
      j m (e ▸ x) = e ▸ j n x := by
    cases e
    rfl
  have eTransport {n m : ℕ} (e : n = m) (x : HC n) :
      eQ m (e ▸ x) = e ▸ eQ n x := by
    cases e
    rfl
  calc
    h ▸ eQ (p + q) cc = h ▸ eQ (p + q) (j (p + q) cq) :=
      congrArg (fun z => h ▸ eQ (p + q) z) hRaw.symm
    _ = eQ (2 * N) (h ▸ j (p + q) cq) := (eTransport h (j (p + q) cq)).symm
    _ = eQ (2 * N) (j (2 * N) (h ▸ cq)) :=
      congrArg (eQ (2 * N)) (jTransport h cq).symm

end HodgeAtoms
