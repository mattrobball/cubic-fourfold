module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.Geometry.Manifold.Complex.Orientation
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.TensorProduct.IsDomain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.rational_complex_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.tau_ceti_poincare_pairing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration.api.rationalIntegrationOldEqNew
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The complexified rational pairing is weight-orthogonal for the transported Hodge structure. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.real_invariance.complex_weight_orthogonality"]
theorem complex_weight_orthogonality
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom]
    [ConnectedSpace Y.left] :
    let X := ComplexPoint Y
    let T : TopCat.{0} := TopCat.of X
    letI : Smooth Y.hom :=
      SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
    let HQ : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
    let HC : ℕ → Type := fun k =>
      T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
    let HQ_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj (Opposite.op T)
    let HC_ulift : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    let H := DirectSum ℕ HQ
    let eULQ : DirectSum ℕ HQ_ulift ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv
    let eULC : DirectSum ℕ HC_ulift ≃ₗ[ℂ] DirectSum ℕ HC :=
      DirectSum.congrLinearEquiv fun k =>
        (actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
    letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
      finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
    letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
    let b : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm).trans
        ((smoothProjectiveTotalBettiCoefficientComparison Y).1.trans eULC)
    let e_Q : ∀ j, HQ j ≃ₗ[ℚ] Cohomology ℚ T j := fun j =>
      (cochainModelComparison ℚ T j).symm.toLinearEquiv
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      (HodgeAtoms.rationalIntegration N Y).comp (DirectSum.congrLinearEquiv e_Q).toLinearMap
    let B_Q : H → H → ℚ := fun α β => rationalIntegration (α * β)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    ∀ (B_Q_form : LinearMap.BilinForm ℚ H),
      (∀ α β : H, B_Q_form α β = B_Q α β) →
      ∀ (D : RationalHodgeStructure H),
        (∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap) →
        let B_C : LinearMap.BilinForm ℂ (ℂ ⊗[ℚ] H) :=
          LinearMap.BilinForm.baseChange ℂ B_Q_form
        ∀ (a b : ℤ), a + b ≠ 0 → ∀ (x y : ℂ ⊗[ℚ] H),
          x ∈ ⨆ p : ℤ, D.piece (p, p - a) → y ∈ ⨆ p : ℤ, D.piece (p, p - b) →
          B_C x y = 0 := by
  intro X T HQ HC HQ_ulift HC_ulift H eULQ eULC eHC e_Q rint B_Q hodge
    B_Q_form hBform D hD B_C wa wb hsum x y hx hy
  haveI : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  let Bx := Classical.choose (poincare_pairing N Y)
  let e_C : ∀ j, ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j).obj (Opposite.op T) : ModuleCat ℂ) ≃ₗ[ℂ] Cohomology ℂ T j :=
    fun j => ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) j).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let f : ∀ k, HQ k →+ Cohomology ℂ T k := fun k =>
    ((e_C k).toAddEquiv.toAddMonoidHom).comp
      (((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv.toAddEquiv.toAddMonoidHom).comp
        (((rationalToComplexBettiCoefficients T).1.2.1 k).hom.toAddMonoidHom.comp
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm.toAddEquiv.toAddMonoidHom)))
  let j_QC : H →+ DirectSum ℕ (fun k => Cohomology ℂ T k) := DirectSum.map f
  let E : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ (fun k => Cohomology ℂ T k) :=
    eHC.trans (DirectSum.congrLinearEquiv fun k => complexBettiCompare T k)
  have hcc : ∀ k, (@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1 =
      ((rationalToComplexBettiCoefficients T).1.2.1 k).hom := fun k =>
    congrArg Prod.fst (@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).2.1
  have htau : ∀ u v : DirectSum ℕ HC, tauCetiPoincarePairing N Y u v =
      Bx (DirectSum.lmap (fun k => (complexBettiCompare T k).toLinearMap) u)
        (DirectSum.lmap (fun k => (complexBettiCompare T k).toLinearMap) v) := by
    intro u v
    induction u using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [map_add, ha, hb]
    | of p a =>
      induction v using DirectSum.induction_on with
      | zero => simp
      | add c d hc hd => simp [map_add, hc, hd]
      | of q b =>
        have hspec := (Classical.choose_spec (poincare_pairing N Y)).1 p q
          (complexBettiCompare T p a) (complexBettiCompare T q b)
        dsimp only at hspec
        rw [← complexBettiCompare_eq_choose T p, ← complexBettiCompare_eq_choose T q,
          ← complexBettiCompare_eq_choose T (p + q)] at hspec
        rw [tauCetiPoincarePairing_apply, DirectSum.of_mul_of, DirectSum.lmap_of,
          DirectSum.lmap_of, DirectSum.lmap_of]
        have hcup2 : T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b =
            T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
              (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
              (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
              (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl
              ((complexBettiCompare T p).symm (complexBettiCompare T p a))
              ((complexBettiCompare T q).symm (complexBettiCompare T q b)) := by
          rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        change integration N Y (DirectSum.of _ (p + q)
            ((complexBettiCompare T (p + q))
              (T.singularCup ℂ (R := ModuleCat.of ℂ ℂ) (S := ModuleCat.of ℂ ℂ)
                (T := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) (N := ModuleCat.of ℂ ℂ)
                (P := ModuleCat.of ℂ ℂ) (MonoidalCategory.leftUnitor _).inv
                (MonoidalCategory.leftUnitor _).hom p q (p + q) rfl a b))) = _
        exact (congrArg (integration N Y) (congrArg (DirectSum.of _ (p + q))
          (congrArg (complexBettiCompare T (p + q)) hcup2))).trans hspec.symm
  have hj : ∀ α : H, E ((1 : ℂ) ⊗ₜ[ℚ] α) = j_QC α := by
    intro α
    induction α using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
    | of k y =>
      have h2 : eULQ.symm (DirectSum.of HQ k y) = DirectSum.of HQ_ulift k
          ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y) :=
        DirectSum.lmap_of
          (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℚ i).toLinearEquiv.symm).toLinearMap)
          k y
      have step1 : eHC ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y) = DirectSum.of HC k
          ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
            ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
              ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))) := by
        have hbc : (LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
              ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y)
            = (1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ_ulift k
                ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y) := by
          rw [LinearEquiv.baseChange_tmul, h2]
        have hdata := (smoothProjectiveTotalBettiCoefficientComparison Y).2 1
          (DirectSum.of HQ_ulift k
            ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y))
        letI : ∀ n, Module ℚ ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)) :=
          fun n => Module.compHom _ (algebraMap ℚ ℂ)
        rw [one_smul, DirectSum.lmap_of] at hdata
        show eULC ((smoothProjectiveTotalBettiCoefficientComparison Y).1
            ((LinearEquiv.baseChange ℚ ℂ H (DirectSum ℕ HQ_ulift) eULQ.symm)
              ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y))) = _
        rw [hbc]
        exact (congrArg eULC hdata).trans
          (DirectSum.lmap_of
            (fun i => ((actualComplexPointSingularCohomologyULiftIso Y ℂ i).toLinearEquiv).toLinearMap)
            k _)
      calc E ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of HQ k y)
          = DirectSum.of (fun k => Cohomology ℂ T k) k
              (complexBettiCompare T k
                ((actualComplexPointSingularCohomologyULiftIso Y ℂ k).toLinearEquiv
                  ((@complexCoefficients.{0} (ComplexPoint Y) inferInstance k).1.1
                    ((actualComplexPointSingularCohomologyULiftIso Y ℚ k).toLinearEquiv.symm y)))) :=
            (congrArg (DirectSum.congrLinearEquiv fun k => complexBettiCompare T k) step1).trans
              (DirectSum.lmap_of (fun i => (complexBettiCompare T i).toLinearMap) k _)
        _ = j_QC (DirectSum.of HQ k y) := by
            show _ = DirectSum.map f (DirectSum.of HQ k y)
            rw [DirectSum.map_of, hcc k, complexBettiCompare_eq_choose T k]
            rfl
  have hBE : ∀ x y : ℂ ⊗[ℚ] H, B_C x y = Bx (E x) (E y) := by
    have hQ := (rational_complex_comparison N Y).2.2.2.2
    have htmul : ∀ (z : ℂ) (a : H), E (z ⊗ₜ[ℚ] a) = z • j_QC a := by
      intro z a
      have h : (z ⊗ₜ[ℚ] a : ℂ ⊗[ℚ] H) = z • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h, map_smul, hj]
    intro x y
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul z a =>
      induction y using TensorProduct.inductionOn with
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul w c =>
        have hq : Bx (j_QC a) (j_QC c) = algebraMap ℚ ℂ (B_Q_form a c) := by
          rw [hBform a c]
          exact (hQ a c).trans (congrArg (algebraMap ℚ ℂ)
            (LinearMap.congr_fun (rationalIntegrationOldEqNew N Y) (a * c)).symm)
        rw [htmul, htmul, map_smul, map_smul, LinearMap.smul_apply, hq]
        change LinearMap.BilinForm.baseChange ℂ B_Q_form (z ⊗ₜ[ℚ] a) (w ⊗ₜ[ℚ] c) = _
        rw [LinearMap.BilinForm.baseChange_tmul, Algebra.smul_def]
        simp only [smul_eq_mul]
        ring
  have hweight : ∀ u v : DirectSum ℕ HC,
      u ∈ (⨆ p : ℤ, hodge p (p - wa)) → v ∈ (⨆ p : ℤ, hodge p (p - wb)) →
      tauCetiPoincarePairing N Y u v = 0 := fun u v hu hv =>
    weight_orthogonality N Y wa wb u v hsum hu hv
  have key : ∀ x' ∈ (⨆ p : ℤ, D.piece (p, p - wa)),
      ∀ y' ∈ (⨆ p : ℤ, D.piece (p, p - wb)),
      tauCetiPoincarePairing N Y (eHC x') (eHC y') = 0 := by
    have hmem : ∀ (w : ℤ) (u : ℂ ⊗[ℚ] H),
        u ∈ (⨆ p : ℤ, D.piece (p, p - w)) → eHC u ∈ (⨆ p : ℤ, hodge p (p - w)) := by
      intro w u hu
      refine Submodule.iSup_induction (p := fun p : ℤ => D.piece (p, p - w))
        (motive := fun u => eHC u ∈ (⨆ p : ℤ, hodge p (p - w))) hu ?_ ?_ ?_
      · intro p u hu
        rw [hD p (p - w)] at hu
        exact Submodule.mem_iSup_of_mem p (Submodule.mem_comap.mp hu)
      · simp
      · intro u v hu hv
        rw [map_add]
        exact add_mem hu hv
    intro x' hx' y' hy'
    exact hweight (eHC x') (eHC y') (hmem wa x' hx') (hmem wb y' hy')
  calc B_C x y = Bx (E x) (E y) := hBE x y
    _ = tauCetiPoincarePairing N Y (eHC x) (eHC y) := (htau (eHC x) (eHC y)).symm
    _ = 0 := key x hx y hy

end HodgeAtoms
