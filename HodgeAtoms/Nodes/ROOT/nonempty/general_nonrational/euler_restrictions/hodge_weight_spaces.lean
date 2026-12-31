module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.rational_diagonal_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.weight_eigenspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

@[expose] public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open scoped ContDiff DirectSum Manifold TensorProduct

/-- Under the total Betti coefficient comparison, the Hodge-group fixed space is the
complexification of the rational diagonal classes, and the Hodge-circle eigenspaces are
the sums of the geometric Hodge pieces of the corresponding weight. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces"]
theorem hodgeWeightSpaces (Y : SmoothProjectiveComplexVariety) :
    let T := TopCat.of Y.analyticPoint
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
      let rawToTauCeti :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
          (bettiHcCochainIso ℚ T).symm
      rawToTauCeti.toLinearEquiv.trans
        (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
    let e : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC :=
      (liftRational.baseChange ℚ ℂ _ _).trans
        (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
    let d := TopologicalSpace.dim Y.scheme
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
        (DirectSum.lof ℂ ℕ HC (p + q))
    (∀ p q : ℤ, (D.piece (p, q)).map e.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then piece p.toNat q.toNat else ⊥) ∧
    (Offline.hodgeGroupComplexFixedSubspace H D).map e.toLinearMap =
      Submodule.span ℂ (Set.range fun x :
        {x : H // e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℕ, piece p p} =>
          e ((1 : ℂ) ⊗ₜ[ℚ] (x : H))) ∧
    (Offline.hodgeGroupComplexFixedSubspace H D).map e.toLinearMap =
      (hodgeClassSpaces Y).1.1 ∧
    (∀ w : ℤ,
      {x : DirectSum ℕ HC | ∀ z : Circle,
        e (D.complexWeightAction z (e.symm x)) = (z : ℂ) ^ w • x} =
        ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then piece p q else ⊥)) := by
  intro T H HC D liftRational e d piece
  let _ : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
  have hpieces (p q : ℤ) :
      (D.piece (p, q)).map e.toLinearMap =
        if 0 ≤ p ∧ 0 ≤ q then piece p.toNat q.toNat else ⊥ :=
    hodgeWeightSpaces_pieces Y p q
  have hdiagonal : (⨆ p : ℤ, D.piece (p, p)).map e.toLinearMap = ⨆ p : ℕ, piece p p := by
    rw [Submodule.map_iSup]
    apply le_antisymm
    · refine iSup_le fun p => ?_
      rw [hpieces p p]
      split_ifs with h
      · exact le_iSup (fun r : ℕ => piece r r) p.toNat
      · exact bot_le
    · refine iSup_le fun p => ?_
      have h := hpieces (p : ℤ) (p : ℤ)
      simp only [Int.natCast_nonneg, and_self, ite_true, Int.toNat_natCast] at h
      rw [← h]
      exact le_iSup (fun r : ℤ => (D.piece (r, r)).map e.toLinearMap) (p : ℤ)
  have hmemDiagonal (x : H) :
      (1 : ℂ) ⊗ₜ[ℚ] x ∈ (⨆ p : ℤ, D.piece (p, p)) ↔
        e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℕ, piece p p := by
    rw [← hdiagonal]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨u, hu, huv⟩
      have hux : u = (1 : ℂ) ⊗ₜ[ℚ] x := e.injective huv
      exact hux ▸ hu
  have hfixed :
      (Offline.hodgeGroupComplexFixedSubspace H D).map e.toLinearMap =
        Submodule.span ℂ (Set.range fun x :
          {x : H // e ((1 : ℂ) ⊗ₜ[ℚ] x) ∈ ⨆ p : ℕ, piece p p} =>
            e ((1 : ℂ) ⊗ₜ[ℚ] (x : H))) := by
    rw [hodgeGroupComplexFixedSubspace_eq_span, Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨⟨x, (hmemDiagonal x).1 x.2⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, ⟨⟨x, (hmemDiagonal x).2 x.2⟩, rfl⟩, rfl⟩
  have hclasses :
      (Offline.hodgeGroupComplexFixedSubspace H D).map e.toLinearMap =
        (hodgeClassSpaces Y).1.1 := by
    rw [hfixed]
    let _ : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let HQ : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let jQ : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => (complexCoefficients Y.analyticPoint n).1.1
    let pure : ∀ p : ℕ, HodgeStructure.Pure (HQ (2 * p)) (2 * p) := fun p =>
      (pureHodgeStructureDegree Y p)
    let Hdg : ∀ p : ℕ, Submodule ℚ (HQ (2 * p)) := fun p =>
      HodgeStructure.Pure.hodgeClasses p (pure p)
    let component : ∀ r s : ℕ, Submodule ℂ (HC (r + s)) :=
      letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    let diag : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
      (two_mul p).symm ▸ component p p
    have hcast (a b : ℕ) (h : a = b) (N : Submodule ℂ (HC a)) :
        (h ▸ N : Submodule ℂ (HC b)).map (DirectSum.lof ℂ ℕ HC b) =
          N.map (DirectSum.lof ℂ ℕ HC a) := by
      subst h
      rfl
    have hΔ : (⨆ p : ℕ, piece p p) = ⨆ p : ℕ, (diag p).map (DirectSum.lof ℂ ℕ HC (2 * p)) :=
      iSup_congr fun p => (hcast _ _ (two_mul p).symm (component p p)).symm
    have hHdg (p : ℕ) (y : HQ (2 * p)) : y ∈ Hdg p ↔ jQ (2 * p) y ∈ diag p := by
      have hp := pureHodgeClass_eq_inverseImage p (jQ (2 * p)) (diag p) (pure p)
        (pureHodgeStructureDegree_piece Y p)
      change y ∈ HodgeStructure.Pure.hodgeClasses p (pure p) ↔ _
      rw [hp]
      rfl
    have hF (x : H) : e ((1 : ℂ) ⊗ₜ[ℚ] x) = DirectSum.lmap jQ (liftRational x) := by
      have h := (smoothProjectiveTotalBettiCoefficientComparison Y.over).2 1 (liftRational x)
      rw [one_smul] at h
      exact h
    have hspec : (hodgeClassSpaces Y).1.1 =
        ⨆ p : ℕ, (Submodule.span ℂ (Set.range fun x : Hdg p => jQ (2 * p) x)).map
          (DirectSum.lof ℂ ℕ HC (2 * p)) :=
      (hodgeClassSpaces Y).2.1
    rw [hspec, hΔ]
    exact rationalDiagonalSpan_eq jQ diag Hdg hHdg liftRational
      (fun x => e ((1 : ℂ) ⊗ₜ[ℚ] x)) hF
  have hweights (w : ℤ) :
      {x : DirectSum ℕ HC | ∀ z : Circle,
        e (D.complexWeightAction z (e.symm x)) = (z : ℂ) ^ w • x} =
        ↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = w then piece p q else ⊥) :=
    weightEigenspace_eq_iSup D e piece hpieces w
  exact ⟨hpieces, hfixed, hclasses, hweights⟩

end HodgeAtoms
