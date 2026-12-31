module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structureChild1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.TensorProduct.IsDomain

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.transport

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti TauCeti.Hodge
open AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff TensorProduct TauCeti.ComplexManifold

namespace HodgeAtoms

/-- The `(p, q)` piece of the canonical rational Hodge structure, as a preimage along
`totalBettiToDeRham`. -/
private theorem canonicalRationalHodgeStructure_piece_eq
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom] (p q : ℤ) :
    (_root_.canonicalRationalHodgeStructure Y).piece (p, q) =
      (if 0 ≤ p ∧ 0 ≤ q then
        (hodgePiece Y p q ((p + q).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ)) (p + q).toNat)
      else ⊥).comap (TwistInvariance.totalBettiToDeRham Y) := by
  by_cases hpq : 0 ≤ p ∧ 0 ≤ q
  · rw [if_pos hpq]
    exact if_pos hpq
  · rw [if_neg hpq, Submodule.comap_bot]
    exact (if_neg hpq).trans (LinearMap.ker_eq_bot.mpr
      (TwistInvariance.totalBettiToDeRham_bijective Y).1).symm

/-- Degreewise isomorphisms from complex singular cohomology to HodgeConjecture's
holomorphic de Rham hypercohomology `AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology`
that send each analytic de Rham class Hodge piece onto
`AlgebraicGeometry.ComplexPoint.hodgePiece` assemble to a direct-sum isomorphism carrying
the total analytic Hodge pieces onto the total algebraic Hodge pieces; hence each analytic
piece is the preimage of the corresponding algebraic piece. -/
private theorem hodgePiece_directSum_comap
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [IsProjective Y.hom]
    [SmoothOfRelativeDimension N Y.hom]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (Φ : ∀ n : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of (ComplexPoint Y))) ≃ₗ[ℂ]
          AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology Y (n : ℤ))
    (hΦ : ∀ p q : ℕ,
      ((deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).2 p q).map
          (Φ (p + q)).toLinearMap =
            AlgebraicGeometry.ComplexPoint.hodgePiece Y (p : ℤ) (q : ℤ) ((p + q : ℕ) : ℤ)) :
    let T : TopCat := TopCat.of (ComplexPoint Y)
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) k).obj (Opposite.op T)
    let DR : ℕ → Type 1 := fun k =>
      AlgebraicGeometry.ComplexPoint.DeRhamHypercohomology Y (k : ℤ)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else ⊥
    let S : ℤ → ℤ → Submodule ℂ (DirectSum ℕ DR) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        (AlgebraicGeometry.ComplexPoint.hodgePiece Y p q ((p + q).toNat : ℤ)).map
          (DirectSum.lof ℂ ℕ DR (p + q).toNat)
      else ⊥
    ∀ p q : ℤ, hodge p q = (S p q).comap (DirectSum.congrLinearEquiv Φ).toLinearMap := by
  intro T HC DR hodge S p q
  let c : DirectSum ℕ HC ≃ₗ[ℂ] DirectSum ℕ DR := DirectSum.congrLinearEquiv Φ
  by_cases hpq : 0 ≤ p ∧ 0 ≤ q
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hpq.1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hpq.2
    -- For `p = m`, `q = n` natural, `toNat` of the casts reduces to `m`, `n`, `m + n`.
    have h1 : hodge m n = ((deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).2 m n).map
        (DirectSum.lof ℂ ℕ HC (m + n)) := by
      refine (if_pos hpq).trans ?_
      rw [Int.toNat_natCast, Int.toNat_natCast]
    have h2 : S m n =
        (AlgebraicGeometry.ComplexPoint.hodgePiece Y m n ((m + n : ℕ) : ℤ)).map
        (DirectSum.lof ℂ ℕ DR (m + n)) := by
      refine (if_pos hpq).trans ?_
      rw [← Nat.cast_add, Int.toNat_natCast]
    have hcomp : c.toLinearMap.comp (DirectSum.lof ℂ ℕ HC (m + n)) =
        (DirectSum.lof ℂ ℕ DR (m + n)).comp (Φ (m + n)).toLinearMap := by
      change (DirectSum.congrLinearEquiv Φ).toLinearMap.comp
          (DirectSum.lof ℂ ℕ HC (m + n)) = _
      rw [DirectSum.congrLinearEquiv_toLinearMap]
      exact LinearMap.ext fun z => DirectSum.lmap_lof _ _ _
    rw [h1, h2, ← hΦ m n, ← Submodule.map_comp, ← hcomp, Submodule.map_comp]
    exact (Submodule.comap_map_eq_of_injective c.injective _).symm
  · have h1 : hodge p q = ⊥ := if_neg hpq
    have h2 : S p q = ⊥ := if_neg hpq
    rw [h1, h2, Submodule.comap_bot]
    exact (LinearMap.ker_eq_bot.mpr c.injective).symm

/-- The Hodge subspaces of `H^*(Y(ℂ), ℂ)` transport to a rational Hodge structure on `H`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.hodge_structure"]
theorem hodge_structure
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
    let fundamentalClass : Homology ℤ T (2 * N) :=
      Classical.choose (ExistsUnique.exists (integral_complex_fundamental_class N Y))
    let fundamentalClass_Q : Homology ℚ T (2 * N) :=
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * N)
        fundamentalClass
    let rationalTrace : HQ (2 * N) →ₗ[ℚ] ℚ :=
      { toFun := fun γ =>
          (cohomologyEquivDualHomology ℚ T (2 * N) (e_Q (2 * N) γ)) fundamentalClass_Q
        map_add' := by intro a b; simp
        map_smul' := by intro c a; simp }
    let rationalIntegration : H →ₗ[ℚ] ℚ :=
      rationalTrace.comp (DirectSum.component ℚ ℕ HQ (2 * N))
    let B_Q : H → H → ℚ := fun α β => rationalIntegration (α * β)
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    ∃ D : RationalHodgeStructure H,
      ∀ p q : ℤ, D.piece (p, q) = (hodge p q).comap b.toLinearMap := by
  intro X T HQ HC HQ_ulift HC_ulift H eULQ eULC b e_Q fundamentalClass
    fundamentalClass_Q rationalTrace rationalIntegration B_Q hodge
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
  let H₀ := DirectSum ℕ fun k : ℕ => Cohomology ℚ T k
  letI : FiniteDimensional ℚ H₀ := ((_root_.geometricHodgeFacts).1 Y).1
  let e : H ≃ₗ[ℚ] H₀ := DirectSum.congrLinearEquiv e_Q
  let φ : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H) := LinearEquiv.baseChange ℚ ℂ H₀ H e.symm
  obtain ⟨D, hD⟩ :=
    exists_rationalHodgeStructure_transport e (_root_.canonicalRationalHodgeStructure Y)
  letI : CompactSpace X := by infer_instance
  let Φ : ∀ n : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of (ComplexPoint Y))) ≃ₗ[ℂ]
          DeRhamHypercohomology Y (n : ℤ) :=
    fun n => singularToDeRhamComparison Y n
  have hΦ := singularToDeRhamComparison_hodgePiece N Y
  let c : DirectSum ℕ HC ≃ₗ[ℂ]
      DirectSum ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ)) :=
    DirectSum.congrLinearEquiv Φ
  let TDR := TwistInvariance.totalBettiToDeRham Y
  let S : ℤ → ℤ → Submodule ℂ
      (DirectSum ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ))) := fun p q =>
    if 0 ≤ p ∧ 0 ≤ q then
      ((hodgePiece Y p q ((p + q).toNat : ℤ)).map
        (DirectSum.lof ℂ ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ))
          (p + q).toNat))
    else ⊥
  have hComp : TDR.comp φ.symm.toLinearMap = c.toLinearMap.comp b.toLinearMap :=
    hodgeStructure_comparison_compatibility Y
  have hHodge : ∀ p q : ℤ, hodge p q = (S p q).comap c.toLinearMap :=
    hodgePiece_directSum_comap N Y Φ hΦ
  have hD₀ : ∀ p q : ℤ,
      (_root_.canonicalRationalHodgeStructure Y).piece (p, q) = (S p q).comap TDR :=
    canonicalRationalHodgeStructure_piece_eq Y
  refine ⟨D, fun p q => ?_⟩
  rw [hD, hD₀ p q, hHodge p q]
  calc ((S p q).comap TDR).map φ.toLinearMap
      = ((S p q).comap TDR).comap φ.symm.toLinearMap :=
        Submodule.map_equiv_eq_comap_symm _ _
    _ = (S p q).comap (TDR.comp φ.symm.toLinearMap) := (Submodule.comap_comp _ _ _).symm
    _ = (S p q).comap (c.toLinearMap.comp b.toLinearMap) := by rw [hComp]
    _ = ((S p q).comap c.toLinearMap).comap b.toLinearMap := Submodule.comap_comp _ _ _

/-- The image of the canonical `(p, q)` piece under the complexified cochain model
comparison equals the preimage of the geometric Hodge piece under the total Betti
coefficient comparison. -/
theorem canonicalRationalHodgeStructure_piece_map_eq
    (N : ℕ)
    (Y : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    [IsProjective Y.hom] :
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
    let hodge : ℤ → ℤ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
      if 0 ≤ p ∧ 0 ≤ q then
        ((deRhamClass (E := Fin N → ℂ) X).2 p.toNat q.toNat).map
          (DirectSum.lof ℂ ℕ HC (p.toNat + q.toNat))
      else
        ⊥
    let comp : (DirectSum ℕ fun k => Cohomology ℚ T k) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun k =>
        (cochainModelComparison ℚ T k).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    ∀ p q : ℤ,
      ((canonicalRationalHodgeStructure Y).piece (p, q)).map compC.toLinearMap =
        (hodge p q).comap b.toLinearMap := by
  intro X T HQ HC HQ_ulift HC_ulift H eULQ eULC b e_Q hodge comp compC
  letI : Smooth Y.hom := SmoothOfRelativeDimension.smooth (n := N) (f := Y.hom)
  letI : FiniteDimensional ℚ (DirectSum ℕ HQ_ulift) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti Y (by infer_instance)
  letI : FiniteDimensional ℚ H := Module.Finite.equiv eULQ
  let H₀ := DirectSum ℕ fun k : ℕ => Cohomology ℚ T k
  letI : FiniteDimensional ℚ H₀ := ((_root_.geometricHodgeFacts).1 Y).1
  let e : H ≃ₗ[ℚ] H₀ := DirectSum.congrLinearEquiv e_Q
  let φ : (ℂ ⊗[ℚ] H₀) ≃ₗ[ℂ] (ℂ ⊗[ℚ] H) := LinearEquiv.baseChange ℚ ℂ H₀ H e.symm
  have hcomp : comp = e.symm := by
    apply LinearEquiv.ext
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i x =>
      have hi : (e_Q i).symm = (cochainModelComparison ℚ T i).toLinearEquiv := by
        show (((cochainModelComparison ℚ T i).symm).toLinearEquiv).symm = _
        simp [CategoryTheory.Iso.toLinearEquiv_symm]
      show (DirectSum.congrLinearEquiv
          (fun k => (cochainModelComparison ℚ T k).toLinearEquiv))
          (DirectSum.of _ i x) =
        (DirectSum.congrLinearEquiv e_Q).symm (DirectSum.of _ i x)
      rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of]
      symm
      rw [LinearEquiv.symm_apply_eq, DirectSum.coe_congrLinearEquiv, DirectSum.lmap_of, ← hi]
      simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hcompC : compC = φ := by
    show LinearEquiv.baseChange ℚ ℂ _ _ comp =
      LinearEquiv.baseChange ℚ ℂ _ _ e.symm
    rw [hcomp]
  letI : CompactSpace X := by infer_instance
  let Φ : ∀ n : ℕ,
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) n).obj (Opposite.op (TopCat.of (ComplexPoint Y))) ≃ₗ[ℂ]
          DeRhamHypercohomology Y (n : ℤ) :=
    fun n => singularToDeRhamComparison Y n
  have hΦ := singularToDeRhamComparison_hodgePiece N Y
  let c : DirectSum ℕ HC ≃ₗ[ℂ]
      DirectSum ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ)) :=
    DirectSum.congrLinearEquiv Φ
  let TDR := TwistInvariance.totalBettiToDeRham Y
  let S : ℤ → ℤ → Submodule ℂ
      (DirectSum ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ))) := fun p q =>
    if 0 ≤ p ∧ 0 ≤ q then
      ((hodgePiece Y p q ((p + q).toNat : ℤ)).map
        (DirectSum.lof ℂ ℕ (fun k : ℕ => DeRhamHypercohomology Y (k : ℤ))
          (p + q).toNat))
    else ⊥
  have hComp : TDR.comp φ.symm.toLinearMap = c.toLinearMap.comp b.toLinearMap :=
    hodgeStructure_comparison_compatibility Y
  have hHodge : ∀ p q : ℤ, hodge p q = (S p q).comap c.toLinearMap :=
    hodgePiece_directSum_comap N Y Φ hΦ
  have hD₀ : ∀ p q : ℤ,
      (_root_.canonicalRationalHodgeStructure Y).piece (p, q) = (S p q).comap TDR :=
    canonicalRationalHodgeStructure_piece_eq Y
  intro p q
  rw [hcompC, hD₀ p q, hHodge p q]
  calc ((S p q).comap TDR).map φ.toLinearMap
      = ((S p q).comap TDR).comap φ.symm.toLinearMap :=
        Submodule.map_equiv_eq_comap_symm _ _
    _ = (S p q).comap (TDR.comp φ.symm.toLinearMap) := (Submodule.comap_comp _ _ _).symm
    _ = (S p q).comap (c.toLinearMap.comp b.toLinearMap) := by rw [hComp]
    _ = ((S p q).comap c.toLinearMap).comap b.toLinearMap := Submodule.comap_comp _ _ _

end HodgeAtoms
