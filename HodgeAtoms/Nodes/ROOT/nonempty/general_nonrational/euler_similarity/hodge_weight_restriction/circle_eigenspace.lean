module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.child3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.circle_action_of_pieces
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom_public.hodgeGroupComplexCirclePointHom
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.Topology.Instances.ENat

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped ContDiff DirectSum Manifold TensorProduct Classical
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- For a smooth projective complex variety `Y` and a finite rational basis `φ` of `H^*(Y; ℚ)`,
(1) the Hodge group complex circle point acts by `D_Y.complexWeightAction z`, and
(2) the transported `V_Y = (hodgeClassSpaces Y).1.2` is the simultaneous `z^2`-eigenspace in
`quantumPoincareBasis Y φ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.hodge_weight_restriction.circle_eigenspace"]
theorem hodgeWeightRestriction_circleEigenspace
    (Y : SmoothProjectiveComplexVariety)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (DirectSum ℕ fun k => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k)) :
    let HY := ⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)
    letI : FiniteDimensional ℚ HY := (componentwiseBettiHodgeFacts Y.over).1
    let DY := smoothProjectiveBettiHodgeStructure Y.over
    let MY : Circle → Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ := fun z =>
      LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ)
        (DY.complexWeightAction z).toLinearMap
    let CY : Circle → Hℂ[Y] →ₗ[ℂ] Hℂ[Y] := fun z =>
      Matrix.toLin (quantumPoincareBasis Y φ).1 (quantumPoincareBasis Y φ).1 (MY z)
    let VY : Submodule ℂ Hℂ[Y] :=
      ((hodgeClassSpaces Y).1.2).map (complexPointULiftToBetti Y.over).toLinearMap
    (∀ (z : Circle) (v : ℂ ⊗[ℚ] HY),
      hodgeGroupComplexPointActionHom HY DY (Offline.hodgeGroupComplexCirclePointHom HY DY z) v =
        DY.complexWeightAction z v) ∧
    ((VY : Set Hℂ[Y]) = {v : Hℂ[Y] | ∀ z : Circle, CY z v = (z : ℂ) ^ (2 : ℤ) • v}) := by
  intro HY DY MY CY VY
  let : FiniteDimensional ℚ HY := (componentwiseBettiHodgeFacts Y.over).1
  let T := TopCat.of Y.analyticPoint
  let HC : ℕ → Type := fun k =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj (Opposite.op T)
  let liftRational := DirectSum.congrLinearEquiv fun k : ℕ =>
    let rawToTauCeti :=
      (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) k).mapIso
        (bettiHcCochainIso ℚ T).symm
    rawToTauCeti.toLinearEquiv.trans
      (actualComplexPointSingularCohomologyULiftIso Y.over ℚ k).symm.toLinearEquiv
  let eY : (ℂ ⊗[ℚ] HY) ≃ₗ[ℂ] DirectSum ℕ HC :=
    (liftRational.baseChange ℚ ℂ _ _).trans
      (smoothProjectiveTotalBettiCoefficientComparison Y.over).1
  let d := TopologicalSpace.dim Y.scheme
  let : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  let piece : ℕ → ℕ → Submodule ℂ (DirectSum ℕ HC) := fun p q =>
    (hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint p q).map
      (DirectSum.lof ℂ ℕ HC (p + q))
  have hW := hodgeWeightSpaces Y
  have hpieces : ∀ p q : ℤ, (DY.piece (p, q)).map eY.toLinearMap =
      if 0 ≤ p ∧ 0 ≤ q then piece p.toNat q.toNat else ⊥ := hW.1
  have h3 := hodgeWeightRestrictionChild3 Y
  have hBridge : ∀ (z : Circle) (v : ℂ ⊗[ℚ] HY),
      hodgeGroupComplexPointActionHom HY DY (Offline.hodgeGroupComplexCirclePointHom HY DY z) v =
        DY.complexWeightAction z v :=
    fun z v => eq_complexWeightAction_of_pieces DY eY _ z piece hpieces
      (fun p q x hx => h3.1 p q z x hx) v
  let EY : (ℂ ⊗[ℚ] HY) ≃ₗ[ℂ] Hℂ[Y] := eY.trans (complexPointULiftToBetti Y.over)
  have hEY_basis : ∀ i : Fin (L + 1),
      EY (Algebra.TensorProduct.basis ℂ φ i) = (quantumPoincareBasis Y φ).1 i := by
    intro i
    rw [Algebra.TensorProduct.basis_apply]
    dsimp only [EY, eY, LinearEquiv.trans_apply]
    rw [LinearEquiv.baseChange_tmul]
    exact (quantumPoincareBasis_fst_apply Y φ i).symm
  have hCY_eq : ∀ (z : Circle) (v : Hℂ[Y]),
      CY z v = EY (DY.complexWeightAction z (EY.symm v)) := by
    intro z
    suffices h : CY z =
        EY.toLinearMap.comp ((DY.complexWeightAction z).toLinearMap.comp EY.symm.toLinearMap) by
      exact fun v => DFunLike.congr_fun h v
    apply (quantumPoincareBasis Y φ).1.ext
    intro j
    change Matrix.toLin (quantumPoincareBasis Y φ).1 (quantumPoincareBasis Y φ).1 (MY z)
      ((quantumPoincareBasis Y φ).1 j) = _
    rw [Matrix.toLin_self]
    simp only [MY, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toMatrix_apply]
    rw [← hEY_basis j, EY.symm_apply_apply]
    have hsum : (DY.complexWeightAction z) (Algebra.TensorProduct.basis ℂ φ j) =
        ∑ i : Fin (L + 1),
          ((Algebra.TensorProduct.basis ℂ φ).repr
            ((DY.complexWeightAction z) (Algebra.TensorProduct.basis ℂ φ j)) i) •
          Algebra.TensorProduct.basis ℂ φ i :=
      ((Algebra.TensorProduct.basis ℂ φ).sum_repr _).symm
    conv_rhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hEY_basis i]
  have hV_eq_iSup : (hodgeClassSpaces Y).1.2 =
      ⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = 2 then piece p q else ⊥ := by
    rw [(hodgeClassSpaces Y).2.2.2.2.2.2]
    refine iSup_congr fun p => iSup_congr fun q => ?_
    by_cases hpq : p = q + 2
    · have hpqZ : (p : ℤ) - q = 2 := by omega
      rw [iSup_pos hpq, ite_eq_left hpqZ]
    · have hpqZ : (p : ℤ) - q ≠ 2 := by omega
      rw [iSup_neg hpq, ite_eq_right hpqZ]
  have hV_eig : (VY : Set Hℂ[Y]) = {v : Hℂ[Y] | ∀ z : Circle, CY z v = (z : ℂ) ^ (2 : ℤ) • v} := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, hCY_eq]
    constructor
    · rintro ⟨u, hu, rfl⟩ z
      rw [hV_eq_iSup] at hu
      have hu' : u ∈ {x : DirectSum ℕ HC | ∀ z : Circle,
          eY (hodgeGroupComplexPointActionHom HY DY
            (Offline.hodgeGroupComplexCirclePointHom HY DY z) (eY.symm x)) =
              (z : ℂ) ^ (2 : ℤ) • x} := by
        rw [h3.2]; exact hu
      have hz := hu' z
      rw [hBridge] at hz
      dsimp only [EY]
      rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply, hz, map_smul]
    · intro hv
      let u : DirectSum ℕ HC := (complexPointULiftToBetti Y.over).symm v
      refine ⟨u, ?_, (complexPointULiftToBetti Y.over).apply_symm_apply v⟩
      rw [hV_eq_iSup]
      have hu_mem : u ∈ (↑(⨆ (p : ℕ) (q : ℕ), if (p : ℤ) - q = 2 then piece p q else ⊥) :
          Set (DirectSum ℕ HC)) := by
        rw [← h3.2]
        intro z
        rw [hBridge]
        apply (complexPointULiftToBetti Y.over).injective
        rw [map_smul, (complexPointULiftToBetti Y.over).apply_symm_apply]
        have hz := hv z
        dsimp only [EY] at hz
        rw [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply] at hz
        exact hz
      exact hu_mem
  exact ⟨hBridge, hV_eig⟩

end HodgeAtoms
