module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory

open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Step 1 of assessment 237 for the translated Euler matrices: for one smooth
projective variety, in the homogeneous complex basis obtained from a homogeneous
rational Betti basis by `quantumPoincareBasis`, the entries of the restricted
quantum Euler operator lie in the finite homogeneous coefficient subring. The
resulting matrix over that subring represents the operator after inclusion into
the completed Novikov ring, equivalently after swapping tensor factors. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.ambient_matrix"]
theorem translatedEulerMatricesAmbientMatrix
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (s m : ℕ) (hms : m ≤ s)
    (φ : Module.Basis (Fin (s + 1)) ℂ (hodgeClassSpaces Y).1.1)
    (deg : Fin (s + 1) → ℕ)
    (hφ : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Y p)),
      deg j = 2 * p ∧
        (φ j).val = DirectSum.of _ (2 * p) ((complexCoefficients Y.analyticPoint (2 * p)).1.1 a))
    (hunit : (φ 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Y.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Y.analyticPoint))))
    (hdeg2 : ∀ i : Fin (s + 1), 1 ≤ i.val → i.val ≤ m → deg i = 2)
    (hdeg : ∀ i : Fin (s + 1), m < i.val → ∃ k : ℕ, 2 ≤ k ∧ deg i = 2 * k)
    (L : ℕ)
    (φQ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (eQ : Fin (L + 1) → ℕ)
    (hQ : ∀ i, ∃ a, φQ i = DirectSum.of _ (eQ i) a) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    letI : IsProper (Y.over.left ↘ Spec (.of ℂ)) := by
      change IsProper Y.structureMap
      exact IsProjective.isProper (f := Y.structureMap)
    letI : SmoothOfRelativeDimension d (Y.over.left ↘ Spec (.of ℂ)) := by
      change SmoothOfRelativeDimension d Y.structureMap
      infer_instance
    let rings := coefficientRings (F := ℂ) Y.over.left d A hA ℂ m s hms
      (fun i => (hdeg i.1 i.2).choose) (fun i => (hdeg i.1 i.2).choose_spec.1)
    let e := (quantumPoincareBasis Y φQ).1
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    ∃ M : Matrix (Fin (L + 1)) (Fin (L + 1)) rings.finiteHomogeneous,
      IsScalarExtensionMatrix (k := ℂ) κ (fun j => e j) (fun l j => (M l j).val) ∧
      ∀ j, TensorProduct.comm ℂ _ _
          (κ (e j ⊗ₜ[ℂ] (1 : TauCeti.NovikovSeries
            (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
            ↥(effectiveNumericalCurveClasses Y.structureMap)
            (energyOnEffectiveNumericalClasses Y.structureMap A)))) =
        ∑ l, (M l j).val ⊗ₜ[ℂ] e l := by
  intro d rings e κ
  -- The complex basis vectors are homogeneous of degree `eQ i`: this is the
  -- defining formula for the first quantum Poincaré basis applied to the
  -- homogeneous rational basis vector, transported degreewise.
  have hcoh : ∀ i, ∃ x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (eQ i),
      e i = DirectSum.of _ (eQ i) x := by
    intro i
    obtain ⟨a, ha⟩ := hQ i
    have hfst := quantumPoincareBasis_fst_apply Y φQ i
    dsimp only at hfst
    show ∃ x : Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) (eQ i),
      (quantumPoincareBasis Y φQ).1 i = DirectSum.of _ (eQ i) x
    have he : e i = (quantumPoincareBasis Y φQ).1 i := rfl
    rw [he, hfst, (smoothProjectiveTotalBettiCoefficientComparison Y.over).2, ha, one_smul]
    unfold complexPointULiftToBetti
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.coe_congrLinearEquiv]
    letI : ∀ n, Module ℚ ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
          (Opposite.op (TopCat.of (ComplexPoint Y.over)))) :=
      fun n => Module.compHom _ (algebraMap ℚ ℂ)
    exact ⟨_, (congrArg (DirectSum.lmap _) (congrArg (DirectSum.lmap _)
        (DirectSum.lmap_of _ _ _))).trans
      ((congrArg (DirectSum.lmap _) (DirectSum.lmap_of _ _ _)).trans
        (DirectSum.lmap_of _ _ _))⟩
  -- The entries of `κ` in this basis lie in `rings.finiteHomogeneous`.
  have hmem := homogeneousEulerEntries Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e eQ hcoh
  let X : Type := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
  let Cbar : Type := TauCeti.NovikovSeries
    (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ)
    ↥(effectiveNumericalCurveClasses Y.structureMap)
    (energyOnEffectiveNumericalClasses Y.structureMap A)
  letI : Module Cbar (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.module Cbar
  let eC : Module.Basis (Fin (L + 1)) Cbar (Cbar ⊗[ℂ] X) := e.baseChange Cbar
  let flip : (Cbar ⊗[ℂ] X) ≃ₗ[Cbar] (X ⊗[ℂ] Cbar) :=
    (TensorProduct.comm ℂ Cbar X).symm.toAddEquiv.linearEquiv Cbar |>.symm
  let eR : Module.Basis (Fin (L + 1)) Cbar (X ⊗[ℂ] Cbar) := eC.map flip
  have hmem' : ∀ j l, (eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l ∈ rings.finiteHomogeneous :=
    fun j l => (hmem j l).1
  -- After swapping tensor factors, the `eC`-expansion of `κ` is the entry sum:
  -- `eR` is `eC` transported by `flip`, whose inverse is tensor commutation.
  have hflip : ∀ z : X ⊗[ℂ] Cbar, flip.symm z = TensorProduct.comm ℂ X Cbar z :=
    fun z => rfl
  have hrepr : ∀ j l, (eC.repr (TensorProduct.comm ℂ X Cbar
      (κ (e j ⊗ₜ[ℂ] (1 : Cbar))))) l =
      (eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l := by
    intro j l
    have h : eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar))) =
        eC.repr (flip.symm (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) := by
      show (eC.map flip).repr _ = _
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply]
    rw [hflip] at h
    exact (Finsupp.ext_iff.mp h l).symm
  have hcomm : ∀ j, TensorProduct.comm ℂ X Cbar (κ (e j ⊗ₜ[ℂ] (1 : Cbar))) =
      ∑ l, ((eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l) ⊗ₜ[ℂ] e l := by
    intro j
    calc TensorProduct.comm ℂ X Cbar (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))
        = ∑ l, ((eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l) • eC l := by
          rw [← eC.sum_repr (TensorProduct.comm ℂ X Cbar (κ (e j ⊗ₜ[ℂ] (1 : Cbar))))]
          exact Finset.sum_congr rfl fun l _ => by rw [hrepr]
      _ = ∑ l, ((eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l) ⊗ₜ[ℂ] e l := by
          apply Finset.sum_congr rfl
          intro l _
          show _ • eC l = _
          rw [show eC l = (1 : Cbar) ⊗ₜ[ℂ] e l from Module.Basis.baseChange_apply Cbar e l]
          simp [TensorProduct.smul_tmul']
  refine ⟨Matrix.of fun l j => ⟨(eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l, hmem' j l⟩, ?_, ?_⟩
  · refine (isScalarExtensionMatrix_iff _ _ _).mpr ?_
    intro j
    show κ (e j ⊗ₜ[ℂ] (1 : Cbar)) = ∑ l, e l ⊗ₜ[ℂ]
      ((eR.repr (κ (e j ⊗ₜ[ℂ] (1 : Cbar)))) l)
    apply (TensorProduct.comm ℂ X Cbar).injective
    rw [map_sum, hcomm j]
    exact Finset.sum_congr rfl fun l _ => (TensorProduct.comm_tmul ℂ X Cbar _ _).symm
  · intro j
    exact hcomm j

end HodgeAtoms
