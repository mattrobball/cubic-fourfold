module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport
public import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.NumberTheory.NumberField.EquivReindex
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.Topology.UniformSpace.Matrix

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- An element of `X ⊗ C` in the image of `W' ⊗ C`, where `W'` is the image of a submodule with
basis `b`, is a finite sum of the images of the `b l` tensored with coefficients. -/
theorem exists_sum_tmul_of_mem_range_rTensor {k X' X C J : Type*} [CommSemiring k]
    [AddCommMonoid X'] [Module k X'] [AddCommMonoid X] [Module k X]
    [AddCommMonoid C] [Module k C] [Fintype J]
    (toX : X' →ₗ[k] X) (W : Submodule k X') (b : Module.Basis J k W) (t : X ⊗[k] C)
    (ht : t ∈ LinearMap.range (LinearMap.rTensor C (W.map toX).subtype)) :
    ∃ c : J → C, t = ∑ l, toX (b l : X') ⊗ₜ[k] c l := by
  obtain ⟨w, rfl⟩ := ht
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul x r =>
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp x.2
    refine ⟨fun l => b.repr ⟨y, hy⟩ l • r, ?_⟩
    have hsum : x.1 = ∑ l, b.repr ⟨y, hy⟩ l • toX (b l : X') := by
      have h := congrArg (fun w : W => toX (w : X')) (b.sum_repr ⟨y, hy⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] at h
      rw [h]
      exact hyx.symm ▸ rfl
    simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply]
    rw [hsum, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun l _ => TensorProduct.smul_tmul _ _ _
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    simp only [map_add, hc, hd, Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]

/-- The restricted quantum Euler operator has a matrix in any basis of `A_Y` or of `V_Y`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.matrix_exists"]
theorem restrictedQuantumEulerOperator_matrix_exists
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
    (e : Module.Basis (Fin (L + 1)) ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) :
    let T : TopCat := TopCat.of (ComplexPoint Y.over)
    let M := ↥(effectiveNumericalCurveClasses Y.structureMap)
    let Cbar := TauCeti.NovikovSeries (MvPowerSeries (Option {i : Fin (s + 1) // m < i.val}) ℂ) M
      (energyOnEffectiveNumericalClasses Y.structureMap A)
    let κ := restrictedQuantumEulerOperator Y A hA s m hms φ deg hφ hunit hdeg2 hdeg L e
    let HC' : ℕ → Type := fun r =>
      ↥((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) r).obj (Opposite.op T))
    let toX := complexPointULiftToBetti Y.over
    ∀ W : Submodule ℂ (⨁ r : ℕ, HC' r),
      (W = (hodgeClassSpaces Y).1.1 ∨ W = (hodgeClassSpaces Y).1.2) →
      ∀ (J : Type) [Fintype J] (b : Module.Basis J ℂ W),
        ∃ N : Matrix J J Cbar,
          IsScalarExtensionMatrix (k := ℂ) κ (fun j => toX (b j : ⨁ r : ℕ, HC' r)) N := by
  intro T M Cbar κ HC' toX W hW J _ b
  have hres := eulerRestrictions Y A hA s m hms φ deg hφ hunit hdeg2
    (fun i => Classical.choose (hdeg i.1 i.2))
    (fun i => Classical.choose_spec (hdeg i.1 i.2)) L e
  let compareC (r : ℕ) :
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r) ≃ₗ[ℂ]
        Singular.Cohomology ℂ T r :=
    ((Iso.refl _).trans
      ((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) r).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℂ) T))).toLinearEquiv
  let toX' : (⨁ r : ℕ, HC' r) ≃ₗ[ℂ] ⨁ n : ℕ, Singular.Cohomology ℂ T n :=
    DirectSum.congrLinearEquiv fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans (compareC r)
  have hto : toX' = toX := by
    have hc : compareC = fun r => complexBettiCompare T r :=
      funext fun r => (complexBettiCompare_eq_choose T r).symm
    change DirectSum.congrLinearEquiv (fun r =>
      (actualComplexPointSingularCohomologyULiftIso Y.over ℂ r).toLinearEquiv.trans
        (compareC r)) = _
    rw [hc]
    rfl
  have hAstable : ∀ t ∈ LinearMap.range
      (LinearMap.rTensor Cbar ((hodgeClassSpaces Y).1.1.map toX'.toLinearMap).subtype),
      κ t ∈ LinearMap.range
        (LinearMap.rTensor Cbar ((hodgeClassSpaces Y).1.1.map toX'.toLinearMap).subtype) :=
    hres.1
  have hVstable : ∀ t ∈ LinearMap.range
      (LinearMap.rTensor Cbar ((hodgeClassSpaces Y).1.2.map toX'.toLinearMap).subtype),
      κ t ∈ LinearMap.range
        (LinearMap.rTensor Cbar ((hodgeClassSpaces Y).1.2.map toX'.toLinearMap).subtype) :=
    hres.2.1
  rw [hto] at hAstable hVstable
  have hstable : ∀ t ∈ LinearMap.range
      (LinearMap.rTensor Cbar (W.map toX.toLinearMap).subtype),
      κ t ∈ LinearMap.range (LinearMap.rTensor Cbar (W.map toX.toLinearMap).subtype) := by
    rcases hW with rfl | rfl
    · exact hAstable
    · exact hVstable
  have hmem : ∀ j, toX (b j : ⨁ r : ℕ, HC' r) ⊗ₜ[ℂ] (1 : Cbar) ∈ LinearMap.range
      (LinearMap.rTensor Cbar (W.map toX.toLinearMap).subtype) := fun j =>
    ⟨(⟨toX (b j : ⨁ r : ℕ, HC' r), Submodule.mem_map_of_mem (b j).2⟩ :
      W.map toX.toLinearMap) ⊗ₜ[ℂ] (1 : Cbar), rfl⟩
  choose c hc using fun j =>
    exists_sum_tmul_of_mem_range_rTensor toX.toLinearMap W b _ (hstable _ (hmem j))
  exact ⟨Matrix.of fun l j => c j l, fun j => hc j⟩

end HodgeAtoms
