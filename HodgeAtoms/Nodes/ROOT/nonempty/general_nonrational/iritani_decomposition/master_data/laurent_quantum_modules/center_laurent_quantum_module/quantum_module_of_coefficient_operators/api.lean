module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.quantum_module_of_coefficient_operators
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.quantum_module_of_coefficient_operators
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

set_option cleanup.letToHave false in
/-- The divisor-direction component of `quantumModuleOfCoefficientOperators` at a
direction `x` whose class `κ x` is zero: the quantum-product term vanishes, and
the remaining coordinatewise curve derivation is the tensor product of the
identity on cohomology with `z` times the curve derivation. -/
theorem quantumModuleOfCoefficientOperators_divisor_apply
    (Y : SmoothProjectiveComplexVariety)
    (A₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA₀ : IsAmple Y.scheme A₀) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    (F : actualZBulkSeriesRing Y A₀ hA₀ L φ e hφ hunit →+* T)
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (j : Fin (L + 1) → {k : ℕ // 0 < k})
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {Ξ : Type} (κ : Ξ → Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2)
    (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (x : Ξ) (hκ : κ x = 0)
    (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ] T) :
    (quantumModuleOfCoefficientOperators Y A₀ hA₀ L φ e hφ hunit T F d j ops κ χ w).2.2.2.1 x u =
      (LinearMap.lTensor (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
        (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ x) (w x))) u := by
  unfold quantumModuleOfCoefficientOperators
  dsimp only []
  rw [hκ]
  simp only [map_zero, TensorProduct.zero_tmul, LinearMap.zero_apply, add_zero]
  induction u using TensorProduct.induction_on with
  | zero => simp [Pi.zero_def]
  | tmul x' y =>
    rw [LinearEquiv.symm_apply_eq]
    funext l
    simp only [LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
      Module.Basis.equivFun_apply, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul, map_smul]
    simp only [Algebra.smul_def, LinearEquiv.refl_apply]
    rw [← mul_assoc, ← Algebra.commutes, mul_assoc]
  | add u₁ u₂ hu₁ hu₂ =>
    simp only [map_add, Pi.add_apply, mul_add, ← Pi.add_def, hu₁, hu₂]

set_option cleanup.letToHave false in
/-- The coordinate identity for the tensor--Pi comparison used in
`quantumModuleOfCoefficientOperators`: contracting a parameter vector against a basis
commutes with applying a coefficient endomorphism to each coordinate. -/
theorem piScalarRight_coords_symm_lTensor
    {H T : Type*} [AddCommGroup H] [Module ℂ H]
    [Ring T] [Algebra ℂ T] {J : Type} [Fintype J] [DecidableEq J]
    (basis : Module.Basis J ℂ H) (z : T) (D : T →ₗ[ℂ] T) (u : H ⊗[ℂ] T) :
    ((TensorProduct.comm ℂ H T).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ T) basis.equivFun).trans
        (TensorProduct.piScalarRight ℂ ℂ T J))).symm
      (fun l => z * D (((TensorProduct.comm ℂ H T).trans
        ((TensorProduct.congr (LinearEquiv.refl ℂ T) basis.equivFun).trans
          (TensorProduct.piScalarRight ℂ ℂ T J))) u l)) =
    LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ D) u := by
  let coords : H ⊗[ℂ] T ≃ₗ[ℂ] (J → T) :=
    (TensorProduct.comm ℂ H T).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ T) basis.equivFun).trans
        (TensorProduct.piScalarRight ℂ ℂ T J))
  change coords.symm (fun l => z * D (coords u l)) =
    LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ D) u
  have hcoord_tmul : ∀ (l : J) (t : T), coords (basis l ⊗ₜ[ℂ] t) = Pi.single l t := by
    intro l t
    dsimp only [coords]
    simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      Module.Basis.equivFun_apply, Module.Basis.repr_self,
      Finsupp.single_eq_pi_single, TensorProduct.piScalarRight_apply,
      TensorProduct.piScalarRightHom_tmul]
    funext j
    by_cases h : j = l <;> simp [h]
  have hcoord_symm : ∀ v : J → T, coords.symm v = ∑ l, basis l ⊗ₜ[ℂ] v l := by
    intro v
    have hv : v = ∑ l, Pi.single l (v l) := by
      funext j
      simp [Pi.single_apply, Finset.sum_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [LinearEquiv.symm_apply_eq]
      exact (hcoord_tmul l (v l)).symm
  have hz : LinearMap.lTensor H (LinearMap.mulLeft ℂ z ∘ₗ D) (coords.symm (coords u)) =
      coords.symm (fun l => z * D (coords u l)) := by
    rw [hcoord_symm (coords u), hcoord_symm (fun l => z * D (coords u l)), map_sum]
    exact Finset.sum_congr rfl fun l _ => by
      rw [LinearMap.lTensor_tmul]
      rfl
  rw [← hz, LinearEquiv.symm_apply_apply]

set_option cleanup.letToHave false in
/-- The single-coordinate form of the tensor--Pi comparison used in
`quantumModuleOfCoefficientOperators`: contracting a basis vector against a single
coordinate returns that basis vector tensored with the coordinate. -/
theorem piScalarRight_coords_symm_single
    {H T : Type*} [AddCommGroup H] [Module ℂ H]
    [Ring T] [Algebra ℂ T] {J : Type} [Fintype J] [DecidableEq J]
    (basis : Module.Basis J ℂ H) (t : T) (i : J) :
    ((TensorProduct.comm ℂ H T).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ T) basis.equivFun).trans
        (TensorProduct.piScalarRight ℂ ℂ T J))).symm (Pi.single i t) =
    basis i ⊗ₜ[ℂ] t := by
  rw [LinearEquiv.symm_apply_eq]
  simp only [LinearEquiv.trans_apply, TensorProduct.comm_tmul,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    Module.Basis.equivFun_apply, Module.Basis.repr_self,
    Finsupp.single_eq_pi_single, TensorProduct.piScalarRight_apply,
    TensorProduct.piScalarRightHom_tmul]
  funext j
  by_cases h : j = i <;> simp [h]

set_option cleanup.letToHave false in
/-- The bulk-direction component of `quantumModuleOfCoefficientOperators` in general: the
tensor product of the identity on cohomology with `z` times the bulk derivative, plus the
evaluated product of the derivative of the parameter vector with the basis vector. -/
theorem quantumModuleOfCoefficientOperators_bulk_apply_general
    (Y : SmoothProjectiveComplexVariety)
    (A₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA₀ : IsAmple Y.scheme A₀) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    (F : actualZBulkSeriesRing Y A₀ hA₀ L φ e hφ hunit →+* T)
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (j : Fin (L + 1) → {k : ℕ // 0 < k})
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {Ξ : Type} (κ : Ξ → Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2)
    (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (i : Fin (L + 1))
    (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ] T) :
    (quantumModuleOfCoefficientOperators Y A₀ hA₀ L φ e hφ hunit T F d j ops κ χ w).2.1 i u =
      (LinearMap.lTensor (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
        (LinearMap.mulLeft ℂ z ∘ₗ ops.bulkDerivative (j i))) u +
      (quantumModuleOfCoefficientOperators Y A₀ hA₀ L φ e hφ hunit T F d j ops κ χ w).1
        ((quantumPoincareBasis Y φ).1 i ⊗ₜ[ℂ] (1 : T)) u := by
  unfold quantumModuleOfCoefficientOperators
  dsimp only []
  rw [piScalarRight_coords_symm_lTensor (quantumPoincareBasis Y φ).1 z (ops.bulkDerivative (j i)) u,
    piScalarRight_coords_symm_single (quantumPoincareBasis Y φ).1 (1 : T) i]

set_option cleanup.letToHave false in
/-- The divisor-direction component of `quantumModuleOfCoefficientOperators` in general: the
tensor product of the identity on cohomology with `z` times the curve derivation, plus the
evaluated product of the Kirwan class with the parameter vector. -/
theorem quantumModuleOfCoefficientOperators_divisor_apply_general
    (Y : SmoothProjectiveComplexVariety)
    (A₀ : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA₀ : IsAmple Y.scheme A₀) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (e : Fin (L + 1) → ℕ)
    (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    (F : actualZBulkSeriesRing Y A₀ hA₀ L φ e hφ hunit →+* T)
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (j : Fin (L + 1) → {k : ℕ // 0 < k})
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    {Ξ : Type} (κ : Ξ → Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) 2)
    (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (x : Ξ)
    (u : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ] T) :
    (quantumModuleOfCoefficientOperators Y A₀ hA₀ L φ e hφ hunit T F d j ops κ χ w).2.2.2.1 x u =
      (LinearMap.lTensor (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
        (LinearMap.mulLeft ℂ z ∘ₗ ops.curveDerivation (χ x) (w x))) u +
      (quantumModuleOfCoefficientOperators Y A₀ hA₀ L φ e hφ hunit T F d j ops κ χ w).1
        ((DirectSum.of _ 2 (κ x)) ⊗ₜ[ℂ] (1 : T)) u := by
  unfold quantumModuleOfCoefficientOperators
  dsimp only []
  rw [piScalarRight_coords_symm_lTensor (quantumPoincareBasis Y φ).1 z
    (ops.curveDerivation (χ x) (w x)) u]
end HodgeAtoms
