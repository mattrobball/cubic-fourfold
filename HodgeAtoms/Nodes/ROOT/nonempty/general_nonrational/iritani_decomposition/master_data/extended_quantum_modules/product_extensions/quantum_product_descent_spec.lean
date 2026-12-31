module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Limits
public import Mathlib.Algebra.Category.AlgCat.Symmetric

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (energyOnEffectiveNumericalClasses)

set_option cleanup.letToHave false in
/-- The graded tensor descent assertion for the actual z-extended quantum product
and a specified coefficient substitution into a graded target with its parity action. -/
@[blueprint "quantum_product_descent_spec"]
noncomputable def quantumProductDescentSpec
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (target R : AlgCat ℂ) (hTarget : target = R)
    (η : actualZBulkSeriesRing Y A hA L φ deg hφ hunit →+* target)
    (degreePiece : ℤ → Submodule ℂ R) (parity : R →ₗ[ℂ] R)
    (_hParity : Function.Involutive parity) : Prop := by
  let J := Fin (L + 1)
  let N := TopologicalSpace.dim Y.over.left
  let R₀ := novikovRing ℂ Y.over N A hA
  let pieces : ℤ → Submodule ℂ R₀ := fun w =>
    (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
      (novikov_ring.actualNovikovGrading Y.over N) w).comap R₀.val.toLinearMap
  let d : J → ℤ := fun i => 2 - (deg i : ℤ)
  let ε : J → ZMod 2 := fun i => (deg i : ZMod 2)
  have series : ∃ _ : GradedAlgebra pieces, (∀ w : ℤ, Odd w → pieces w = ⊥) ∧
      (∀ i, (d i : ZMod 2) = ε i) := by
    obtain ⟨grading, even, parity, _⟩ := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    exact ⟨grading, even, parity⟩
  letI : GradedAlgebra pieces := series.choose
  let zData := zBulkSeriesRing (R := R₀) pieces d ε series.choose_spec.1 series.choose_spec.2
  let ops := zBulkSeriesOperations (R := R₀) pieces d ε series.choose_spec.1 series.choose_spec.2
  let B := zData.1.1
  have hSource : actualZBulkSeriesRing Y A hA L φ deg hφ hunit = B := by
    dsimp only [actualZBulkSeriesRing, B, zData]
  let ηSource : B →+* target := hSource ▸ η
  let ηB : B →+* R := hTarget ▸ ηSource
  let scalar := zData.1.2.1.1.comp (algebraMap ℂ R₀)
  letI : Algebra ℂ B :=
    scalar.toAlgebra' fun c x => zData.1.2.1.2 (algebraMap ℂ R₀ c) x
  let Q := quantumDModule Y A hA L φ deg hφ hunit
  have hQ : Q.1 = B := by dsimp only [Q, B, zData, quantumDModule]
  let starCoord : (J → B) →+ (J → B) →+ (J → B) := hQ ▸ Q.2.1
  let M := fun n : ℕ => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
  let H := ⨁ n : ℕ, M n
  let bases := quantumPoincareBasis Y φ
  let e := bases.1
  let dual := bases.2.1
  let coords {K : Type} [Fintype K] (basis : Module.Basis K ℂ H) :
      (H ⊗[ℂ] B) ≃ₗ[ℂ] (K → B) :=
    (TensorProduct.comm ℂ H B).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ B) basis.equivFun).trans
        (TensorProduct.piScalarRight (R := ℂ) (S := ℂ) (N := B) (ι := K)))
  let star (x y : H ⊗[ℂ] B) := (coords e).symm (starCoord (coords e x) (coords e y))
  let U := H ⊗[ℂ] R
  let sign (p : ZMod 2) : ℂ := (-1) ^ p.val
  let piece (w : ℤ) (p : ZMod 2) : Submodule ℂ U := Submodule.span ℂ
    {x | ∃ (n : ℕ) (α : M n) (a : R),
      x = DirectSum.of M n α ⊗ₜ[ℂ] a ∧
      a ∈ degreePiece (w - n) ∧ parity a = sign (p - (n : ZMod 2)) • a}
  let includeZ : (bulkSeriesRing Y A hA L φ deg hφ hunit).1 → B := by
    dsimp only [bulkSeriesRing, signedSeriesRingData]
    exact fun x => ops.1 x
  let c := bulkCorrelatorSeries Y A hA L φ deg hφ hunit
  exact ∃ hη : ∀ c : ℂ, ηB (algebraMap ℂ B c) = algebraMap ℂ R c,
    let ηₐ : B →ₐ[ℂ] R := { ηB with commutes' := hη }
    let T := TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) ηₐ.toLinearMap
    let prescribe (F : U →ₗ[ℂ] U →ₗ[ℂ] U) :=
      ∀ (m n : ℕ) (α : M m) (β : M n) (a b : R) (p : ZMod 2),
        parity b = sign p • b →
        F (DirectSum.of M m α ⊗ₜ[ℂ] a) (DirectSum.of M n β ⊗ₜ[ℂ] b) =
          sign ((m : ZMod 2) * p) •
            TensorProduct.map (LinearMap.id : H →ₗ[ℂ] H) (LinearMap.mulLeft ℂ (a * b))
              (T (star (DirectSum.of M m α ⊗ₜ[ℂ] (1 : B))
                       (DirectSum.of M n β ⊗ₜ[ℂ] (1 : B))))
    ∃ F : U →ₗ[ℂ] U →ₗ[ℂ] U, prescribe F ∧
      (∀ F' : U →ₗ[ℂ] U →ₗ[ℂ] U, prescribe F' → F' = F) ∧
      (∀ (u v : ℤ) (p q : ZMod 2) (x y : U),
        x ∈ piece u p → y ∈ piece v q → F x y ∈ piece (u + v) (p + q)) ∧
      (∀ x y, T (star x y) = F (T x) (T y)) ∧
      (∀ {K : Type} [Fintype K] (basis : Module.Basis K ℂ H),
        (∀ k, ∃ (n : ℕ) (a : M n), basis k = DirectSum.of M n a) →
        ∀ i j,
          let m := coords basis (star (basis i ⊗ₜ[ℂ] (1 : B)) (basis j ⊗ₜ[ℂ] (1 : B)))
          F (basis i ⊗ₜ[ℂ] (1 : R)) (basis j ⊗ₜ[ℂ] (1 : R)) =
            ∑ k, basis k ⊗ₜ[ℂ] ηB (m k)) ∧
      (∀ i j : J, F (e i ⊗ₜ[ℂ] (1 : R)) (e j ⊗ₜ[ℂ] (1 : R)) =
        ∑ k : J, dual k ⊗ₜ[ℂ] ηB (includeZ (c i j k)))

end HodgeAtoms
