module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.novikov_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Limits
public import Mathlib.Algebra.Category.AlgCat.Symmetric

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

set_option cleanup.letToHave false in
/-- Scalar extension of the actual quantum D-module of `Y` along a coefficient map `F` into an
algebra `T` with coefficient operators. Structure constants, the Euler vector, the grading
matrix and the pairing kernel are pushed forward by `F`, keeping the Koszul sign on the second
coefficient. As in `quantumDModule`, the output of a connection represents an element of the
target with a formal factor `z⁻¹` removed. -/
@[blueprint "quantum_module_of_coefficient_operators"]
noncomputable def quantumModuleOfCoefficientOperators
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
    (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) :
    let H := ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n
    let U := H ⊗[ℂ] T
    (U →ₗ[ℂ] U →ₗ[ℂ] U) × (Fin (L + 1) → U → U) × (U → U) × (Ξ → U → U) ×
      (U →ₗ[ℂ] U →ₗ[ℂ] T) := by
  intro H U
  let J := Fin (L + 1)
  let D := quantumDModule Y A₀ hA₀ L φ e hφ hunit
  have hD : actualZBulkSeriesRing Y A₀ hA₀ L φ e hφ hunit = D.1 := by
    dsimp only [D, quantumDModule, actualZBulkSeriesRing]
  let F' : D.1 →+* T := hD ▸ F
  let basis := (quantumPoincareBasis Y φ).1
  let coords : U ≃ₗ[ℂ] (J → T) :=
    (TensorProduct.comm ℂ H T).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ T) basis.equivFun).trans
        (TensorProduct.piScalarRight ℂ ℂ T J))
  let tw (i : J) : T →ₗ[ℂ] T := if Odd (e i) then ops.parity else LinearMap.id
  let twAdd (i : J) : T →+ T := (tw i).toAddMonoidHom
  let unitVector (i : J) : J → D.1 := Pi.single i 1
  let starKernel (i l k : J) : T := F' (D.2.1 (unitVector i) (unitVector l) k)
  let pairKernel (i l : J) (_ : Unit) : T :=
    F' (D.2.2.2.2.2.2.2 (unitVector i) (unitVector l))
  let contract := signedCoordinateContraction twAdd starKernel
  let pairContract := signedCoordinateContraction twAdd pairKernel
  have smul_left {K : Type} (kernel : J → J → K → T) (c : ℂ) (f g : J → T) :
      signedCoordinateContraction twAdd kernel (c • f) g =
        c • signedCoordinateContraction twAdd kernel f g := by
    funext k
    simp [signedCoordinateContraction, Finset.smul_sum]
  have smul_right {K : Type} (kernel : J → J → K → T) (c : ℂ) (f g : J → T) :
      signedCoordinateContraction twAdd kernel f (c • g) =
        c • signedCoordinateContraction twAdd kernel f g := by
    funext k
    simp [signedCoordinateContraction, twAdd, Finset.smul_sum]
  let star : U →ₗ[ℂ] U →ₗ[ℂ] U :=
    LinearMap.mk₂ ℂ (fun x y => coords.symm (contract (coords x) (coords y)))
      (fun x x' y => by simp [map_add])
      (fun c x y => by
        simp only [map_smul]
        rw [show contract (c • coords x) (coords y) = c • contract (coords x) (coords y) from
          smul_left starKernel c _ _, map_smul])
      (fun x y y' => by simp [map_add])
      (fun c x y => by
        simp only [map_smul]
        rw [show contract (coords x) (c • coords y) = c • contract (coords x) (coords y) from
          smul_right starKernel c _ _, map_smul])
  let reflected (x : U) : J → T := fun i => ops.reflect (coords x i)
  have reflected_add (x x' : U) : reflected (x + x') = reflected x + reflected x' := by
    funext i
    simp [reflected]
  have reflected_smul (c : ℂ) (x : U) : reflected (c • x) = c • reflected x := by
    funext i
    simp [reflected]
  let pairing : U →ₗ[ℂ] U →ₗ[ℂ] T :=
    LinearMap.mk₂ ℂ (fun x y => pairContract (reflected x) (coords y) ())
      (fun x x' y => by simp [reflected_add])
      (fun c x y => by
        rw [reflected_smul]
        exact congrFun (congrArg (fun h => h (coords y))
          (show (signedCoordinateContraction twAdd pairKernel (c • reflected x) :
              (J → T) → Unit → T) = _ from
            funext fun g => smul_left pairKernel c (reflected x) g)) ())
      (fun x y y' => by simp [map_add])
      (fun c x y => by
        rw [map_smul]
        exact congrFun (smul_right pairKernel c (reflected x) (coords y)) ())
  let eulerVector : U := coords.symm fun k => F' (D.2.2.1 k)
  let gradingMatrix (f : J → T) (l : J) : T :=
    ∑ k, f k * F' (D.2.2.2.1 (unitVector k) l)
  let nablaBulk (i : J) (u : U) : U :=
    coords.symm (fun l => z * ops.bulkDerivative (j i) (coords u l)) +
      star (coords.symm (Pi.single i 1)) u
  let nablaZ (u : U) : U :=
    coords.symm (fun l => z * (ops.zEuler (coords u l) + gradingMatrix (coords u) l)) -
      star eulerVector u
  let nablaDivisor (x : Ξ) (u : U) : U :=
    coords.symm (fun l => z * ops.curveDerivation (χ x) (w x) (coords u l)) +
      star ((DirectSum.of _ 2 (κ x) : H) ⊗ₜ[ℂ] (1 : T)) u
  exact ⟨star, nablaBulk, nablaZ, nablaDivisor, pairing⟩

end HodgeAtoms
