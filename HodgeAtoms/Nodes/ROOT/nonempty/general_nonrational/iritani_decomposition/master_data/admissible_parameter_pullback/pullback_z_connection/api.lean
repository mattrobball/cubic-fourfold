module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct BigOperators

namespace HodgeAtoms

/-- The grading connection commutes with coefficient substitution fixing the grading
variable, provided the coefficient Euler operator and the evaluated product commute
with substitution. This includes the chain-rule term for a z-dependent parameter. -/
theorem pullbackZConnection_specialize
    {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {J : Type} [Fintype J] (A B : AlgCat.{0} ℂ) [TopologicalSpace A] [TopologicalSpace B]
    (φ : A →ₐ[ℂ] B) {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    {z' a' : B} (hz' : φ z = z') {Q' : C → B} {b' : {k : ℕ // 0 < k} → B}
    (opsA : LaurentConeBulkOperators A C d z a Q b)
    (opsB : LaurentConeBulkOperators B C d z' a' Q' b')
    (hD : ∀ x, φ (opsA.zEuler x) = opsB.zEuler (φ x))
    (dim : ℕ) (c₁ : ⨁ i, V i) (basis : J → ⨁ i, V i) (deg : J → ℕ) (u : J → A)
    (starA : (A ⊗[ℂ] (⨁ i, V i)) →+ (A ⊗[ℂ] (⨁ i, V i)) →+ (A ⊗[ℂ] (⨁ i, V i)))
    (starB : (B ⊗[ℂ] (⨁ i, V i)) →+ (B ⊗[ℂ] (⨁ i, V i)) →+ (B ⊗[ℂ] (⨁ i, V i)))
    (hstar : ∀ x y, φ.toLinearMap.rTensor _ (starA x y) =
      starB (φ.toLinearMap.rTensor _ x) (φ.toLinearMap.rTensor _ y))
    (s : (⨁ i, V i) ⊗[ℂ] A) :
    φ.toLinearMap.lTensor _ (pullbackZConnection A d opsA dim c₁ basis deg u starA s) =
      pullbackZConnection B d opsB dim c₁ basis deg (φ ∘ u) starB (φ.toLinearMap.lTensor _ s) := by
  subst z'
  classical
  let H := ⨁ i, V i
  have commute (D : A →ₗ[ℂ] A) (D' : B →ₗ[ℂ] B) (hd : ∀ a, φ (D a) = D' (φ a))
      (t : H ⊗[ℂ] A) :
      φ.toLinearMap.lTensor H (D.lTensor H t) = D'.lTensor H (φ.toLinearMap.lTensor H t) := by
    have eq : φ.toLinearMap ∘ₗ D = D' ∘ₗ φ.toLinearMap := LinearMap.ext hd
    simpa only [LinearMap.lTensor_comp_apply] using congrArg (fun f => f.lTensor H t) eq
  have hz (t : H ⊗[ℂ] A) :
      φ.toLinearMap.lTensor H (((LinearMap.mulLeft ℂ z) ∘ₗ opsA.zEuler).lTensor H t) =
        ((LinearMap.mulLeft ℂ (φ z)) ∘ₗ opsB.zEuler).lTensor H (φ.toLinearMap.lTensor H t) :=
    commute _ _ (fun a => by change φ (z * opsA.zEuler a) = φ z * opsB.zEuler (φ a)
                             rw [map_mul, hD]) t
  have hμ (μ : H →ₗ[ℂ] H) (t : H ⊗[ℂ] A) :
      φ.toLinearMap.lTensor H (TensorProduct.map μ (LinearMap.mulLeft ℂ z) t) =
        TensorProduct.map μ (LinearMap.mulLeft ℂ (φ z)) (φ.toLinearMap.lTensor H t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v a => simp [map_mul]
    | add x y hx hy => simp [hx, hy]
  have hcomm (x : (A : Type) ⊗[ℂ] H) :
      φ.toLinearMap.lTensor H ((TensorProduct.comm ℂ H A).symm x) =
        (TensorProduct.comm ℂ H B).symm (φ.toLinearMap.rTensor H x) := by
    rw [TensorProduct.comm_symm, TensorProduct.comm_symm]
    exact LinearMap.lTensor_comm φ.toLinearMap x
  simp only [pullbackZConnection, map_add, map_sub]
  rw [hz, hμ, hcomm, hstar, hcomm, hstar]
  simp [LinearMap.rTensor_comm, pullbackEulerField, hD] <;> rfl

/-- The `z`-connection of `iritaniZConnection` commutes with coefficient substitution
fixing `z`, provided the coefficient Euler operator and the evaluated product commute
with substitution. This is `pullbackZConnection_specialize` at the dimension, Chern
class and basis of `iritaniZConnection`. -/
theorem iritaniZConnection_specialize
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φY : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (A B : AlgCat.{0} ℂ) [TopologicalSpace A] [TopologicalSpace B]
    (φ : A →ₐ[ℂ] B) {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    {z' a' : B} (hz' : φ z = z') {Q' : C → B} {b' : {k : ℕ // 0 < k} → B}
    (opsA : LaurentConeBulkOperators A C d z a Q b)
    (opsB : LaurentConeBulkOperators B C d z' a' Q' b')
    (hD : ∀ x, φ (opsA.zEuler x) = opsB.zEuler (φ x))
    (u : Fin (L + 1) → A)
    (starA : (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
      (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)))
    (starB : (B ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
      (B ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
      (B ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)))
    (hstar : ∀ x y, φ.toLinearMap.rTensor _ (starA x y) =
      starB (φ.toLinearMap.rTensor _ x) (φ.toLinearMap.rTensor _ y))
    (s : (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) ⊗[ℂ] A) :
    φ.toLinearMap.lTensor _
        (iritaniZConnection Y φY deg A d opsA u starA s) =
      iritaniZConnection Y φY deg B d opsB (φ ∘ u) starB (φ.toLinearMap.lTensor _ s) := by
  rw [iritaniZConnection.eq_def]
  dsimp only
  exact pullbackZConnection_specialize
    (V := fun n => Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)
    A B φ d hz' opsA opsB hD
    (TopologicalSpace.dim Y.over.left)
    (DirectSum.of _ 2 (complexifiedTangentChernClass Y))
    (quantumPoincareBasis Y φY).1 deg u starA starB hstar s

end HodgeAtoms
