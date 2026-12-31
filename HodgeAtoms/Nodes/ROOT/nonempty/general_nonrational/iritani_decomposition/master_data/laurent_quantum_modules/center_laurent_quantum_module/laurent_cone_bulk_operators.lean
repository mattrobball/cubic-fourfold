module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual_public.LaurentConeBulkActual

@[expose] public section

namespace HodgeAtoms

/-- The coefficient operators of the actual degreewise completed Laurent cone-and-bulk algebra:
the continuous algebra maps `z ↦ -z` and odd-coordinate parity, and the continuous derivations
`z∂_z`, the left super-derivatives `∂_{b_k}`, and the Euler derivation with weight `χ` on curves
and `w` on `a`. The field `actual` says that `T`, its topology and `z`, `a`, `Q`, `b` are that
completion and its coordinates, and fixes the action of each operator on the Laurent scalars
through their coefficients of `z^j a^k`. Stated over `ℂ` as in Iritani, Section 3, equation
`Z_qconn_La`. -/
@[blueprint "laurent_cone_bulk_operators"]
structure LaurentConeBulkOperators
    (T : Type) [Ring T] [Algebra ℂ T] [τ : TopologicalSpace T]
    (C : Type) [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    (z a : T) (Q : C → T) (b : {k : ℕ // 0 < k} → T) where
  /-- The substitution `z ↦ -z`. -/
  reflect : T →ₐ[ℂ] T
  reflect_continuous : Continuous reflect
  reflect_z : reflect z = -z
  reflect_a : reflect a = a
  reflect_Q : ∀ c, reflect (Q c) = Q c
  reflect_b : ∀ k, reflect (b k) = b k
  /-- The odd-coordinate parity involution. -/
  parity : T →ₐ[ℂ] T
  parity_continuous : Continuous parity
  parity_z : parity z = z
  parity_a : parity a = a
  parity_Q : ∀ c, parity (Q c) = Q c
  parity_b : ∀ k, parity (b k) = (-1 : ℂ) ^ d k • b k
  /-- The derivation `z∂_z`. -/
  zEuler : T →ₗ[ℂ] T
  zEuler_continuous : Continuous zEuler
  zEuler_mul : ∀ f g, zEuler (f * g) = zEuler f * g + f * zEuler g
  zEuler_z : zEuler z = z
  zEuler_a : zEuler a = 0
  zEuler_Q : ∀ c, zEuler (Q c) = 0
  zEuler_b : ∀ k, zEuler (b k) = 0
  /-- The left super-derivative in a bulk coordinate. -/
  bulkDerivative : {k : ℕ // 0 < k} → T →ₗ[ℂ] T
  bulkDerivative_continuous : ∀ k, Continuous (bulkDerivative k)
  bulkDerivative_mul : ∀ k f g, bulkDerivative k (f * g) =
    bulkDerivative k f * g + (if Odd (d k) then parity f else f) * bulkDerivative k g
  bulkDerivative_z : ∀ k, bulkDerivative k z = 0
  bulkDerivative_a : ∀ k, bulkDerivative k a = 0
  bulkDerivative_Q : ∀ k c, bulkDerivative k (Q c) = 0
  bulkDerivative_b : ∀ k l, bulkDerivative k (b l) = if k = l then 1 else 0
  /-- The Euler derivation with weight `χ` on curves and `w` on `a`. -/
  curveDerivation : (C →+ ℂ) → ℂ → T →ₗ[ℂ] T
  curveDerivation_continuous : ∀ χ w, Continuous (curveDerivation χ w)
  curveDerivation_mul : ∀ χ w f g, curveDerivation χ w (f * g) =
    curveDerivation χ w f * g + f * curveDerivation χ w g
  curveDerivation_z : ∀ χ w, curveDerivation χ w z = 0
  curveDerivation_a : ∀ χ w, curveDerivation χ w a = w • a
  curveDerivation_Q : ∀ χ w c, curveDerivation χ w (Q c) = χ c • Q c
  curveDerivation_b : ∀ χ w k, curveDerivation χ w (b k) = 0
  /-- `T` is the actual completion with these coordinates, and the operators act on its Laurent
  scalars `s f` by the stated changes of the coefficients of `z^j a^k`. -/
  actual : LaurentConeBulkActual T τ C d z a Q b reflect.toLinearMap parity.toLinearMap zEuler
    bulkDerivative curveDerivation

end HodgeAtoms
