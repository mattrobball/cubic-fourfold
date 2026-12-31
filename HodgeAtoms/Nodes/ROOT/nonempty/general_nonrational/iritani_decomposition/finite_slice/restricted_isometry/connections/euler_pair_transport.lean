module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.euler_pair

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Combine the summand calculations along identifications of the two pullback operator
families. The row dimension and the column degree may have a common shift. -/
theorem finiteSlice_euler_pair_of_eq
    {A H V K L I Ξ : Type} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [DecidableEq K]
    (b : K → H) (v : L → V) (ψ : L → K → A)
    (β : Module.Basis K ℂ H) (hb : ∀ k, β k = b k)
    (ξ : Ξ) (ι : K → I) (w : K → A) (δ : A → A) (z : A)
    (q q' : K → ℂ) (d d' : ℕ)
    (hd : ∀ k, q k - d = q' k - d')
    {P P' : (I → H ⊗[ℂ] A → H ⊗[ℂ] A) × (Ξ → H ⊗[ℂ] A → H ⊗[ℂ] A)}
    {R R' : (I → V ⊗[ℂ] A → V ⊗[ℂ] A) × (Ξ → V ⊗[ℂ] A → V ⊗[ℂ] A)}
    (hP : P = P') (hR : R = R')
    {Z : H ⊗[ℂ] A → H ⊗[ℂ] A} {Y : V ⊗[ℂ] A → V ⊗[ℂ] A} :
  let e := TensorProduct.comm ℂ H A
  let f := TensorProduct.comm ℂ V A
  let M (x : A) := LinearMap.lTensor H (LinearMap.mulLeft ℂ x)
  let N (x : A) := LinearMap.lTensor V (LinearMap.mulLeft ℂ x)
  (∃ T : H ⊗[ℂ] A →+ H ⊗[ℂ] A, (∀ x, T x = Z x) ∧
    (∀ c x, e (T (e.symm (c • e x))) = δ c • e x + c • e (T x)) ∧
    ∀ k, let y := ∑ i, b i ⊗ₜ[ℂ] (if i = k then (1 : A) else 0)
         Z y = M (((q k - d) / 2) • z) y - P'.2 ξ y - ∑ j, M (w j) (P'.1 (ι j) y)) →
  (∃ U : V ⊗[ℂ] A →+ V ⊗[ℂ] A, (∀ y, U y = Y y) ∧
    (∀ c y, f (U (f.symm (c • f y))) = δ c • f y + c • f (U y)) ∧
    ∀ k, let y := ∑ i, v i ⊗ₜ[ℂ] ψ i k
         Y y = N (((q' k - d') / 2) • z) y - R'.2 ξ y - ∑ j, N (w j) (R'.1 (ι j) y)) →
    finiteSliceEulerColumns b v ψ (fun j => P.1 (ι j)) (fun j => R.1 (ι j)) P.2 R.2 Z Y := by
  subst P'
  subst R'
  exact finiteSlice_euler_pair b v ψ (fun j => P.1 (ι j)) (fun j => R.1 (ι j))
    P.2 R.2 Z Y β hb ξ w (fun k => ((q k - d) / 2) • z)
    (fun k => ((q' k - d') / 2) • z) δ (fun k => by rw [hd k])

end HodgeAtoms
