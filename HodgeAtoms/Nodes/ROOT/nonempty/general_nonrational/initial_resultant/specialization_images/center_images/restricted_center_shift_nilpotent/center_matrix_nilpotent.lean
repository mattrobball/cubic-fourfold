module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.nilpotent_of_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_general_column
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.product_extensions.graded_product_descent.quantum_poincare_basis_homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Nilpotent.Defs

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

/-- If a cup-product matrix with coefficient vector `v` has `v i` equal to `c` at the unit
degree and zero at every other degree-zero basis vector, then the matrix shifted by `c` is
nilpotent. -/
theorem cupMatrix_shift_nilpotent
    (Y : SmoothProjectiveComplexVariety) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (K : Type) [Field K] [Algebra ℂ K]
    (v : Fin (L + 1) → K) (c : K)
    (hv : ∀ i, deg i = 0 → v i - (if i = 0 then c else 0) = 0) :
    let T := TopCat.of (ComplexPoint Y.over)
    let H : ℕ → Type := fun r =>
      ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
    letI : DirectSum.GSemiring H := singularCohomologyGSemiring T ℂ
    let cmp := DirectSum.congrLinearEquiv fun n =>
      (cochainModelComparison ℂ T n).symm.toLinearEquiv
    let ec := ((quantumPoincareBasis Y φ).1).map cmp.symm
    let a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → ℂ :=
      fun i l k => ec.repr (ec i * ec l) k
    let cup : Matrix (Fin (L + 1)) (Fin (L + 1)) K :=
      fun k l => ∑ i, v i * algebraMap ℂ K (a i l k)
    IsNilpotent (cup - c • 1) := by
  classical
  intro T H cmp ec a cup
  have ha : ∀ l k, a 0 l k = if l = k then 1 else 0 :=
    fun l k => cupMatrix_unit Y L φ deg hφ hunit l k
  have hN_nil : IsNilpotent (Matrix.of fun k l : Fin (L + 1) =>
      ∑ i, (v i - if i = 0 then c else 0) * algebraMap ℂ K (a i l k)) :=
    cupMatrix_isNilpotent Y L φ deg hφ hunit K
      (fun i => v i - if i = 0 then c else 0) hv
  have h := isNilpotent_sub_smul_one_of_entry_function (n := L) (L' := K)
    (a := a) ha v c hN_nil (fun k l => cup k l) (fun l k => rfl)
  have hmat : Matrix.of (fun k l => cup k l) = cup := by ext k l; rfl
  rw [hmat] at h
  exact h

/-- If an ambient matrix `cup` over `K` has nilpotent shift by `c`, and on the image under an
injective linear map `T` of a subspace `S1` with basis `w` its columns are given by `P`, then
`P - c • 1` is nilpotent. -/
theorem isNilpotent_of_baseChange_map_subspace
    {k K X1 X2 I J : Type*} [Field k] [Field K] [Algebra k K]
    [AddCommGroup X1] [Module k X1] [AddCommGroup X2] [Module k X2]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (cup : Matrix I I K) (c : K) (hcup : IsNilpotent (cup - c • 1))
    (b : Module.Basis I k X2)
    (S1 : Submodule k X1) (S' : Submodule k X2)
    (T : X1 →ₗ[k] X2) (hT : Function.Injective T)
    (hS' : S1.map T = S')
    (w : Module.Basis J k S1)
    (P : Matrix J J K)
    (hcol : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K b) (Algebra.TensorProduct.basis K b)
        cup ((1 : K) ⊗ₜ[k] (T (w t).val)) =
        ∑ l : J, P l t ⊗ₜ[k] (T (w l).val)) :
    IsNilpotent (P - c • 1) := by
  classical
  let F : S1 →ₗ[k] S' := LinearMap.codRestrict S' (T.comp S1.subtype)
    (fun x => by
      have hx : T x.val ∈ S1.map T :=
        Submodule.mem_map.mpr ⟨x.val, x.property, rfl⟩
      rwa [hS'] at hx)
  have hF : Function.Injective F := fun a b h =>
    Subtype.ext (hT (congrArg Subtype.val h))
  have hFs : Function.Surjective F := by
    intro y
    let yv : X2 := y.val
    have hy' : yv ∈ S' := y.property
    rw [← hS'] at hy'
    obtain ⟨x, hx, hTx⟩ := Submodule.mem_map.mp hy'
    exact ⟨⟨x, hx⟩, Subtype.ext hTx⟩
  let eB : S1 ≃ₗ[k] S' := LinearEquiv.ofBijective F ⟨hF, hFs⟩
  let bImg : Module.Basis J k S' := w.map eB
  have hbImg : ∀ i : J, (bImg i : X2) = T (w i).val := by
    intro i
    rw [Module.Basis.map_apply]
    rfl
  have hcol' : ∀ t : J,
      Matrix.toLin (Algebra.TensorProduct.basis K b) (Algebra.TensorProduct.basis K b)
        cup ((1 : K) ⊗ₜ[k] (bImg t : X2)) =
        ∑ l : J, P l t ⊗ₜ[k] (bImg l : X2) := by
    intro t
    rw [hbImg t, hcol t]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hbImg l]
  exact isNilpotent_of_baseChange_columns (k := k) (K := K) (X := X2) (I := I) (J := J)
    cup c hcup b S' bImg P hcol'

end HodgeAtoms
