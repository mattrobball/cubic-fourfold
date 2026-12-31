module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Matrix transport for a base-changed matrix: if, over `D`, the operator obtained from a
matrix `A` over `C` by applying an injective `k`-algebra map `ι : C →ₐ[k] D` entrywise sends
each `1 ⊗ₜ[k] v j` to the sum with coefficients `ι (K l j)`, then, for every other
`k`-algebra map `ψ : C →ₐ[k] S`, the operator obtained by applying `ψ` entrywise satisfies
the identical action with coefficients `ψ (K l j)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.matrix_transport"]
theorem translatedEulerMatricesMatrixTransport
    {k I J V C D S : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Fintype I] [DecidableEq I] [Fintype J]
    [CommRing C] [Algebra k C] [CommRing D] [Algebra k D]
    [CommRing S] [Algebra k S]
    (e : Module.Basis I k V) (v : J → V)
    (A : Matrix I I C) (K : Matrix J J C)
    (ι : C →ₐ[k] D) (hι : Function.Injective ι) (ψ : C →ₐ[k] S)
    (h : ∀ j, Matrix.toLin (e.baseChange D) (e.baseChange D) (A.map ι)
        ((1 : D) ⊗ₜ[k] v j) = ∑ l, ι (K l j) ⊗ₜ[k] v l) :
    ∀ j, Matrix.toLin (e.baseChange S) (e.baseChange S) (A.map ψ)
        ((1 : S) ⊗ₜ[k] v j) = ∑ l, ψ (K l j) ⊗ₜ[k] v l := by
  -- Coordinates over `D` of the transported operator and of the right-hand sum.
  have hLι : ∀ (j : J) (p : I),
      ((e.baseChange D).repr (Matrix.toLin (e.baseChange D) (e.baseChange D) (A.map ι)
        ((1 : D) ⊗ₜ[k] v j)) p)
        = ∑ i, ι (A p i) * algebraMap k D (e.repr (v j) i) := by
    intro j p
    rw [Matrix.repr_toLin]
    simp [Matrix.mulVec, dotProduct, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def]
  have hRι : ∀ (j : J) (p : I),
      ((e.baseChange D).repr (∑ l, ι (K l j) ⊗ₜ[k] v l) p)
        = ∑ l, algebraMap k D (e.repr (v l) p) * ι (K l j) := by
    intro j p
    simp [map_sum, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  -- Coordinates over `S` of the transported operator and of the right-hand sum.
  have hLψ : ∀ (j : J) (p : I),
      ((e.baseChange S).repr (Matrix.toLin (e.baseChange S) (e.baseChange S) (A.map ψ)
        ((1 : S) ⊗ₜ[k] v j)) p)
        = ∑ i, ψ (A p i) * algebraMap k S (e.repr (v j) i) := by
    intro j p
    rw [Matrix.repr_toLin]
    simp [Matrix.mulVec, dotProduct, Module.Basis.baseChange_repr_tmul,
      Algebra.smul_def]
  have hRψ : ∀ (j : J) (p : I),
      ((e.baseChange S).repr (∑ l, ψ (K l j) ⊗ₜ[k] v l) p)
        = ∑ l, algebraMap k S (e.repr (v l) p) * ψ (K l j) := by
    intro j p
    simp [map_sum, Module.Basis.baseChange_repr_tmul, Algebra.smul_def]
  -- Both coordinate sums over `D` (resp. `S`) are pushforwards of the sums over `C`.
  have hφLι : ∀ (j : J) (p : I),
      ι (∑ i, A p i * algebraMap k C (e.repr (v j) i))
        = ∑ i, ι (A p i) * algebraMap k D (e.repr (v j) i) := by
    intro j p
    simp [map_sum, map_mul, AlgHom.commutes]
  have hφRι : ∀ (j : J) (p : I),
      ι (∑ l, algebraMap k C (e.repr (v l) p) * K l j)
        = ∑ l, algebraMap k D (e.repr (v l) p) * ι (K l j) := by
    intro j p
    simp [map_sum, map_mul, AlgHom.commutes]
  have hφLψ : ∀ (j : J) (p : I),
      ψ (∑ i, A p i * algebraMap k C (e.repr (v j) i))
        = ∑ i, ψ (A p i) * algebraMap k S (e.repr (v j) i) := by
    intro j p
    simp [map_sum, map_mul, AlgHom.commutes]
  have hφRψ : ∀ (j : J) (p : I),
      ψ (∑ l, algebraMap k C (e.repr (v l) p) * K l j)
        = ∑ l, algebraMap k S (e.repr (v l) p) * ψ (K l j) := by
    intro j p
    simp [map_sum, map_mul, AlgHom.commutes]
  intro j
  apply (e.baseChange S).ext_elem
  intro p
  -- Descend the coordinate equality over `D` to `C`, using injectivity of `ι`.
  have hD : ((e.baseChange D).repr (Matrix.toLin (e.baseChange D) (e.baseChange D) (A.map ι)
        ((1 : D) ⊗ₜ[k] v j)) p)
      = ((e.baseChange D).repr (∑ l, ι (K l j) ⊗ₜ[k] v l) p) := by
    rw [h j]
  rw [hLι j p, hRι j p] at hD
  have hC : (∑ i, A p i * algebraMap k C (e.repr (v j) i))
      = ∑ l, algebraMap k C (e.repr (v l) p) * K l j := by
    apply hι
    rw [hφLι j p, hφRι j p]
    exact hD
  have hψ := congrArg ψ hC
  rw [hφLψ j p, hφRψ j p] at hψ
  rw [hLψ j p, hRψ j p]
  exact hψ

end HodgeAtoms
