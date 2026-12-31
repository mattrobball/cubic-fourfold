module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.matrix_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix.api

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

/-- Matrix transport from an ambient action of `κ` to its scalar extension on the family `v`:
if `E` is the operator on `D ⊗[ℂ] V` corresponding to `κ` through `TensorProduct.comm`, if the
action of `κ` on the basis `e` has matrix `A` over `C`, and if `κ` acts on `v` with scalar
extension matrix `K`, then the operator on `S ⊗[ℂ] V` with matrix `A.map ψ` satisfies the same
action with coefficients `ψ (K l j)`. -/
theorem translatedEulerMatrices_action_of_ambient {I J V C D S : Type*}
    [AddCommGroup V] [Module ℂ V] [Fintype I] [DecidableEq I] [Fintype J]
    [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D] [CommRing S] [Algebra ℂ S]
    (e : Module.Basis I ℂ V) (v : J → V) (A : Matrix I I C) (K : Matrix J J C)
    (ι : C →ₐ[ℂ] D) (hι : Function.Injective ι) (ψ : C →ₐ[ℂ] S)
    (κ : V ⊗[ℂ] D → V ⊗[ℂ] D) (E : (D ⊗[ℂ] V) →ₗ[D] (D ⊗[ℂ] V))
    (hE : ∀ x, E ((1 : D) ⊗ₜ[ℂ] x) = TensorProduct.comm ℂ V D (κ (x ⊗ₜ[ℂ] (1 : D))))
    (hA : ∀ j, TensorProduct.comm ℂ V D (κ (e j ⊗ₜ[ℂ] (1 : D))) = ∑ l, ι (A l j) ⊗ₜ[ℂ] e l)
    (hK : IsScalarExtensionMatrix κ v (fun l j => ι (K l j))) :
    ∀ j, Matrix.toLin (e.baseChange S) (e.baseChange S) (A.map ψ) ((1 : S) ⊗ₜ[ℂ] v j) =
      ∑ l, ψ (K l j) ⊗ₜ[ℂ] v l := by
  refine translatedEulerMatricesMatrixTransport (k := ℂ) e v A K ι hι ψ (fun j => ?_)
  have hEq : Matrix.toLin (e.baseChange D) (e.baseChange D) (A.map ι) = E := by
    apply Module.Basis.ext (e.baseChange D)
    intro i
    rw [Matrix.toLin_self, Module.Basis.baseChange_apply, hE, hA]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul']
    simp
  rw [hEq, hE, (isScalarExtensionMatrix_iff κ v _).mp hK j, map_sum]
  exact Finset.sum_congr rfl fun l _ => TensorProduct.comm_tmul ℂ V D (v l) (ι (K l j))

end HodgeAtoms
