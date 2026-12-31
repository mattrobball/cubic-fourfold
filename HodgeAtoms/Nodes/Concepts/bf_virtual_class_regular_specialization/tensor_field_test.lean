module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.branch_product
import TauCeti.Algebra.Algebra.Pi

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- It suffices to lift each individual lower branch with prescribed field
embedding to a unique upper branch with its embedding. -/
theorem regularSpecialization_tensorFieldTest {K M : Type} [Field K] [Field M] [Algebra K M]
    {I J : Type} [Finite I]
    (L : I → Type) [∀ i, Field (L i)] [∀ i, Algebra K (L i)]
    (N : J → Type) [∀ j, Field (N j)] [∀ j, Algebra M (N j)]
    (p : ∀ j, M ⊗[K] (∀ i, L i) →ₐ[M] N j)
    (F : Type) [Field F] [Algebra M F]
    (lift : letI := ((algebraMap M F).comp (algebraMap K M)).toAlgebra
      ∀ (i : I) (u : L i →ₐ[K] F), ∃! z : Σ j, N j →ₐ[M] F,
        ∀ x : ∀ l, L l, z.2 (p z.1 ((1 : M) ⊗ₜ[K] x)) = u (x i)) :
    Function.Bijective (fun z : Σ j, N j →ₐ[M] F => z.2.comp (p z.1)) := by
  let a := ((algebraMap M F).comp (algebraMap K M)).toAlgebra
  have tower : IsScalarTower K M F := IsScalarTower.of_algebraMap_eq' rfl
  rw [Function.bijective_iff_existsUnique]
  intro f
  let g : (∀ i, L i) →ₐ[K] F := (f.restrictScalars K).comp Algebra.TensorProduct.includeRight
  obtain ⟨i, u, hu⟩ := AlgHom.exists_eq_comp_piEvalAlgHom g
  have ev (x : ∀ l, L l) : f ((1 : M) ⊗ₜ[K] x) = u (x i) := DFunLike.congr_fun hu x
  obtain ⟨z, hz, uniq⟩ := lift i u
  refine ⟨z, ?_, ?_⟩
  · apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro r
      exact ((z.2.comp (p z.1)).commutes r).trans (f.commutes r).symm
    · exact AlgHom.ext fun x => (hz x).trans (ev x).symm
  · intro w hw
    exact uniq w fun x => (DFunLike.congr_fun hw ((1 : M) ⊗ₜ[K] x)).trans (ev x)

end HodgeAtoms
