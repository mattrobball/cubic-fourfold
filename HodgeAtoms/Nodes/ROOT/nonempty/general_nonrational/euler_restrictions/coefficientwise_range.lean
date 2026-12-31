module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Let `K` be a field, `X` a `K`-vector space, `R` a commutative ring with a `K`-module structure commuting with multiplication by `R`, `W ⊆ X` a subspace
and `c j : R → K` a family of linear functionals that jointly separate the points of `R`. If an
`R`-linear endomorphism `κ` of `X ⊗ R` is such that, for every `x ∈ W` and every `j`, applying
`c j` to the `R`-coordinate of `κ (x ⊗ 1)` gives an element of `W`, then `κ` maps the image of
`W ⊗ R` in `X ⊗ R` into itself. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficientwise_range"]
theorem range_rTensor_stable_of_coefficients
    {K X R ι : Type*} [Field K] [AddCommGroup X] [Module K X] [CommRing R] [Module K R]
    [SMulCommClass K R R]
    (c : ι → R →ₗ[K] K) (hc : ∀ f : R, (∀ j, c j f = 0) → f = 0)
    (W : Submodule K X) :
    letI : Module R (X ⊗[K] R) := (TensorProduct.comm K R X).symm.toAddEquiv.module R
    ∀ κ : X ⊗[K] R →ₗ[R] X ⊗[K] R,
      (∀ x ∈ W, ∀ j, TensorProduct.rid K X
        (TensorProduct.map LinearMap.id (c j) (κ (x ⊗ₜ[K] (1 : R)))) ∈ W) →
      ∀ t ∈ LinearMap.range (LinearMap.rTensor R W.subtype),
        κ t ∈ LinearMap.range (LinearMap.rTensor R W.subtype) := by
  classical
  intro κ hκ
  let _ : Module R (X ⊗[K] R) := (TensorProduct.comm K R X).symm.toAddEquiv.module R
  -- An element all of whose coefficients lie in `W` comes from `W ⊗ R`.
  have key : ∀ t : X ⊗[K] R,
      (∀ j, TensorProduct.rid K X (TensorProduct.map LinearMap.id (c j) t) ∈ W) →
        t ∈ LinearMap.range (LinearMap.rTensor R W.subtype) := by
    intro t ht
    have hexact : Function.Exact (LinearMap.rTensor R W.subtype)
        (LinearMap.rTensor R W.mkQ) :=
      rTensor_exact R (LinearMap.exact_subtype_mkQ W) (Submodule.mkQ_surjective W)
    refine (hexact t).1 ?_
    let b := Module.Basis.ofVectorSpace K (X ⧸ W)
    refine (TensorProduct.equivFinsuppOfBasisLeft (R := K) (N := R) b).injective ?_
    rw [map_zero]
    ext i
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply, Finsupp.coe_zero, Pi.zero_apply]
    refine hc _ fun j => ?_
    have hformula : ∀ u : X ⊗[K] R,
        c j (TensorProduct.lid K R ((b.coord i).rTensor R (LinearMap.rTensor R W.mkQ u))) =
          b.coord i (W.mkQ (TensorProduct.rid K X (TensorProduct.map LinearMap.id (c j) u))) := by
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul x f => simp [mul_comm]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hzero : W.mkQ (TensorProduct.rid K X (TensorProduct.map LinearMap.id (c j) t)) = 0 :=
      (Submodule.Quotient.mk_eq_zero W).2 (ht j)
    rw [hformula, hzero, map_zero]
  -- The image of `W ⊗ R` is stable under multiplication by `R`.
  have hsmul : ∀ (f : R) (t : X ⊗[K] R),
      t ∈ LinearMap.range (LinearMap.rTensor R W.subtype) →
        f • t ∈ LinearMap.range (LinearMap.rTensor R W.subtype) := by
    rintro f _ ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul x g =>
        refine ⟨x ⊗ₜ[K] (f * g), ?_⟩
        change (x : X) ⊗ₜ[K] (f * g) = (TensorProduct.comm K R X)
          (f • (TensorProduct.comm K R X).symm ((x : X) ⊗ₜ[K] g))
        simp [TensorProduct.smul_tmul']
    | add a b ha hb =>
        rw [map_add, smul_add]
        exact Submodule.add_mem _ ha hb
  rintro _ ⟨w, rfl⟩
  induction w using TensorProduct.inductionOn with
  | tmul x f =>
      have hxf : LinearMap.rTensor R W.subtype (x ⊗ₜ[K] f) =
          f • ((x : X) ⊗ₜ[K] (1 : R)) := by
        change (x : X) ⊗ₜ[K] f = (TensorProduct.comm K R X)
          (f • (TensorProduct.comm K R X).symm ((x : X) ⊗ₜ[K] (1 : R)))
        simp [TensorProduct.smul_tmul']
      rw [hxf, map_smul]
      exact hsmul f _ (key _ (hκ x x.2))
  | add a b ha hb =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ ha hb

end HodgeAtoms
