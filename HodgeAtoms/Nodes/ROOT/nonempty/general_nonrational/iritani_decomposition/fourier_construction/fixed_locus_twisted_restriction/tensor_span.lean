module
public import TauCeti.RingTheory.TensorProduct.IsBaseChange

public section
open scoped TensorProduct
namespace HodgeAtoms.Stack

/-- A mixed generator remains a generator on every affine base change. -/
theorem bigJFixed_tensor_span {R S L K X Y : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup L] [Module R L] [AddCommGroup K] [Module R K]
    [AddCommGroup X] [Module R X] [Module S X] [IsScalarTower R S X]
    [AddCommGroup Y] [Module R Y] [Module S Y] [IsScalarTower R S Y]
    {f : L →ₗ[R] X} {g : K →ₗ[R] Y} (hf : IsBaseChange S f) (hg : IsBaseChange S g)
    (x y : L) (z w : K) (E : R ≃ₗ[R] (L ⊗[R] K))
    (h : E 1 = x ⊗ₜ[R] w + y ⊗ₜ[R] z) (v : X ⊗[S] Y) :
    ∃ a : S, v = a • (f x ⊗ₜ[S] g w + f y ⊗ₜ[S] g z) := by
  let p := TensorProduct.mapOfCompatibleSMul S R R X Y ∘ₗ TensorProduct.map f g
  have hp : IsBaseChange S p := hf.tensorProduct hg
  refine hp.inductionOn v ?_ ?_ ?_
  · intro m
    obtain ⟨r,rfl⟩ := E.surjective m
    refine ⟨algebraMap R S r, ?_⟩
    rw [algebraMap_smul, ← show r • (1 : R) = r from mul_one r, map_smul, h, map_smul,
      map_add, smul_eq_mul, mul_one]
    rfl
  · rintro s n ⟨r,rfl⟩
    exact ⟨s*r, (mul_smul s r _).symm⟩
  · rintro m n ⟨r,rfl⟩ ⟨s,rfl⟩
    exact ⟨r+s, (add_smul r s _).symm⟩
end HodgeAtoms.Stack
