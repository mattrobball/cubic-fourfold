module

public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import StacksFrontier.RingTheory.TensorProduct.IsBaseChangeBijectiveSquare

public section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A constant sheaf rank gives the same stalk ranks on affine global
sections when the coefficient ring is identified by an isomorphism. -/
theorem regularSpecialization_rankTransfer {U : Scheme.{0}} [IsAffine U]
    (E : FiniteLocallyFreeSheaf U) {R : Type} [CommRing R] (k : R ≃+* Γ(U, ⊤))
    (r : ℕ) (hr : ∀ x : U, E.rank x = r) :
    let _ := Module.compHom Γ(E.obj, ⊤) k.toRingHom
    ∀ p : PrimeSpectrum R, Module.rankAtStalk Γ(E.obj, ⊤) p = r := by
  intro inst p
  obtain ⟨_, _⟩ := E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property ⊤
    (isAffineOpen_top U)
  let _ := k.symm.toRingHom.toAlgebra
  have : IsScalarTower Γ(U, ⊤) R Γ(E.obj, ⊤) := by
    constructor
    intro a b m
    change k (k.symm a * b) • m = a • (k b • m)
    rw [map_mul, k.apply_symm_apply, mul_smul]
  have hb := Stacks.IsBaseChange.of_bijective_algebraMap (R := Γ(U, ⊤)) (S := R)
    (M := Γ(E.obj, ⊤)) k.symm.bijective
  rw [Module.rankAtStalk_isBaseChange hb p, E.rankAtStalk_sections (isAffineOpen_top U), hr]

end HodgeAtoms.Stack
