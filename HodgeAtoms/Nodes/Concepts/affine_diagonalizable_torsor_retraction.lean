module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Galois

public noncomputable section

open TauCeti
open scoped TensorProduct

namespace HodgeAtoms

variable (R Λ : Type*) [CommSemiring R] [Monoid Λ] {A B : Type*}
  [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra B A] [IsScalarTower R B A] [Module.FaithfullyFlat B A]
  [ComoduleAlgebra R (MonoidAlgebra R Λ) A]
variable (hB : ∀ b : B, algebraMap B A b ∈ ComoduleAlgebra.coinvariants R (MonoidAlgebra R Λ) A)
variable (hg : Function.Injective (ComoduleAlgebra.galoisMap B hB))

/-- Descent of the identity-weight projector to a base-linear retraction.
This formula also applies to a torsor without a chosen section. -/
@[blueprint "affine_diagonalizable_torsor_retraction"]
def affineDiagonalizableTorsorRetraction :
    {r : A →ₗ[B] B // (∀ a, algebraMap B A (r a) = Comodule.weightProj R Λ A 1 a) ∧
      ∀ b, r (algebraMap B A b) = b} := by
  let w := Comodule.weightProj R Λ A 1
  have hw (a : A) : w a ∈ ComoduleAlgebra.coinvariants R (MonoidAlgebra R Λ) A :=
    ComoduleAlgebra.mem_coinvariants.mpr (Comodule.coact_weightProj (R := R) (G := Λ) 1 a)
  let u (a : A) : B := (ComoduleAlgebra.coinvariantsEquiv hB hg).symm ⟨w a, hw a⟩
  have spec (a : A) : algebraMap B A (u a) = w a :=
    ComoduleAlgebra.algebraMap_coinvariantsEquiv_symm_apply hB hg ⟨w a, hw a⟩
  have inj := FaithfulSMul.algebraMap_injective B A
  let r : A →ₗ[B] B :=
    { toFun := u
      map_add' := fun a a' => inj <| calc
        algebraMap B A (u (a + a')) = w (a + a') := spec _
        _ = w a + w a' := w.map_add _ _
        _ = algebraMap B A (u a + u a') := by rw [map_add, spec, spec]
      map_smul' := fun b a => inj <| calc
        algebraMap B A (u (b • a)) = w (algebraMap B A b * a) := by rw [Algebra.smul_def, spec]
        _ = algebraMap B A b * w a := by
          simpa only [w, ComoduleAlgebra.mulLeftHom_apply] using
            ((ComoduleAlgebra.mulLeftHom (algebraMap B A b) (hB b)).map_weightProj 1 a).symm
        _ = algebraMap B A (b * u a) := by rw [map_mul, spec] }
  refine ⟨r, spec, fun b => inj ?_⟩
  exact (spec _).trans (Comodule.weightProj_of_mem
    (R := R) (G := Λ) (g := 1) (Comodule.mem_weightSpace.mpr (ComoduleAlgebra.mem_coinvariants.mp (hB b))))

end HodgeAtoms
