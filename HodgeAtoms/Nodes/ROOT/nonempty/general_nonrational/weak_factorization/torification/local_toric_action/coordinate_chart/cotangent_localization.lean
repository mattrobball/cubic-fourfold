module

public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Etale.Kaehler
import TauCeti.RingTheory.TensorProduct.IsBaseChange

public section

open scoped TensorProduct KaehlerDifferential

namespace HodgeAtoms

/-- The cotangent space at a point does not change under a formally étale extension of the ring,
for example under localization. -/
theorem exists_cotangent_equiv_of_formallyEtale (K A O κ : Type*) [CommRing K] [CommRing A]
    [CommRing O] [CommRing κ] [Algebra K A] [Algebra K O] [Algebra A O] [IsScalarTower K A O]
    [Algebra O κ] [Algebra A κ] [IsScalarTower A O κ] [Algebra.FormallyEtale A O] :
    ∃ e : (κ ⊗[O] Ω[O⁄K]) ≃ₗ[κ] (κ ⊗[A] Ω[A⁄K]), ∀ a : A,
      e (1 ⊗ₜ KaehlerDifferential.D K O (algebraMap A O a)) =
        1 ⊗ₜ KaehlerDifferential.D K A a := by
  refine ⟨(KaehlerDifferential.isBaseChange_of_formallyEtale K A O).cancelBaseChange κ,
    fun a => ?_⟩
  rw [← KaehlerDifferential.map_D K K A O a]
  exact (KaehlerDifferential.isBaseChange_of_formallyEtale K A O).cancelBaseChange_tmul κ 1 _

end HodgeAtoms
