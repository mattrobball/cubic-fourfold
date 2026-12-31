module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Mathlib.RingTheory.Regular.RegularSequence


@[expose] public section

universe u v

open CategoryTheory

namespace HodgeAtoms

variable (A : Type u) [CommRing A]
variable (E : Type v) [AddCommGroup E] [Module A E]

-- Retired nodes (ledger RETIRE, user "No delete. Retire.", Nov 11 2026): kept unused; users use the Tau Ceti declarations.







/-- The augmentation annihilates the image of the first Koszul differential. -/
@[blueprint "def.koszul_complex.augmentation_differential"]
theorem koszulAugmentationDifferential (φ : Module.Dual A E)
    (x : ExteriorAlgebra.exteriorPower A 1 E) :
    (Ideal.Quotient.mkₐ A (Ideal.span (Set.range φ)))
      (ExteriorAlgebra.algebraMapInv (CliffordAlgebra.contractLeft φ x)) = 0 := by
  have hx : (x : ExteriorAlgebra A E) ∈
      (LinearMap.range (ExteriorAlgebra.ι A : E →ₗ[A] ExteriorAlgebra A E)) ^ 1 := x.property
  rw [pow_one] at hx
  rcases hx with ⟨a, ha⟩
  rw [← ha, CliffordAlgebra.contractLeft_ι]
  simp only [ExteriorAlgebra.algebraMapInv, AlgHom.commutes]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span ⟨a, rfl⟩






end HodgeAtoms
