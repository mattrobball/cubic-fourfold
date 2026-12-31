module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public noncomputable section

namespace HodgeAtoms

/-- Linear-algebra criterion for transversality of a square of linear maps whose
slices span: if `B` and `J` are injective, `Y` is spanned by the images of `F` and `J`,
and `dim X + dim D = dim Y + dim P`, then `F` carries `range B` into `range J` and the
induced linear map `X / range B → Y / range J` is bijective. -/
theorem hnormal_of_spanning_slices
    {P D X Y : Type*} [AddCommGroup P] [Module ℂ P]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ P] [FiniteDimensional ℂ D]
    [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    (A : P →ₗ[ℂ] D) (B : P →ₗ[ℂ] X) (J : D →ₗ[ℂ] Y) (F : X →ₗ[ℂ] Y)
    (hFB : ∀ p, F (B p) = J (A p))
    (hB : Function.Injective B)
    (hJ : Function.Injective J)
    (hspan : ∀ y : Y, ∃ x : X, ∃ d : D, y = F x + J d)
    (hdim : Module.finrank ℂ X + Module.finrank ℂ D
      = Module.finrank ℂ Y + Module.finrank ℂ P) :
    ∃ hcarry : LinearMap.range B ≤ (LinearMap.range J).comap F,
      Function.Bijective ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) := by
  have hcarry : LinearMap.range B ≤ (LinearMap.range J).comap F := by
    rintro _ ⟨p, rfl⟩
    exact ⟨A p, (hFB p).symm⟩
  have hmk : ∀ x : X,
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry)
        (Submodule.Quotient.mk x) = Submodule.Quotient.mk (F x) :=
    fun x => Submodule.mapQ_apply _ _ _ x
  have hfinX : Module.finrank ℂ (X ⧸ LinearMap.range B) +
        Module.finrank ℂ (LinearMap.range B) = Module.finrank ℂ X :=
    Submodule.finrank_quotient_add_finrank _
  have hfinJ : Module.finrank ℂ (Y ⧸ LinearMap.range J) +
        Module.finrank ℂ (LinearMap.range J) = Module.finrank ℂ Y :=
    Submodule.finrank_quotient_add_finrank _
  have hBr : Module.finrank ℂ (LinearMap.range B) = Module.finrank ℂ P :=
    LinearMap.finrank_range_of_inj hB
  have hJr : Module.finrank ℂ (LinearMap.range J) = Module.finrank ℂ D :=
    LinearMap.finrank_range_of_inj hJ
  have hfin : Module.finrank ℂ (X ⧸ LinearMap.range B)
      = Module.finrank ℂ (Y ⧸ LinearMap.range J) := by
    omega
  have hsurj : Function.Surjective
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) := by
    intro t
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range J) t
    obtain ⟨x, d, hy⟩ := hspan y
    refine ⟨Submodule.Quotient.mk x, ?_⟩
    have hJd0 : Submodule.Quotient.mk (J d) = (0 : Y ⧸ LinearMap.range J) := by
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨d, rfl⟩
    rw [hmk, hy, Submodule.Quotient.mk_add, hJd0, add_zero]
  have hinj : Function.Injective
      ((LinearMap.range B).mapQ (LinearMap.range J) F hcarry) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj
  exact ⟨hcarry, hinj, hsurj⟩

end HodgeAtoms
