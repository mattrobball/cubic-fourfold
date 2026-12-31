module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUp.Transform
public import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Colon
import TauCeti.Algebra.Regular.SMul

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- Separation of strict transforms on a blow-up along a sum of ideals: blowing up
`K = S ⊔ J` separates the strict transforms of `S` and `J`, i.e. their sum is `⊤`. -/
@[blueprint "iritani_center_section_strict_transform_separation"]
theorem HodgeAtoms.strictTransformSupEqTop {Y : Scheme.{0}} (S J : Y.IdealSheafData) :
    S.strictTransform (S ⊔ J) ⊔ J.strictTransform (S ⊔ J) = ⊤ := by
  set K : Y.IdealSheafData := S ⊔ J with hK
  set π : K.blowUp ⟶ Y := K.blowUpπ with hπ
  set ℰ : K.blowUp.IdealSheafData := K.comap π with hℰdef
  have hℰinv : ℰ.IsInvertible :=
    Scheme.IdealSheafData.blowUp.isInvertible_comap_π K
  have hℰ : ℰ.IsEffectiveCartier := by
    rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
    intro x
    obtain ⟨U, hxU, a, ha, hUa⟩ := hℰinv x
    exact ⟨U, hxU, a, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).mpr ha, hUa⟩
  have hℰsup : ℰ = S.comap π ⊔ J.comap π := Scheme.IdealSheafData.comap_sup S J π
  have hleS : S.comap π ≤ ℰ := hℰsup.symm ▸ le_sup_left
  have hleJ : J.comap π ≤ ℰ := hℰsup.symm ▸ le_sup_right
  have hA : S.comap π = (AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ * ℰ :=
    Scheme.IdealSheafData.eq_colon_mul _ _ hℰ.locallyPrincipal hleS
  have hB : J.comap π = (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ * ℰ :=
    Scheme.IdealSheafData.eq_colon_mul _ _ hℰ.locallyPrincipal hleJ
  have hCD : (AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ ⊔ (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ = ⊤ := by
    apply hℰ.mul_left_cancel
    calc ℰ * ((AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ ⊔ (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ)
        = ℰ * (AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ ⊔ ℰ * (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ :=
          Scheme.IdealSheafData.mul_inf _ _ _
      _ = (AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ * ℰ ⊔ (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ * ℰ := by
          rw [mul_comm ℰ ((AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ),
            mul_comm ℰ ((AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ)]
      _ = S.comap π ⊔ J.comap π := by rw [← hA, ← hB]
      _ = ℰ := hℰsup.symm
      _ = ℰ * ⊤ := (Scheme.IdealSheafData.mul_top ℰ).symm
  have hC_le : (AlgebraicGeometry.Scheme.IdealSheafData.colon (S.comap π)) ℰ ≤ S.strictTransform K := by
    have h := Scheme.IdealSheafData.colon_pow_le_saturate (S.comap π) ℰ 1
    rw [pow_one] at h
    exact h
  have hD_le : (AlgebraicGeometry.Scheme.IdealSheafData.colon (J.comap π)) ℰ ≤ J.strictTransform K := by
    have h := Scheme.IdealSheafData.colon_pow_le_saturate (J.comap π) ℰ 1
    rw [pow_one] at h
    exact h
  exact eq_top_iff.mpr (hCD.symm ▸ sup_le (hC_le.trans le_sup_left) (hD_le.trans le_sup_right))
