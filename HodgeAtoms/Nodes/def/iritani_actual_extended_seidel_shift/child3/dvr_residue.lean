module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.GoingUp

public noncomputable section
open IsLocalRing
namespace HodgeAtoms

/-- A chosen place after finite extension of a DVR with algebraically
closed residue field induces an isomorphism of residue fields. -/
theorem seidelDvrResidue {R K : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed (ResidueField R)]
    (E : TauCeti.FiniteDVRExtension R K) :
    Function.Bijective (ResidueField.map (algebraMap R E.localRing)) := by
  let φ := ResidueField.map (algebraMap R E.localRing)
  have hs : Function.Surjective (algebraMap (R ⧸ maximalIdeal R)
      (E.integralClosure ⧸ E.prime)) := by
    letI : Field (R ⧸ maximalIdeal R) := inferInstanceAs (Field (ResidueField R))
    letI : IsAlgClosed (R ⧸ maximalIdeal R) :=
      inferInstanceAs (IsAlgClosed (ResidueField R))
    exact (IsAlgClosed.ringHom_bijective_of_isIntegral _
      (algebraMap_isIntegral_iff.mpr inferInstance)).2
  have lift (b : E.integralClosure) :
      ∃ c, φ c = residue E.localRing (algebraMap E.integralClosure E.localRing b) := by
    obtain ⟨x,hx⟩ := hs (Ideal.Quotient.mk E.prime b)
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk E.prime (algebraMap R E.integralClosure r) =
      Ideal.Quotient.mk E.prime b at hx
    refine ⟨residue R r,?_⟩
    unfold φ
    rw [ResidueField.map_residue, IsScalarTower.algebraMap_apply R E.integralClosure E.localRing]
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub, residue_eq_zero_iff]
    change algebraMap R E.integralClosure r - b ∈
      (maximalIdeal E.localRing).under E.integralClosure
    rw [E.under_maximalIdeal_integralClosure]
    exact Ideal.Quotient.eq.mp hx
  refine ⟨φ.injective,?_⟩
  intro z
  obtain ⟨w,rfl⟩ := residue_surjective z
  obtain ⟨⟨a,b⟩,hw⟩ := IsLocalization.surj E.prime.primeCompl w
  obtain ⟨x,hx⟩ := lift a
  obtain ⟨y,hy⟩ := lift b.val
  have hb : φ y ≠ 0 := by
    rw [hy,residue_ne_zero_iff_isUnit]
    exact IsLocalization.map_units E.localRing b
  refine ⟨x / y,?_⟩
  change φ (x / y) = residue E.localRing w
  rw [map_div₀, div_eq_iff hb,hx,hy,← map_mul,hw]

end HodgeAtoms
