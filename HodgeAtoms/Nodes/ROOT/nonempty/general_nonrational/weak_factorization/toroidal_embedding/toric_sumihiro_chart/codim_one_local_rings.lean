module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.Algebra.Order.GroupWithZero.Canonical
import TauCeti.RingTheory.SerreCondition.Normal
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.LowEmbeddingDimensionEtale

/-!
# Local rings of a normal scheme and its points of codimension one
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- On a normal integral locally noetherian scheme, a rational function which lies in the local rings
at all generizations of a point `x` whose local ring is a discrete valuation ring lies in the local
ring at `x`. -/
theorem mem_range_stalk_of_forall_isDiscreteValuationRing {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X] [TauCeti.AlgebraicGeometry.IsNormalScheme X] {x : X}
    {y : X.functionField}
    (h : ∀ z : X, z ⤳ x → IsDiscreteValuationRing (X.presheaf.stalk z) →
      y ∈ (algebraMap (X.presheaf.stalk z) X.functionField).range) :
    y ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
  have hn : ∀ z : X, IsIntegrallyClosed (X.presheaf.stalk z) :=
    TauCeti.AlgebraicGeometry.IsNormalScheme.isIntegrallyClosed_stalk
  have hnx := hn x
  refine TauCeti.mem_range_algebraMap_of_forall_height_eq_one fun P hP hP1 => ?_
  by_cases hPm : P = IsLocalRing.maximalIdeal _
  · have h1 : IsDiscreteValuationRing (X.presheaf.stalk x) := by
      refine IsDiscreteValuationRing.of_ringKrullDim_eq_one ?_
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hPm, hP1]
      rfl
    refine ⟨1, fun h2 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h2), ?_⟩
    rw [map_one, one_mul]
    exact h x (specializes_refl x) h1
  · obtain ⟨z, hz, -, hloc⟩ :=
      Stacks.AlgebraicGeometry.exists_specializes_isLocalization_atPrime_stalk x P hPm
    let alg : Algebra (X.presheaf.stalk x) (X.presheaf.stalk z) :=
      (X.presheaf.stalkSpecializes hz).hom.toAlgebra
    have hnz := hn z
    have h1 : IsDiscreteValuationRing (X.presheaf.stalk z) := by
      refine IsDiscreteValuationRing.of_ringKrullDim_eq_one ?_
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (X.presheaf.stalk z), hP1]
      rfl
    obtain ⟨u, rfl⟩ := h z hz h1
    obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj (M := P.primeCompl) (S := X.presheaf.stalk z) u
    have htower : ∀ r : X.presheaf.stalk x, algebraMap (X.presheaf.stalk z) X.functionField
        (algebraMap (X.presheaf.stalk x) (X.presheaf.stalk z) r) =
          algebraMap (X.presheaf.stalk x) X.functionField r := fun r =>
      congrArg (fun k : X.presheaf.stalk x ⟶ X.functionField => k.hom r)
        (X.presheaf.stalkSpecializes_comp ((genericPoint_spec X).specializes trivial) hz)
    refine ⟨s, s.2, a, ?_⟩
    rw [← htower, ← has, map_mul, htower, mul_comm]

/-- The characters which a homomorphism to the multiplicative group of the fraction field of a
discrete valuation ring maps to this ring are the ones on which an integral linear form is
nonnegative. -/
theorem exists_addMonoidHom_nonneg_iff {O K M : Type*} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [AddCommGroup M]
    (u : Multiplicative M →* K) :
    ∃ φ : M →+ ℤ, ∀ m, u (Multiplicative.ofAdd m) ∈ (algebraMap O K).range ↔ 0 ≤ φ m := by
  let v := (IsDiscreteValuationRing.maximalIdeal O).valuation K
  have hu : ∀ m, u m ≠ 0 := fun m h => one_ne_zero (α := K) (by
    rw [← map_one u, ← mul_inv_cancel m, map_mul, h, zero_mul])
  have hv : ∀ m, v (u m) ≠ 0 := fun m => (Valuation.ne_zero_iff v).2 (hu m)
  refine ⟨
    { toFun := fun m => - WithZero.log (v (u (Multiplicative.ofAdd m)))
      map_zero' := by simp
      map_add' := fun a b => by
        rw [ofAdd_add, map_mul, map_mul, WithZero.log_mul (hv _) (hv _), neg_add] }, fun m => ?_⟩
  show _ ↔ 0 ≤ - WithZero.log (v (u (Multiplicative.ofAdd m)))
  rw [neg_nonneg, WithZero.log_le_iff_le_exp (hv _), WithZero.exp_zero]
  constructor
  · rintro ⟨a, ha⟩
    rw [← ha]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a
  · intro h
    exact IsDiscreteValuationRing.exists_lift_of_le_one h

end HodgeAtoms
