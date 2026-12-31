module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Localization of the extended Rees algebra

The extended Rees algebra commutes with inverting one element: if `S = R[1/f]`, then
`S[t, J S t⁻¹] = R[t, J t⁻¹][1/f]`. This is the quasi-coherence of the extended Rees algebra
sheaf, needed to glue the deformation to the normal cone (Fulton, Intersection Theory, 5.1).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/DeformationNormalCone/ExtendedRees.lean, Apache-2.0.
Modified: stated for Mathlib's `IsLocalization.Away` on the subalgebra of Laurent polynomials.
-/

@[expose] public section

namespace HodgeAtoms

open LaurentPolynomial

/-- If `S` is the localization of `R` away from `f`, `J` is an ideal of `R` and `J' = J S` its
extension to `S`, then the extended Rees algebra `S[t, J' t⁻¹]` is the localization of
`R[t, J t⁻¹]` away from the constant `f`, along the map applying `R → S` to the coefficients. -/
@[blueprint "def.chow.extended_rees_localization"]
theorem extendedReesAlgebra.isLocalization_away {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (J' : Ideal S)
    (h : J.map (algebraMap R S) = J') :
    letI := (extendedReesAlgebra.map (algebraMap R S) h.le).toAlgebra
    IsLocalization.Away (algebraMap R (extendedReesAlgebra J) f) (extendedReesAlgebra J') := by
  classical
  let := (extendedReesAlgebra.map (algebraMap R S) h.le).toAlgebra
  set φ := algebraMap R S
  have hψ : ∀ y : extendedReesAlgebra J,
      ((algebraMap (extendedReesAlgebra J) (extendedReesAlgebra J') y : extendedReesAlgebra J') :
        S[T;T⁻¹]) = AddMonoidAlgebra.mapRingHom ℤ φ (y : R[T;T⁻¹]) := fun _ => rfl
  have hf : ((algebraMap R (extendedReesAlgebra J) f : extendedReesAlgebra J) : R[T;T⁻¹]) =
      C f := by
    simp [LaurentPolynomial.algebraMap_apply]
  have hmapC : ∀ r : R, AddMonoidAlgebra.mapRingHom ℤ φ (C r) = C (φ r) := fun r => by
    rw [← LaurentPolynomial.single_eq_C, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.mapRingHom_single]
  have hC : ∀ c : S, C c ∈ extendedReesAlgebra J' := fun c => by
    simpa [LaurentPolynomial.algebraMap_apply] using (extendedReesAlgebra J').algebraMap_mem c
  have hCR : ∀ r : R, C r ∈ extendedReesAlgebra J := fun r => by
    simpa [LaurentPolynomial.algebraMap_apply] using (extendedReesAlgebra J).algebraMap_mem r
  have hsingle : ∀ (m : ℤ) (a : R), a ∈ J ^ (-m).toNat →
      AddMonoidAlgebra.single m a ∈ extendedReesAlgebra J := fun m a ha k => by
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with hk
    · exact hk ▸ ha
    · exact Ideal.zero_mem _
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · -- `f` becomes a unit
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := S) f
    refine IsUnit.of_mul_eq_one ⟨C (↑u⁻¹ : S), hC _⟩ (Subtype.ext ?_)
    change AddMonoidAlgebra.mapRingHom ℤ φ
      ((algebraMap R (extendedReesAlgebra J) f : extendedReesAlgebra J) : R[T;T⁻¹]) *
        C (↑u⁻¹ : S) = 1
    rw [hf, hmapC, ← map_mul, show φ f = ↑u from hu.symm, Units.mul_inv, map_one]
  · -- surjectivity up to powers of `f`
    intro s
    let Q : S[T;T⁻¹] → Prop := fun g => ∃ (n : ℕ) (x : R[T;T⁻¹]), x ∈ extendedReesAlgebra J ∧
      g * C (φ f) ^ n = AddMonoidAlgebra.mapRingHom ℤ φ x
    have hdecomp : (s : S[T;T⁻¹]) = ∑ m ∈ (s : S[T;T⁻¹]).coeff.support,
        AddMonoidAlgebra.single m ((s : S[T;T⁻¹]).coeff m) := by
      conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff (s : S[T;T⁻¹]),
        ← Finsupp.sum_single (s : S[T;T⁻¹]).coeff]
      rw [AddMonoidAlgebra.ofCoeff_finsuppSum]
      rfl
    have hQ : Q s := by
      rw [hdecomp]
      refine Finset.sum_induction _ Q ?_ ⟨0, 0, Subalgebra.zero_mem _, by simp⟩ ?_
      · rintro g₁ g₂ ⟨n₁, x₁, hx₁, e₁⟩ ⟨n₂, x₂, hx₂, e₂⟩
        refine ⟨n₁ + n₂, x₁ * C f ^ n₂ + x₂ * C f ^ n₁, ?_, ?_⟩
        · exact add_mem (mul_mem hx₁ (pow_mem (hCR f) _)) (mul_mem hx₂ (pow_mem (hCR f) _))
        · rw [map_add, map_mul, map_mul, map_pow, map_pow, hmapC, ← e₁, ← e₂]
          ring
      · intro m _
        have hc : (s : S[T;T⁻¹]).coeff m ∈ (J ^ (-m).toNat).map φ := by
          rw [Ideal.map_pow, h]; exact s.2 m
        obtain ⟨⟨⟨a, ha⟩, ⟨_, n, rfl⟩⟩, e⟩ :=
          (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S).1 hc
        refine ⟨n, AddMonoidAlgebra.single m a, hsingle m a ha, ?_⟩
        rw [AddMonoidAlgebra.mapRingHom_single, ← e, ← map_pow, ← map_pow,
          ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.single_mul_single, add_zero]
    obtain ⟨n, x, hx, e⟩ := hQ
    refine ⟨n, ⟨x, hx⟩, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hψ, hψ, hf, hmapC]
    exact e
  · -- the kernel is `f`-power torsion
    intro a b hab
    set z : R[T;T⁻¹] := (a : R[T;T⁻¹]) - b
    have hz : ∀ m, φ (z.coeff m) = 0 := fun m => by
      have := congrArg (fun g : extendedReesAlgebra J' => (g : S[T;T⁻¹]).coeff m) hab
      simp only [hψ, AddMonoidAlgebra.coeff_mapRingHom] at this
      simp [z, AddMonoidAlgebra.coeff_sub, map_sub, this]
    have hk : ∀ m, ∃ k : ℕ, f ^ k * z.coeff m = 0 := fun m => by
      obtain ⟨⟨_, k, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) S _).1 (hz m)
      exact ⟨k, e⟩
    choose k hk using hk
    refine ⟨∑ m ∈ z.coeff.support, k m, Subtype.ext ?_⟩
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_pow, hf, ← sub_eq_zero, ← mul_sub,
      ← map_pow, ← LaurentPolynomial.single_eq_C]
    refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => ?_)
    rw [AddMonoidAlgebra.coeff_single_zero_mul]
    change f ^ _ * z.coeff m = 0
    by_cases hm : m ∈ z.coeff.support
    · rw [← Nat.sub_add_cancel (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm), pow_add,
        mul_assoc, hk, mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hm, mul_zero]

end HodgeAtoms
