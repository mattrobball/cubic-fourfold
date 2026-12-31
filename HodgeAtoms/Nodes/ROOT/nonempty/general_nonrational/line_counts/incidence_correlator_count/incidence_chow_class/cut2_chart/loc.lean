module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.bihomogeneous_caps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55.comp_public.chartW55
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.generic_point
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Homotopy.Contractible
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.RegularLocalRing.Basic


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Pure commutative-algebra helper for `cut2_chart_prime`: proves `IsLocalization.Away minorB R2`
for the canonical ring homomorphism `ψB : MvPolynomial (Fin 5) B →+* R2`. -/
lemma cut2_chart_isLoc
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom)
    (r s a b : Fin 6) (hab : a ≠ b) (i : Fin 5) :
    let coeff (k : Fin 4) : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ :=
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun m => Polynomial.C (MvPolynomial.X (Sum.inl m)) +
          Polynomial.C (MvPolynomial.X (Sum.inr m)) * Polynomial.X) F).coeff k.1
    let R1 := Localization.Away (chartMinor r s a b)
    let f₃R : R1 := algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (dehomog2 r s (coeff 3))
    let Q1 := R1 ⧸ Ideal.span {f₃R}
    let gQ : Q1 := Ideal.Quotient.mk (Ideal.span {f₃R})
      (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1
        (dehomog2 r s (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv (r.succAbove i) F))))
    let R2 := Localization.Away gQ
    let A_s := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span (Set.singleton (MvPolynomial.aeval
        (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) F))
    let gAs (m : Fin 6) : A_s := Ideal.Quotient.mk _
      (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X)
        (MvPolynomial.pderiv m F))
    let B := Localization.Away (gAs (r.succAbove i))
    let minorB : MvPolynomial (Fin 5) B :=
      (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
        (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (chartMinor r s a b))
    IsDomain Q1 → gQ ≠ 0 →
      ∀ (toR2_B : B →+* R2)
        (htoR2 : ∀ p : MvPolynomial (Fin 5) ℂ,
          toR2_B (algebraMap A_s B (Ideal.Quotient.mk _ p)) =
            algebraMap Q1 R2 (Ideal.Quotient.mk (Ideal.span {f₃R})
              (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (MvPolynomial.rename Sum.inr p)))),
        let ψB : MvPolynomial (Fin 5) B →+* R2 :=
          MvPolynomial.eval₂Hom toR2_B (fun j => algebraMap Q1 R2
            (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (MvPolynomial.X (Sum.inl j)))))
        letI : Algebra (MvPolynomial (Fin 5) B) R2 := ψB.toAlgebra
        IsLocalization.Away minorB R2 := by
  classical
  intro coeff R1 f₃R Q1 gQ R2 A_s gAs B minorB hDomQ1 hgQ_ne toR2_B htoR2 ψB
  haveI : IsDomain Q1 := hDomQ1
  letI : Algebra (MvPolynomial (Fin 5) B) R2 := ψB.toAlgebra
  have hc3 : coeff 3 = MvPolynomial.rename Sum.inr F := (coeff_formulas F hhom).2.2.1
  obtain ⟨x₀, y₀, hyNe, _, _, _, hxNe, hMinNe⟩ :=
    exists_smooth_cubic_generic_point F hF hhom hSmooth
  have hMinNe0 : chartMinor r s a b ≠ 0 := fun h => by
    let ev0 : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (Sum.elim (fun m => x₀ (r.succAbove m) / x₀ r) (fun m => y₀ (s.succAbove m) / y₀ s))
    have hev0_u : ∀ k, ev0 (uCoord r k) = x₀ k / x₀ r := fun k => by
      obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
      · simp [ev0, uCoord, Fin.insertNth_apply_same, div_self (hxNe k)]
      · simp [ev0, uCoord, Fin.insertNth_apply_succAbove]
    have hev0_v : ∀ k, ev0 (vCoord s k) = y₀ k / y₀ s := fun k => by
      obtain rfl | ⟨m, rfl⟩ := Fin.eq_self_or_eq_succAbove s k
      · simp [ev0, vCoord, Fin.insertNth_apply_same, div_self (hyNe k)]
      · simp [ev0, vCoord, Fin.insertNth_apply_succAbove]
    have h1 : ev0 (chartMinor r s a b) = (x₀ a * y₀ b - x₀ b * y₀ a) / (x₀ r * y₀ s) := by
      dsimp only [chartMinor]; rw [map_sub, map_mul, map_mul, hev0_u, hev0_v, hev0_u, hev0_v]; ring
    rw [h, map_zero] at h1
    exact div_ne_zero (hMinNe a b hab) (mul_ne_zero (hxNe r) (hyNe s)) h1.symm
  have hψB_eq : ∀ p : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ,
      ψB ((MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
        (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) p)) =
        algebraMap Q1 R2 (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      have hC : MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (MvPolynomial.C c) =
          MvPolynomial.C (MvPolynomial.C c) := by simp
      rw [hC, MvPolynomial.map_C, RingHom.comp_apply]
      simp only [ψB, MvPolynomial.eval₂Hom_C]
      rw [htoR2 (MvPolynomial.C c)]; simp
    | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | mul_X p k hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hp]
      congr 1
      cases k with
      | inl j =>
        have hXl : MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (MvPolynomial.X (Sum.inl j)) =
            MvPolynomial.X j := by simp
        rw [hXl, MvPolynomial.map_X]
        exact MvPolynomial.eval₂Hom_X' _ _ j
      | inr j =>
        have hXr : MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (MvPolynomial.X (Sum.inr j)) =
            MvPolynomial.C (MvPolynomial.X j) := by simp
        rw [hXr, MvPolynomial.map_C, RingHom.comp_apply]
        simp only [ψB, MvPolynomial.eval₂Hom_C]
        rw [htoR2 (MvPolynomial.X j)]; simp
  have hSum : ∀ q : MvPolynomial (Fin 5) ℂ,
      MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (MvPolynomial.rename Sum.inr q) = MvPolynomial.C q := by
    intro q
    simpa using DFunLike.congr_fun (MvPolynomial.sumAlgEquiv_comp_rename_inr (R := ℂ) (S₁ := Fin 5) (S₂ := Fin 5)) q
  have hRenG : ∀ G : MvPolynomial (Fin 6) ℂ,
      dehomog2 r s (MvPolynomial.rename Sum.inr G) =
        MvPolynomial.rename Sum.inr (MvPolynomial.aeval (Fin.insertNth s (1 : MvPolynomial (Fin 5) ℂ) MvPolynomial.X) G) := by
    intro G
    change ((dehomog2 r s).comp (MvPolynomial.rename Sum.inr)) G =
      ((MvPolynomial.rename Sum.inr).comp (MvPolynomial.aeval _)) G
    congr 1; apply MvPolynomial.algHom_ext; intro k
    obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove s k
    · simp [dehomog2, vCoord, Fin.insertNth_apply_same]
    · simp [dehomog2, vCoord, Fin.insertNth_apply_succAbove]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (ψB (minorB ^ n))
    rw [map_pow, hψB_eq]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := R1) (chartMinor r s a b)).map
      ((algebraMap Q1 R2).comp (Ideal.Quotient.mk (Ideal.span {f₃R})))).pow n
  · intro z
    obtain ⟨⟨q, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers gQ) z
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨⟨p, ⟨_, m, rfl⟩⟩, hr'⟩ := IsLocalization.surj (Submonoid.powers (chartMinor r s a b)) r'
    let gUnit : Bˣ := (IsLocalization.Away.algebraMap_isUnit (gAs (r.succAbove i))).unit
    let numB : MvPolynomial (Fin 5) B :=
      MvPolynomial.C (gUnit⁻¹ ^ n : B) *
        (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
          (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) p)
    refine ⟨⟨numB, ⟨minorB ^ m, m, rfl⟩⟩, ?_⟩
    change z * ψB (minorB ^ m) = ψB numB
    have hStep : z * (algebraMap Q1 R2 gQ) ^ n = algebraMap Q1 R2 (Ideal.Quotient.mk _ r') := by
      simpa [map_pow] using hz
    have hr'' : r' * (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (chartMinor r s a b)) ^ m =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 p := by
      simpa [map_pow] using hr'
    have hStep2 : algebraMap Q1 R2 (Ideal.Quotient.mk _ r') * ψB (minorB ^ m) =
        algebraMap Q1 R2 (Ideal.Quotient.mk _ (algebraMap _ _ p)) := by
      rw [map_pow, hψB_eq, ← map_pow, ← map_pow, ← map_mul, ← map_mul, hr'']
    have hG : ψB (MvPolynomial.C (gUnit : B)) = algebraMap Q1 R2 gQ := by
      simp only [ψB, MvPolynomial.eval₂Hom_C, gUnit, IsUnit.unit_spec, gAs]
      rw [htoR2, ← hRenG]
    have hInv : ψB (MvPolynomial.C (gUnit⁻¹ ^ n : B)) * (ψB (MvPolynomial.C (gUnit : B))) ^ n = 1 := by
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul, ← mul_pow, Units.inv_mul, one_pow, map_one, map_one]
    have hMulG : z * ψB (minorB ^ m) * (algebraMap Q1 R2 gQ) ^ n =
        ψB numB * (algebraMap Q1 R2 gQ) ^ n := by
      calc
        _ = (z * (algebraMap Q1 R2 gQ) ^ n) * ψB (minorB ^ m) := by ring
        _ = algebraMap Q1 R2 (Ideal.Quotient.mk _ (algebraMap _ _ p)) := by rw [hStep, hStep2]
        _ = ψB numB * (ψB (MvPolynomial.C (gUnit : B))) ^ n := by
          dsimp only [numB]
          rw [map_mul, hψB_eq, mul_right_comm, hInv, one_mul]
        _ = _ := by rw [hG]
    exact ((IsLocalization.Away.algebraMap_isUnit gQ).pow n).mul_right_cancel hMulG
  · intro x y hxy
    change ψB x = ψB y at hxy
    have hsub : ψB (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hDen : ∀ u : MvPolynomial (Fin 5) B, ∃ (n : ℕ) (p : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ),
        MvPolynomial.C ((algebraMap A_s B (gAs (r.succAbove i))) ^ n) * u =
          (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
            (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) p) := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c =>
        obtain ⟨⟨a', ⟨_, n, rfl⟩⟩, hc⟩ := IsLocalization.surj (Submonoid.powers (gAs (r.succAbove i))) c
        obtain ⟨p0, rfl⟩ := Ideal.Quotient.mk_surjective a'
        refine ⟨n, MvPolynomial.rename Sum.inr p0, ?_⟩
        have hc' : c * (algebraMap A_s B (gAs (r.succAbove i))) ^ n =
            algebraMap A_s B (Ideal.Quotient.mk _ p0) := by
          simpa [map_pow] using hc
        rw [← map_mul, mul_comm, hc', hSum, MvPolynomial.map_C]; rfl
      | add u₁ u₂ h₁ h₂ =>
        obtain ⟨n₁, p₁, hp₁⟩ := h₁
        obtain ⟨n₂, p₂, hp₂⟩ := h₂
        refine ⟨n₁ + n₂, MvPolynomial.rename Sum.inr
            ((MvPolynomial.aeval (Fin.insertNth s 1 MvPolynomial.X)
              (MvPolynomial.pderiv (r.succAbove i) F)) ^ n₂) * p₁ +
            MvPolynomial.rename Sum.inr
            ((MvPolynomial.aeval (Fin.insertNth s 1 MvPolynomial.X)
              (MvPolynomial.pderiv (r.succAbove i) F)) ^ n₁) * p₂, ?_⟩
        rw [pow_add, map_mul, mul_add]
        have hA1 : MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₁) *
            MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₂) * u₁ =
            MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₂) *
              (MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₁) * u₁) := by ring
        have hA2 : MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₁) *
            MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₂) * u₂ =
            MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₁) *
              (MvPolynomial.C (algebraMap A_s B (gAs (r.succAbove i)) ^ n₂) * u₂) := by ring
        rw [hA1, hA2, hp₁, hp₂, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
        congr 1 <;> (congr 1; rw [hSum, MvPolynomial.map_C]; simp [gAs])
      | mul_X u j hu' =>
        obtain ⟨n, p, hp⟩ := hu'
        refine ⟨n, p * MvPolynomial.X (Sum.inl j), ?_⟩
        rw [← mul_assoc, hp, map_mul, map_mul]
        congr 1; simp
    obtain ⟨n, p, hp⟩ := hDen (x - y)
    have hp0 : algebraMap Q1 R2
        (Ideal.Quotient.mk _ (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 p)) = 0 := by
      rw [← hψB_eq p, ← hp, map_mul, hsub, mul_zero]
    have hpQ0 : Ideal.Quotient.mk (Ideal.span {f₃R})
        (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 p) = 0 :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers gQ) _ _).mp hp0 |>.elim fun ⟨c, hc⟩ hcm => by
        obtain ⟨k', rfl⟩ := hc
        exact (mul_eq_zero.mp hcm).resolve_left (pow_ne_zero k' hgQ_ne)
    obtain ⟨q1, hq1⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hpQ0)
    obtain ⟨⟨q2, ⟨_, m, rfl⟩⟩, hq2⟩ :=
      IsLocalization.surj (Submonoid.powers (chartMinor r s a b)) q1
    have hq2' : q1 * (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (chartMinor r s a b)) ^ m =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 q2 := by
      simpa [map_pow] using hq2
    have hEqR1 : algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1
        (p * chartMinor r s a b ^ m) =
        algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ) R1 (dehomog2 r s (coeff 3) * q2) := by
      rw [map_mul, map_mul, map_pow, hq1, mul_assoc, hq2']
    have hEqR55 : p * chartMinor r s a b ^ m = dehomog2 r s (coeff 3) * q2 := by
      obtain ⟨⟨c, k', rfl⟩, hc⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (chartMinor r s a b)) R1).mp hEqR1
      exact mul_left_cancel₀ (pow_ne_zero k' hMinNe0) hc
    have hMap0 := congrArg (fun t => (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
      (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) t)) hEqR55
    rw [map_mul, map_mul, map_pow, map_mul, map_mul, map_pow] at hMap0
    have hF3Zero : (MvPolynomial.map ((algebraMap A_s B).comp (Ideal.Quotient.mk _)))
        (MvPolynomial.sumAlgEquiv ℂ (Fin 5) (Fin 5) (dehomog2 r s (coeff 3))) = 0 := by
      rw [hc3, hRenG F, hSum, MvPolynomial.map_C, RingHom.comp_apply,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), map_zero, map_zero]
    rw [hF3Zero, zero_mul, ← hp] at hMap0
    refine ⟨⟨minorB ^ m, m, rfl⟩, sub_eq_zero.mp ?_⟩
    rw [← mul_sub]
    have hU : IsUnit (MvPolynomial.C ((algebraMap A_s B (gAs (r.succAbove i))) ^ n) : MvPolynomial (Fin 5) B) :=
      ((IsLocalization.Away.algebraMap_isUnit (gAs (r.succAbove i))).pow n).map MvPolynomial.C
    apply hU.mul_left_cancel
    rw [mul_zero]
    calc
      _ = MvPolynomial.C ((algebraMap A_s B (gAs (r.succAbove i))) ^ n) * (x - y) * minorB ^ m := by ring
      _ = 0 := hMap0

end HodgeAtoms.IncidenceChowClass
end
end
