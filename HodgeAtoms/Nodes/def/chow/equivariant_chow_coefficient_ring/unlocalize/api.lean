module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.addCommGroupAdditiveCharacter.api

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- In arbitrary torus rank, a total class dies under localization precisely when
the cap action of one denominator kills it. -/
theorem localizedEquivariantChow_tmul_one_eq_zero_iff_general
    {k : Type u} [Field k] {r : ℕ} (X : AffineEquivariantDMStack k r)
    (z : equivariantChowTotalModule X) :
    LocalizedEquivariantChow.tmul X 1 z = 0 ↔
      ∃ s : equivariantChowDenominators.{u} r,
        equivariantOpCap X (equivariantChowCoefficientMap X s.val) z = 0 := by
  classical
  let : Module (EquivariantChowCoefficients.{u} r) (equivariantChowTotalModule X) :=
    Module.compHom (equivariantChowTotalModule X : Type _)
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  have htmul :
      LocalizedEquivariantChow.tmul X
          (1 : Localization (equivariantChowDenominators.{u} r)) z = 0 ↔
        ∃ s : equivariantChowDenominators.{u} r,
          (s : EquivariantChowCoefficients.{u} r) • z = 0 := by
    let e := (LocalizedModule.equivTensorProduct (equivariantChowDenominators.{u} r)
      (equivariantChowTotalModule X : Type _)).symm
    have h1 : e (LocalizedEquivariantChow.tmul X
          (1 : Localization (equivariantChowDenominators.{u} r)) z) =
        LocalizedModule.mk z (1 : equivariantChowDenominators.{u} r) := by
      rw [show LocalizedEquivariantChow.tmul X
            (1 : Localization (equivariantChowDenominators.{u} r)) z =
          (1 : Localization (equivariantChowDenominators.{u} r)) ⊗ₜ[EquivariantChowCoefficients.{u} r] z from rfl]
      exact LocalizedModule.equivTensorProduct_symm_apply_tmul_one
        (equivariantChowDenominators.{u} r) z
    have h2 : LocalizedEquivariantChow.tmul X
          (1 : Localization (equivariantChowDenominators.{u} r)) z = 0 ↔
        LocalizedModule.mk z (1 : equivariantChowDenominators.{u} r) = 0 := by
      constructor
      · intro h
        have h' : LocalizedEquivariantChow.tmul X
              (1 : Localization (equivariantChowDenominators.{u} r)) z =
            (0 : Localization (equivariantChowDenominators.{u} r) ⊗[EquivariantChowCoefficients.{u} r]
              (equivariantChowTotalModule X : Type _)) := h
        rw [← h1, h']
        exact e.map_zero
      · intro h
        have h' : LocalizedModule.mk z (1 : equivariantChowDenominators.{u} r) =
            e (0 : Localization (equivariantChowDenominators.{u} r) ⊗[EquivariantChowCoefficients.{u} r]
              (equivariantChowTotalModule X : Type _)) := by
          rw [h]
          exact e.map_zero.symm
        rw [← h1] at h'
        exact e.injective h'
    rw [h2]
    rw [show (0 : LocalizedModule (equivariantChowDenominators.{u} r)
          (equivariantChowTotalModule X : Type _)) =
        LocalizedModule.mk (0 : (equivariantChowTotalModule X : Type _))
          (1 : equivariantChowDenominators.{u} r) from
      (LocalizedModule.zero_mk 1).symm]
    rw [LocalizedModule.mk_eq]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      simpa [Submonoid.smul_def] using hs
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      simpa [Submonoid.smul_def] using hs
  exact htmul

/-- For a rank-one split torus, a localized total equivariant Chow class `1 ⊗ z` is zero
exactly when some power of the cap action of the first Chern class of the weight-one
character generator annihilates `z`. -/
theorem localizedEquivariantChow_tmul_one_eq_zero_iff
    {k : Type u} [Field k] (X : AffineEquivariantDMStack k 1)
    (z : equivariantChowTotalModule X) :
    LocalizedEquivariantChow.tmul X 1 z = 0 ↔
      ∃ r : ℕ,
        ((equivariantOpCap X (equivariantChowCoefficientMap X
          (equivariantChowCharacterGenerator (r := 1) (Finsupp.single ⟨0⟩ 1)))) ^ r)
          z = 0 := by
  classical
  let : Module (EquivariantChowCoefficients.{u} 1) (equivariantChowTotalModule X) :=
    Module.compHom (equivariantChowTotalModule X : Type _)
      ((equivariantOpCap X).comp (equivariantChowCoefficientMap X)).toRingHom
  let g : EquivariantChowCoefficients.{u} 1 :=
    equivariantChowCharacterGenerator (r := 1) (Finsupp.single ⟨0⟩ 1)
  let gop : Module.End ℚ (equivariantChowTotalModule X : Type _) :=
    equivariantOpCap X (equivariantChowCoefficientMap X g)
  have htmul :
      LocalizedEquivariantChow.tmul X
          (1 : Localization (equivariantChowDenominators.{u} 1)) z = 0 ↔
        ∃ s : equivariantChowDenominators.{u} 1,
          (s : EquivariantChowCoefficients.{u} 1) • z = 0 := by
    exact localizedEquivariantChow_tmul_one_eq_zero_iff_general X z
  have hchar : ∀ (χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1)))),
      χ ≠ 0 →
      ∃ (q : ℚ), q ≠ 0 ∧ equivariantChowCharacterGenerator χ = q • g := by
    intro χ hχ
    let χf : ULift.{u} (Fin 1) →₀ ℤ := Multiplicative.toAdd (Additive.toMul χ)
    let k : ℤ := χf ⟨0⟩
    let eχ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1))) :=
      Finsupp.single ⟨0⟩ 1
    let e0 : ULift.{u} (Fin 1) →₀ ℤ := Finsupp.single ⟨0⟩ 1
    have hχeq : χ = (k : ℤ) • eχ := by
      apply Additive.ext
      apply Multiplicative.ext
      change χf = k • e0
      apply Finsupp.ext
      intro i
      rcases i with ⟨j⟩
      have hj : j = (0 : Fin 1) := Subsingleton.elim j 0
      subst hj
      simp only [e0, Finsupp.single_eq_same, Finsupp.smul_apply, smul_eq_mul, mul_one]
      rfl
    have hk : k ≠ 0 := by
      intro hk0
      apply hχ
      rw [hχeq, hk0]
      exact zero_smul ℤ eχ
    have hchar_eq : equivariantChowCharacterGenerator χ = (k : ℚ) • g := by
      let Mχ := ℚ ⊗[ℤ] Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1)))
      calc
        equivariantChowCharacterGenerator χ
            = SymmetricAlgebra.ι ℚ Mχ ((1 : ℚ) ⊗ₜ[ℤ] χ) :=
              equivariantChowCharacterGenerator_eq χ
        _ = SymmetricAlgebra.ι ℚ Mχ ((1 : ℚ) ⊗ₜ[ℤ] ((k : ℤ) • eχ)) := by
              rw [hχeq]
        _ = SymmetricAlgebra.ι ℚ Mχ ((k : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] eχ)) := by
              congr 1
              rw [TensorProduct.tmul_smul]
              exact (Int.cast_smul_eq_zsmul (R := ℚ) k _).symm
        _ = (k : ℚ) • SymmetricAlgebra.ι ℚ Mχ ((1 : ℚ) ⊗ₜ[ℤ] eχ) := by
              rw [map_smul]
        _ = (k : ℚ) • g := by
              congr 1
    refine ⟨(k : ℚ), ?_, hchar_eq⟩
    intro hkq
    exact hk (by exact_mod_cast hkq)
  have hmem : ∀ s : equivariantChowDenominators.{u} 1,
      ∃ (n : ℕ) (q : ℚ), q ≠ 0 ∧
        (s : EquivariantChowCoefficients.{u} 1) =
          algebraMap ℚ (EquivariantChowCoefficients.{u} 1) q * g ^ n := by
    intro s
    have hs : (s : EquivariantChowCoefficients.{u} 1) ∈
        Submonoid.closure {x : EquivariantChowCoefficients.{u} 1 |
          ∃ χ : Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1))),
            χ ≠ 0 ∧ x = equivariantChowCharacterGenerator χ} := by
      rw [← equivariantChowDenominators_eq]
      exact s.2
    refine Submonoid.closure_induction (motive := fun x _ =>
      ∃ (n : ℕ) (q : ℚ), q ≠ 0 ∧
        x = algebraMap ℚ (EquivariantChowCoefficients.{u} 1) q * g ^ n) ?_ ?_ ?_ hs
    · intro x hx
      obtain ⟨χ, hχ, rfl⟩ := hx
      obtain ⟨q, hq, hqx⟩ := hchar χ hχ
      refine ⟨1, q, hq, ?_⟩
      rw [hqx, pow_one]
      exact Algebra.smul_def q g
    · refine ⟨0, 1, one_ne_zero, ?_⟩
      simp
    · intro x y _ _ hxP hyP
      obtain ⟨n, q, hq, hxeq⟩ := hxP
      obtain ⟨m, r, hr, hyeq⟩ := hyP
      refine ⟨n + m, q * r, mul_ne_zero hq hr, ?_⟩
      rw [hxeq, hyeq, map_mul, pow_add]
      ring
  have hact : ∀ (a : EquivariantChowCoefficients.{u} 1) (n : ℕ) (q : ℚ), q ≠ 0 →
      a = algebraMap ℚ (EquivariantChowCoefficients.{u} 1) q * g ^ n →
      (a • z = 0 ↔ (gop ^ n) z = 0) := by
    intro a n q hq heq
    have hsmul : a • z = q • ((gop ^ n) z) := by
      have h1 : a • z =
          equivariantOpCap X (equivariantChowCoefficientMap X a) z := rfl
      rw [h1, heq]
      have hcoeff : equivariantChowCoefficientMap X
          (algebraMap ℚ (EquivariantChowCoefficients.{u} 1) q * g ^ n) =
          algebraMap ℚ (equivariantOperationalChowRing X) q *
            (equivariantChowCoefficientMap X g) ^ n := by
        rw [map_mul, map_pow, AlgHom.commutes]
      have hcap : equivariantOpCap X
          (algebraMap ℚ (equivariantOperationalChowRing X) q *
            (equivariantChowCoefficientMap X g) ^ n) =
          (algebraMap ℚ (Module.End ℚ (equivariantChowTotalModule X : Type _)) q) *
            gop ^ n := by
        rw [map_mul, map_pow, AlgHom.commutes]
      rw [hcoeff, hcap, mul_apply_eq_comp, Module.algebraMap_end_apply]
    rw [hsmul]
    constructor
    · intro h
      have h' : (q⁻¹ * q) • ((gop ^ n) z) = 0 := by
        rw [← smul_smul, h, smul_zero]
      rw [inv_mul_cancel₀ hq, one_smul] at h'
      exact h'
    · intro h
      rw [h, smul_zero]
  rw [htmul]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨n, q, hq, heq⟩ := hmem s
    refine ⟨n, ?_⟩
    have h := (hact (s : EquivariantChowCoefficients.{u} 1) n q hq heq).mp hs
    simpa only [gop, g] using h
  · rintro ⟨n, hn⟩
    have hgen_ne : (Finsupp.single (⟨0⟩ : ULift.{u} (Fin 1)) (1 : ℤ) :
        Additive (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin 1)))) ≠ 0 := by
      intro h
      have h' : (Finsupp.single (⟨0⟩ : ULift.{u} (Fin 1)) (1 : ℤ) :
          ULift.{u} (Fin 1) →₀ ℤ) = 0 := h
      rw [Finsupp.single_eq_zero] at h'
      exact one_ne_zero h'
    have hgS : g ∈ equivariantChowDenominators.{u} 1 := by
      apply Submonoid.mem_closure_of_mem
      refine ⟨Finsupp.single ⟨0⟩ 1, hgen_ne, ?_⟩
      rfl
    refine ⟨⟨g ^ n, pow_mem hgS n⟩, ?_⟩
    have heq : (g ^ n : EquivariantChowCoefficients.{u} 1) =
        algebraMap ℚ (EquivariantChowCoefficients.{u} 1) 1 * g ^ n := by simp
    have h := (hact (g ^ n) n 1 one_ne_zero heq).mpr (by simpa only [gop, g] using hn)
    exact h

end HodgeAtoms.Stack
