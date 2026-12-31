module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Derivation
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra

@[expose] public section

namespace HodgeAtoms.ESeries

open TauCeti


/-- The product of the finite-degree Novikov series is the Cauchy product, and
`a ↦ (d ↦ character d * a d)` is a degree-zero `ℂ`-linear derivation of them. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation"]
theorem character_derivation {M : Type*} [AddCommMonoid M]
    (degree : M →+ ℤ) (energy : M →+ ℝ)
    (character : M →+ ℂ) :
    (∀ (a b : finiteDegreeSubalgebra (R := ℂ) degree energy) (f : M),
      (a * b).1.coeff f =
        ∑ᶠ p ∈ {p : M × M | p.1 + p.2 = f}, a.1.coeff p.1 * b.1.coeff p.2) ∧
    ∃ D : Derivation ℂ (finiteDegreeSubalgebra (R := ℂ) degree energy)
        (finiteDegreeSubalgebra (R := ℂ) degree energy),
      (∀ (a : finiteDegreeSubalgebra (R := ℂ) degree energy) (d : M),
        (D a).1.coeff d = character d * a.1.coeff d) ∧
      (∀ (w : ℤ) (a : finiteDegreeSubalgebra (R := ℂ) degree energy),
        (∀ d, a.1.coeff d ≠ 0 → degree d = w) →
          ∀ d, (D a).1.coeff d ≠ 0 → degree d = w) := by
  classical
  let D' := NovikovSeries.degreeDerivation (N := energy) character
  have hDmem (a : NovikovSeries ℂ M energy)
      (ha : a ∈ finiteDegreeSubalgebra (R := ℂ) degree energy) :
      D' a ∈ finiteDegreeSubalgebra (R := ℂ) degree energy := by
    have ha' : (degree '' a.support).Finite := ha
    refine ha'.subset (Set.image_mono fun d hd => ?_)
    have hd' : character d * a.coeff d ≠ 0 := by
      rw [← NovikovSeries.coeff_degreeDerivation character a d]
      exact NovikovSeries.mem_support.mp hd
    exact NovikovSeries.mem_support.mpr (right_ne_zero_of_mul hd')
  have hcauchy (a b : NovikovSeries ℂ M energy) (f : M) :
      (a * b).coeff f =
        ∑ᶠ p ∈ {p : M × M | p.1 + p.2 = f}, a.coeff p.1 * b.coeff p.2 := by
    have hsub : Function.support (Set.indicator {p : M × M | p.1 + p.2 = f}
        fun p => a.coeff p.1 * b.coeff p.2) ⊆
        ↑(NovikovSeries.finite_setOf_add_eq a b f).toFinset := by
      intro p hp
      have hp' : p.1 + p.2 = f ∧ a.coeff p.1 * b.coeff p.2 ≠ 0 := by
        by_cases hpT : p.1 + p.2 = f
        · exact ⟨hpT, by simpa [Set.indicator_apply, hpT] using Function.mem_support.mp hp⟩
        · exact (Function.mem_support.mp hp (by simp [hpT])).elim
      obtain ⟨hsum, hne⟩ := hp'
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      exact ⟨hsum, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    rw [NovikovSeries.coeff_mul, finsum_mem_def, finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Set.Finite.mem_toFinset] at hp
    simp [hp.1]
  let D₀ : finiteDegreeSubalgebra (R := ℂ) degree energy →ₗ[ℂ]
      finiteDegreeSubalgebra (R := ℂ) degree energy :=
    { toFun := fun a => ⟨D' a.1, hDmem a.1 a.2⟩
      map_add' := fun a b => Subtype.ext (map_add D' a.1 b.1)
      map_smul' := fun r a => Subtype.ext (D'.map_smul r a.1) }
  have hleib : ∀ a b : finiteDegreeSubalgebra (R := ℂ) degree energy,
      D₀ (a * b) = a • D₀ b + b • D₀ a := by
    intro a b
    apply Subtype.ext
    change D' (a.1 * b.1) = a.1 * D' b.1 + b.1 * D' a.1
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  let D : Derivation ℂ (finiteDegreeSubalgebra (R := ℂ) degree energy)
      (finiteDegreeSubalgebra (R := ℂ) degree energy) :=
    { toLinearMap := D₀
      map_one_eq_zero' := Subtype.ext D'.map_one_eq_zero
      leibniz' := hleib }
  have hD (a : finiteDegreeSubalgebra (R := ℂ) degree energy) (d : M) :
      (D a).1.coeff d = character d * a.1.coeff d :=
    NovikovSeries.coeff_degreeDerivation character a.1 d
  refine ⟨fun a b f => hcauchy a.1 b.1 f, D, hD, ?_⟩
  intro w a ha d hd
  refine ha d fun h0 => hd ?_
  rw [hD, h0, mul_zero]

end HodgeAtoms.ESeries
