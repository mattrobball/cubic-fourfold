module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_character
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.laurent_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_localization_formula.common_isogeny

public section
open CategoryTheory TauCeti HodgeAtoms.Stack
namespace HodgeAtoms
set_option quotPrecheck false
local notation "T" => SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "χ₁" => Finsupp.single (ULift.up (0 : Fin 1)) (1 : ℤ)
local notation "ch" => SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- Simultaneous character normalization for the components in one matching.
The family can be empty. Pullback to the common cover preserves the Laurent
value of every weight, even for different choices of stabilizing isogenies. -/
theorem bigJFixed_common_character {ι : Type} [Fintype ι]
    (ρ : ι → (T ⟶ T)) (hρ : ∀ i, GroupScheme.IsIsogeny (ρ i))
    (c : ι → (Λ →+* Laur)) (χ : ι → Wt)
    (hχ : ∀ i, ρ i ≫ ch χ₁ = ch (χ i)) :
    let w := fun a : Wt => algebraMap (EquivariantChowCoefficients.{0} 1) Λ
      (equivariantChowCharacterGenerator (r := 1) a)
    (∀ i, c i (w (χ i)) = LaurentPolynomial.T 1) →
    ∃ (b : T ⟶ T) (_ : GroupScheme.IsIsogeny b) (e : Λ →+* Laur) (η : Wt),
      b ≫ ch χ₁ = ch η ∧ η ≠ 0 ∧ e (w η) = LaurentPolynomial.T 1 ∧
      ∀ i, ∃ σ : T ⟶ T, GroupScheme.IsIsogeny σ ∧ σ ≫ ρ i = b ∧ σ ≫ ch (χ i) = ch η ∧
        ∀ a a' : Wt, σ ≫ ch a = ch a' → c i (w a) = e (w a') := by
  intro w hc
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  obtain ⟨b,hb,refinement⟩ := hT.exists_common_isogeny (U := fun _ : ι => T) (fun _ => hT) ρ hρ
  obtain ⟨e,η,hη,he⟩ := bigJFixed_laurent_coeff b hb
  have hne : χ₁ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨b,hb,e,η,hη,bigJFixed_isogeny_nonzero b hb hne hη,he,?_⟩
  intro i
  obtain ⟨σ,hσ,hs⟩ := refinement i
  have ht : σ ≫ ch (χ i) = ch η := by rw [← hχ i, ← Category.assoc, hs, hη]
  exact ⟨σ,hσ,hs,ht,bigJFixed_relabel_character σ hσ (c i) e (χ i) η ht (hc i) he⟩

end HodgeAtoms
