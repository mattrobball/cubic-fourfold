module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.standard_complex_orientation_sign

public section

open CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Unfolding equation for `puncturedOneToComplexPair`. -/
theorem puncturedOneToComplexPair_def :
    puncturedOneToComplexPair ℂ =
      (TopPair.ofSubsetHom
        (TopCat.ofHom ⟨fun v : Fin 1 → ℂ => v 0, by fun_prop⟩)
        (fun v hv h => hv (by ext i; fin_cases i; exact h)) :
        puncturedPair ℂ 1 ⟶ TopPair.ofSubset ({0}ᶜ : Set (TopCat.of ℂ))) := by
  rfl

end HodgeAtoms
