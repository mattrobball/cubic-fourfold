module
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import all HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation

public section
namespace HodgeAtoms

/-- Weight in the original lexicographic label coordinates. -/
theorem bulkWeightOfFinset_formula {J : Type} [LinearOrder J] (degree : J → ℕ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) (u : ↥U) :
    bulkWeightOfFinset degree U u =
      2 - (degree (ofLex u.1).1 : ℤ) - 2 * ((ofLex (ofLex u.1).2).1 : ℤ) := by
  rw [bulkWeightOfFinset_apply]
  rfl

end HodgeAtoms
