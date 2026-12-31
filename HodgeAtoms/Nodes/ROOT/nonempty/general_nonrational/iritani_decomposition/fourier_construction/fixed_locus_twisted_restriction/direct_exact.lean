module
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness

public section
open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory (SheafOfModules (ringCatSheaf S))]
    [HasDerivedCategory (SheafOfModules (ringCatSheaf R))]
    [(moduleDirectImage φ).Additive]

/-- Derived direct image is triangulated for its canonical shift comparison. -/
theorem bigJFixed_direct_exact :
    letI : (unboundedTotalDirectImage φ).CommShift ℤ := unboundedTotalDirectImageCommShift φ
    (unboundedTotalDirectImage φ).IsTriangulated := by
  obtain ⟨_,_,h⟩ := unboundedTotalDirectImage_isTriangulated φ
  exact h

/-- Transport the shift structure to pullback through the derived adjunction. -/
theorem bigJFixed_left_exact :
    letI : (unboundedTotalDirectImage φ).CommShift ℤ := unboundedTotalDirectImageCommShift φ
    ∃ c : (ringedToposTotalLeftPullback R S φ).CommShift ℤ, letI := c
    (derivedPullbackDirectImageAdjunction R S φ).derivedAdj.CommShift ℤ ∧
      (ringedToposTotalLeftPullback R S φ).IsTriangulated := by
  let : (unboundedTotalDirectImage φ).CommShift ℤ := unboundedTotalDirectImageCommShift φ
  let adj := (derivedPullbackDirectImageAdjunction R S φ).derivedAdj
  let c := adj.leftAdjointCommShift ℤ
  have hc : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
  have ht : (unboundedTotalDirectImage φ).IsTriangulated := bigJFixed_direct_exact φ
  exact ⟨c,hc,adj.isTriangulated_leftAdjoint⟩
end HodgeAtoms.Stack
