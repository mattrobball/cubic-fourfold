module
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_curve_classification.rigidity

public section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Two points of a base changed family over the same test point agree
if their common image lies on a section of the original family. -/
theorem bigJFixed_slot_lift {U V X Y : Scheme.{0}} {π : X ⟶ U} {f : V ⟶ U}
    {p : Y ⟶ V} {a : Y ⟶ X} (sq : IsPullback a p π f)
    {s : U ⟶ X} (hs : s ≫ π = 𝟙 U) {x y : Y} (hp : p x = p y)
    (ha : a x = a y) (hx : a x ∈ Set.range s) : x = y := by
  let t := sq.lift (f ≫ s) (𝟙 V) (by rw [Category.assoc,hs,Category.comp_id,Category.id_comp])
  have ht : t ≫ p = 𝟙 V := sq.lift_snd _ _ _
  have pb := isPullback_section sq hs ht (sq.lift_fst _ _ _)
  obtain ⟨v,rfl⟩ := mem_range_of_isPullback pb x hx
  obtain ⟨w,rfl⟩ := mem_range_of_isPullback pb y (ha ▸ hx)
  change (t ≫ p) v = (t ≫ p) w at hp
  rw [ht] at hp
  exact congrArg t hp
end HodgeAtoms
