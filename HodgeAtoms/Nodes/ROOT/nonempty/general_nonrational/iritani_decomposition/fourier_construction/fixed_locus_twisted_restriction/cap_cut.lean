module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_sections

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A test thickening of a surviving marking misses the opposite closed piece. -/
theorem bigJFixed_cap_cut {S X Y P : Scheme.{0}} {i : S ⟶ X} {j : S ⟶ Y} {a : X ⟶ P}
    {b : Y ⟶ P} [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion a]
    [IsClosedImmersion b] (h : IsPushout i j a b) (s : S ⟶ X)
    (disj : ∀ x, s x ∉ Set.range i) (T : Scheme.{0}) (z : S ⟶ T) [Surjective z]
    (v : T ⟶ P) (hv : z ≫ v = s ≫ a) : ∃ w : T ⟶ X, w ≫ a = v := by
  apply Stack.exists_lift_of_isPushout h
  intro t
  obtain ⟨x,rfl⟩ := z.surjective t
  rw [← Scheme.Hom.comp_apply, hv, Scheme.Hom.comp_apply, Stack.range_of_isPushout h]
  exact disj x

/-- The lifting property at a surviving mark composes through successive cuts. -/
theorem bigJFixed_cap_cut_comp {S X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) [Mono b]
    (s : S ⟶ X)
    (ha : ∀ (T : Scheme.{0}) (z : S ⟶ T) [Surjective z] (v : T ⟶ Y),
      z ≫ v = s ≫ a → ∃ w : T ⟶ X, w ≫ a = v)
    (hb : ∀ (T : Scheme.{0}) (z : S ⟶ T) [Surjective z] (v : T ⟶ Z),
      z ≫ v = (s ≫ a) ≫ b → ∃ w : T ⟶ Y, w ≫ b = v)
    (T : Scheme.{0}) (z : S ⟶ T) [Surjective z] (v : T ⟶ Z)
    (hv : z ≫ v = s ≫ a ≫ b) : ∃ w : T ⟶ X, w ≫ a ≫ b = v := by
  obtain ⟨u,rfl⟩ := hb T z v (by rw [Category.assoc]; exact hv)
  obtain ⟨w,rfl⟩ := ha T z u ((cancel_mono b).mp (by simpa only [Category.assoc] using hv))
  exact ⟨w, (Category.assoc _ _ _).symm⟩
end HodgeAtoms
