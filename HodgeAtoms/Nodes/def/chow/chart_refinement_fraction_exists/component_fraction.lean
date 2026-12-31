module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a preimmersion `i : C ⟶ V` from an integral scheme and a point `w` of `C` over `z`, every
element of the function field of `C` is a fraction of images of elements of the stalk of `V`
at `z`. -/
@[blueprint "chart_refinement_component_fraction"]
theorem chartRefinementComponentFraction {C V : Scheme.{u}} [IsIntegral C]
    (i : C ⟶ V) [IsPreimmersion i] (z : V) (w : C) (h : i w = z) (v : C.functionField) :
    ∃ a b : V.presheaf.stalk z,
      let φ := ((algebraMap (C.presheaf.stalk w) C.functionField).comp (i.stalkMap w).hom)
      φ (h.symm ▸ b) ≠ 0 ∧ v * φ (h.symm ▸ b) = φ (h.symm ▸ a) := by
  subst h
  obtain ⟨n, d, hd, rfl⟩ := IsFractionRing.div_surjective (A := C.presheaf.stalk w) v
  obtain ⟨a, rfl⟩ := i.stalkMap_surjective w n
  obtain ⟨b, rfl⟩ := i.stalkMap_surjective w d
  have hb : algebraMap (C.presheaf.stalk w) C.functionField ((i.stalkMap w).hom b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  exact ⟨a, b, hb, div_mul_cancel₀ _ hb⟩

end HodgeAtoms.Stack
