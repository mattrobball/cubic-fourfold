module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.FunctionField
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import StacksFrontier.AlgebraicGeometry.Groupoids.More.EtaleLocalizationFiniteSubgroupoid.OrbitFiniteness

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Shrinking along a finite morphism by an open of the source: if `h : U_W ⟶ U_V`
is finite and dominant, `U_W` reduced, `U_V` integral, and `ΩW₀` is an open of
`U_W` such that the generic point of `U_V` is not in the image of the complement
of `ΩW₀`, the finite-morphism shrinking lemma gives an open `ΩV` of the target. With
`ΩW` its preimage under `h`, the restricted map `h'` is finite and dominant,
`ΩW ≤ ΩW₀`, both opens are reduced, `ΩV` is integral nonempty, and `ΩV` still
contains the generic point of `U_V`. Dominance follows from the dense-open
restriction lemma. Step of `finite_coarse_shrink_opens`. -/
@[blueprint "finite_open_shrink_preimage"]
theorem finiteOpenShrink_exists {U_W U_V : Scheme.{u}} (h : U_W ⟶ U_V)
    [IsFinite h] [IsDominant h] [AlgebraicGeometry.IsReduced U_W] [AlgebraicGeometry.IsIntegral U_V]
    (ΩW₀ : U_W.Opens)
    (hgen : genericPoint U_V ∉ h.base '' {x | x ∉ ΩW₀}) :
    ∃ (ΩW : U_W.Opens) (ΩV : U_V.Opens) (h' : ΩW.toScheme ⟶ ΩV.toScheme),
      genericPoint U_V ∈ ΩV ∧ ΩW.ι ≫ h = h' ≫ ΩV.ι ∧ ΩW = h ⁻¹ᵁ ΩV ∧
      IsFinite h' ∧ IsDominant h' ∧
      AlgebraicGeometry.IsReduced ΩW.toScheme ∧ AlgebraicGeometry.IsReduced ΩV.toScheme ∧ AlgebraicGeometry.IsIntegral ΩV.toScheme ∧
      Nonempty ΩV.toScheme ∧ ΩW ≤ ΩW₀ := by
  have hfiber (x : U_W) (hx : h x = genericPoint U_V) : x ∈ ΩW₀ := by
    by_contra hx₀
    exact hgen ⟨x, hx₀, hx⟩
  obtain ⟨ΩV, hgenΩV, hle⟩ :=
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_open_neighborhood_preimage_le_of_isFinite h (genericPoint U_V) ΩW₀ hfiber
  let ΩW := h ⁻¹ᵁ ΩV
  have hneV : Nonempty ΩV.toScheme := ⟨⟨genericPoint U_V, hgenΩV⟩⟩
  have hDense : Dense (ΩV : Set U_V) := by
    rw [dense_iff_closure_eq]
    have hgenSub : {genericPoint U_V} ⊆ (ΩV : Set U_V) :=
      Set.singleton_subset_iff.mpr hgenΩV
    rw [← Set.univ_subset_iff, ← genericPoint_closure U_V]
    exact closure_mono hgenSub
  exact ⟨ΩW, ΩV, morphismRestrict h ΩV, hgenΩV, (morphismRestrict_ι h ΩV).symm,
    rfl, inferInstance, (isDominant_morphismRestrict_iff h hDense).mpr inferInstance,
    inferInstance, inferInstance, inferInstance, hneV, hle⟩

end HodgeAtoms.Stack
