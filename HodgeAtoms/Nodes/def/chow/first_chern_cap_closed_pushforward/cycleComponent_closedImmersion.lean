module

public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Reduced closures along a closed immersion

For a closed immersion `i : W ⟶ X` and a point `w` of `W`, the reduced closed subscheme on the
closure of `w` is the pullback of the reduced closed subscheme on the closure of `i(w)`.
-/

public section

open AlgebraicGeometry CategoryTheory Set TopologicalSpace Topology

universe u

namespace HodgeAtoms.Chow

/-- Along a closed immersion `i : W ⟶ X`, the kernel of the closed immersion of the reduced
closure of `w` followed by `i` is the kernel of the reduced closure of `i(w)`. -/
theorem cycleComponentι_comp_ker_eq {W X : Scheme.{u}} (i : W ⟶ X) [IsClosedImmersion i]
    (w : W) :
    (cycleComponentι W w ≫ i).ker = (cycleComponentι X (i w)).ker := by
  have hembed : IsClosedEmbedding (⇑i) := IsClosedImmersion.isClosedEmbedding i
  have himage : i '' closure ({w} : Set W) = closure ({i w} : Set X) := by
    have hpre := hembed.toIsEmbedding.closure_eq_preimage_closure_image ({w} : Set W)
    rw [image_singleton] at hpre
    have hrange : closure ({i w} : Set X) ⊆ range i := by
      rw [← hembed.isClosed_range.closure_eq]
      exact closure_mono (singleton_subset_iff.mpr ⟨w, rfl⟩)
    rw [hpre, image_preimage_eq_inter_range, inter_eq_left.mpr hrange]
  have hkerW : (cycleComponentι W w).ker =
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({w} : Set W)) := by
    unfold cycleComponentι
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hkerX : (cycleComponentι X (i w)).ker =
      Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({i w} : Set X)) := by
    unfold cycleComponentι
    exact Scheme.IdealSheafData.ker_subschemeι _
  rw [Scheme.Hom.ker_comp, hkerW, hkerX, Scheme.IdealSheafData.map_vanishingIdeal]
  refine congrArg Scheme.IdealSheafData.vanishingIdeal ?_
  apply Closeds.ext
  simp only [Closeds.coe_closure]
  rw [himage, closure_closure]

/-- The reduced closure of `w` in `W` is isomorphic to the reduced closure of `i(w)` in `X`,
compatibly with the closed immersions into `X`. -/
theorem exists_cycleComponent_iso_of_isClosedImmersion {W X : Scheme.{u}} (i : W ⟶ X)
    [IsClosedImmersion i] (w : W) :
    ∃ φ : cycleComponent W w ≅ cycleComponent X (i w),
      φ.hom ≫ cycleComponentι X (i w) = cycleComponentι W w ≫ i := by
  have hker : (cycleComponentι X (i w)).ker = (cycleComponentι W w ≫ i).ker :=
    (cycleComponentι_comp_ker_eq i w).symm
  let φ : cycleComponent W w ⟶ cycleComponent X (i w) :=
    IsClosedImmersion.lift (cycleComponentι X (i w)) (cycleComponentι W w ≫ i) hker.le
  have hfac : φ ≫ cycleComponentι X (i w) = cycleComponentι W w ≫ i :=
    IsClosedImmersion.lift_fac _ _ _
  have : IsClosedImmersion (cycleComponentι W w ≫ i) := inferInstance
  have : IsIso φ :=
    IsClosedImmersion.isIso_of_ker_eq (cycleComponentι W w ≫ i) (cycleComponentι X (i w)) φ
      hfac (cycleComponentι_comp_ker_eq i w)
  exact ⟨asIso φ, hfac⟩

end HodgeAtoms.Chow
