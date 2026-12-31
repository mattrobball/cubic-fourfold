module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus_support

/-!
# The total transform of the centre of a normalized blow-up is not everything
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- A normalized blow-up of `I` has a point whose image does not lie in the support of `I`. -/
theorem IsNormalizedBlowUp.exists_notMem_support {X X' : Scheme.{u}} [IsIntegral X] [IsIntegral X']
    {I : X.IdealSheafData} {f : X' ⟶ X} (hf : IsNormalizedBlowUp I f) :
    ∃ x : X', f x ∉ I.support := by
  obtain ⟨x₀⟩ : Nonempty X' := inferInstance
  obtain ⟨U, hU, hx₀, -⟩ := exists_isAffineOpen_mem_and_subset (x := f x₀) (U := ⊤) trivial
  have htop : ⊤ ≤ U.ι ⁻¹ᵁ U := by rw [Scheme.Opens.ι_preimage_self]
  obtain ⟨m, hm, -, hx⟩ := hf.exists_mem_generatorLocus_of_isOpenImmersion ⟨U, hU⟩ U.ι
    U.ι_image_top htop (((I.ideal ⟨U, hU⟩).map (U.ι.appLE U ⊤ htop).hom : Ideal _) : Set _)
    (Ideal.span_eq _).symm x₀ hx₀
  obtain ⟨O, -, hO⟩ := hf.exists_isAffineOpen_generatorLocus ⟨U, hU⟩ hm
  have hle : O ≤ f ⁻¹ᵁ U := fun y hy =>
    ((mem_generatorLocus_iff I f ⟨U, hU⟩ m y).1 (hO.subset hy)).1
  have h1 := hf.appLE_ne_zero ⟨U, hU⟩ hm hO.subset ⟨x₀, hO.symm.subset hx⟩ hle
  have h2 : X'.basicOpen (f.appLE U O hle m) ≠ ⊥ := fun h => h1 ((basicOpen_eq_bot_iff _).1 h)
  obtain ⟨y, hy⟩ := (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 h2
  have h3 : y ∈ O ⊓ f ⁻¹ᵁ X.basicOpen m := by
    rw [← Scheme.basicOpen_appLE]
    exact hy
  exact ⟨y, (mem_basicOpen_iff_notMem_support I f ⟨U, hU⟩ hm (hO.subset h3.1)).1 h3.2⟩

end HodgeAtoms
