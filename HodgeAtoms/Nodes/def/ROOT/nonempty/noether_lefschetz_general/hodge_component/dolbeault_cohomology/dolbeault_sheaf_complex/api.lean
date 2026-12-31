module
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public section

open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

theorem HodgeAtoms.dolbeaultSheafComplex_term_presheaf
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] (p q : ℕ) :
    ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X q).obj =
      HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p q := by
  unfold HodgeAtoms.dolbeaultSheafComplex
  rw [CochainComplex.of_X]

/-- The degree-`r` differential of the Dolbeault sheaf complex is the Dolbeault sheaf
differential in degree `r`. -/
theorem HodgeAtoms.dolbeaultSheafComplex_d
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] (p r : ℕ) :
    (HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).d r (r + 1) =
      HodgeAtoms.dolbeaultSheafDifferential (E := E) Y p r := by
  unfold HodgeAtoms.dolbeaultSheafComplex
  exact CochainComplex.of_d
    (fun r => (⟨HodgeAtoms.dolbeaultFormsPresheaf (E := E) Y p r,
      HodgeAtoms.dolbeaultFormsPresheaf_isSheaf (E := E) Y p r⟩ :
        Sheaf (Opens.grothendieckTopology (TopCat.of Y)) (ModuleCat.{u} ℂ)))
    (HodgeAtoms.dolbeaultSheafDifferential (E := E) Y p) r

/-- Restriction of a section of the Dolbeault sheaf complex along an inclusion of opens is
Tau Ceti's pullback of type forms along that inclusion. -/
theorem HodgeAtoms.dolbeaultSheafComplex_map_mpullbackType_inclusion
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] (p q : ℕ) (S T : Opens Y) (h : S ≤ T)
    (ξ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E ↥T).typeForms
      (F := ℂ) p q) :
    ((HodgeAtoms.dolbeaultSheafComplex (E := E) Y p).X q).obj.map (homOfLE h).op ξ =
      TauCeti.SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
        (contMDiff_inclusion (I := 𝓘(ℝ, E)) h)
        (TauCeti.isPseudoholomorphic_ofComplexManifold_inclusion (E := E) h) p q ξ := by
  rfl
