module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.projected_differential_laws.degree_vanishing
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A smooth form of type `(r, s)` on a complex manifold whose complex dimension is exceeded
by `r` or `s` is zero: pointwise, the type-`(r, s)` piece of the `r + s`-forms on a complex
vector space of dimension `k` is zero when `r > k` or `s > k`. -/
@[blueprint "smooth_form_excess_type_zero"]
theorem smooth_form_excess_type_zero
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (r s : ℕ) (h : Module.finrank ℂ E < r ∨ Module.finrank ℂ E < s)
    (η : TauCeti.SmoothForm 𝓘(ℝ, E) Y ℂ (r + s))
    (hT : η ∈ (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms r s) :
    η = 0 := by
  have htype := (TauCeti.SmoothAlmostComplexStructure.mem_typeForms _ r s η).1 hT
  refine Subtype.ext (funext fun x => ?_)
  have hx := htype.apply x
  rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hx
  have hmem :=
    (HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace E r s (η.val x)).1 hx
  have hpoint :=
    HodgeAtoms.pointwiseTypePieces_eq_bot_of_excess_degree E (Module.finrank ℂ E) r s rfl h
  rw [hpoint] at hmem
  have hzero : (η.val x).toAlternatingMap = 0 := (Submodule.mem_bot ℂ).mp hmem
  exact ContinuousAlternatingMap.toAlternatingMap_injective (by simpa using hzero)

end HodgeAtoms
