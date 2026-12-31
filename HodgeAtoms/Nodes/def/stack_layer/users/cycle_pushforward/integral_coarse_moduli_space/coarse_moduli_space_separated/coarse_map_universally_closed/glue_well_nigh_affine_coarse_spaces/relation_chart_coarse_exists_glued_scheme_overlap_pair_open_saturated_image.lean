module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The image of a saturated open subset under a surjective integral morphism of schemes is
open: an integral morphism is closed, hence a quotient map, and the preimage of the image is
the saturated open subset itself. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturated_image"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturatedImage
    {X Y : Scheme.{u}} {f : X ⟶ Y} (hf : IsIntegralHom f) (hsurj : Surjective f)
    {W : Set X.carrier} (hW : IsOpen W)
    (hsat : ∀ x y : X.carrier, f.base y = f.base x →
      (y ∈ W ↔ x ∈ W)) :
    IsOpen (f.base '' W) := by
  haveI := hf
  haveI : UniversallyClosed f := inferInstance
  have hclosed : IsClosedMap f.base := f.isClosedMap
  have hquot : Topology.IsQuotientMap f.base :=
    IsClosedMap.isQuotientMap hclosed f.continuous hsurj.surj
  have hpre : f.base ⁻¹' (f.base '' W) = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hyW, hyx⟩ := hx
      exact (hsat x y hyx).mp hyW
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hclosedCompl : IsClosed (f.base '' W)ᶜ :=
    ((Topology.isQuotientMap_iff_isClosed.mp hquot).2 _).mpr (by
      rw [Set.preimage_compl, hpre]
      exact hW.isClosed_compl)
  simpa using hclosedCompl.isOpen_compl

end HodgeAtoms.Stack
