module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Charts

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The global charts of any set `G` spanning the centre ideal on an affine open `U` cover the
preimage of `U` in the blow-up. -/
theorem blowUpOf_iSup_opensRange_chart_of_span_eq
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : (affineBlowUpNatTrans I).Equifibered)
    (U : X.affineOpens) (G : Set Γ(X, U.1))
    (hG : Ideal.span G = I.ideal U) :
    ⨆ g : G,
      (blowUpOf.chart I h U ⟨g.1, hG ▸ Ideal.subset_span g.2⟩).opensRange =
      blowUpOf.π I h ⁻¹ᵁ U.1 := by
  have h1 : ∀ g : G,
      (blowUpOf.chart I h U ⟨g.1, hG ▸ Ideal.subset_span g.2⟩).opensRange =
        blowUpOf.ι I h U ''ᵁ
          (affineBlowUp.chart (I.ideal U)
            ⟨g.1, hG ▸ Ideal.subset_span g.2⟩).opensRange :=
    fun g => Scheme.Hom.opensRange_comp _ _
  simp_rw [h1]
  rw [← Scheme.Hom.image_iSup,
    affineBlowUp.iSup_opensRange_chart_of_span_eq (I.ideal U) G hG,
    Scheme.Hom.image_top_eq_opensRange, blowUpOf.opensRange_ι]

/-- Every point of the preimage of an affine open `U` in the blow-up lies in the chart of some
element `g` of a spanning set `G` of the centre ideal on `U`. -/
theorem blowUpOf_exists_mem_opensRange_chart_of_span_eq
    {X : Scheme.{u}} (I : X.IdealSheafData)
    (h : (affineBlowUpNatTrans I).Equifibered)
    (U : X.affineOpens) (G : Set Γ(X, U.1))
    (hG : Ideal.span G = I.ideal U)
    {x : blowUpOf I h}
    (hx : x ∈ blowUpOf.π I h ⁻¹ᵁ U.1) :
    ∃ g : G,
      x ∈ (blowUpOf.chart I h U ⟨g.1, hG ▸ Ideal.subset_span g.2⟩).opensRange := by
  have hmem : x ∈ ⨆ g : G,
      (blowUpOf.chart I h U ⟨g.1, hG ▸ Ideal.subset_span g.2⟩).opensRange := by
    rw [blowUpOf_iSup_opensRange_chart_of_span_eq I h U G hG]
    exact hx
  exact TopologicalSpace.Opens.mem_iSup.mp hmem

end HodgeAtoms
