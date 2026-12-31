module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complexOpenRestriction
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

@[expose] public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TopologicalSpace

namespace HodgeAtoms

/-- Restricting a `(2, 0)` form to the top open does not change its pointwise values. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.closed_type_form_is_holomorphic.top_restriction"]
theorem closedTypeTopRestriction
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin 2 → ℂ) Y] [IsManifold 𝓘(ℂ, Fin 2 → ℂ) ω Y]
    (om : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin 2 → ℂ) Y).typeForms
        (F := ℂ) 2 0)
    (y : (⊤ : Opens Y)) (v : Fin 2 → (Fin 2 → ℂ)) :
    (HodgeAtoms.openRestrictionTypePQ (E := Fin 2 → ℂ) Y (⊤ : Opens Y) 2 0 om).1.1 y v =
      om.1.1 y.1 v := by
  let formsY := smoothKForms (E := Fin 2 → ℂ) Y
  let η := LinearEquiv.ofEq _ _ (congrFun formsY.property.2.2.2.1.2 (2 + 0)) om.1
  have hr := (restrictionToOpen 𝓘(ℝ, Fin 2 → ℂ)).property.1 Y ⊤ (2 + 0) η y
  rw [openRestrictionTypePQ.eq_def]
  exact (DFunLike.congr_fun hr v).trans
    (congrArg (om.1.1 y.1) (funext fun i =>
      TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, Fin 2 → ℂ)) y (v i)))

end HodgeAtoms
