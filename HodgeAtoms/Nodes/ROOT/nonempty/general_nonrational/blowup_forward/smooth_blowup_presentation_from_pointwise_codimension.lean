module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.smooth_center_uniform_codimension_dimensions
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause_public.smoothCenterBlowupVariety_over
import Mathlib.Algebra.Order.PUnit
public import Mathlib.CategoryTheory.Groupoid.Discrete

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Smooth projective models of a connected center and its blowup admit the
uniform dimensions, codimension and isomorphisms over the ground field used
in the quantum blowup comparison. -/
@[blueprint "smooth_blowup_presentation_from_pointwise_codimension"]
theorem smoothBlowupPresentation_of_pointwiseCodimension
    (Y Z B : SmoothProjectiveComplexVariety)
    [ConnectedSpace Y.scheme] [ConnectedSpace Z.scheme]
    (I : Y.scheme.IdealSheafData)
    (hpoint : ∀ z : I.subscheme, ∃ m r : ℕ, 2 ≤ r ∧
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (eZ : Z.scheme ≅ I.subscheme)
    (heZ : eZ.hom ≫ I.subschemeι ≫ Y.structureMap = Z.structureMap)
    (eB : B.scheme ≅ I.blowUp)
    (heB : eB.hom ≫ I.blowUpπ ≫ Y.structureMap = B.structureMap) :
    ∃ (hI : IsIntegral I.subscheme) (hS : Smooth (I.subschemeι ≫ Y.over.hom))
      (n r : ℕ) (hr : 2 ≤ r)
      (hc : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
        ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
      r ≤ n ∧ SmoothOfRelativeDimension n Y.over.hom ∧
      SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.over.hom) ∧
      SmoothOfRelativeDimension (n - r) Z.over.hom ∧
      Nonempty (Z.over ≅ Over.mk (I.subschemeι ≫ Y.over.hom)) ∧
      Nonempty (B.over ≅ (@smoothCenterBlowupVariety Y I hI hS r hr hc).over) := by
  have : ConnectedSpace I.subscheme :=
    (Scheme.homeoOfIso eZ).surjective.connectedSpace (Scheme.homeoOfIso eZ).continuous
  have hI : IsIntegral I.subscheme := isIntegral_of_isOpenImmersion eZ.inv
  have hS : Smooth (I.subschemeι ≫ Y.over.hom) := by
    have h : eZ.inv ≫ Z.structureMap = I.subschemeι ≫ Y.structureMap := by
      rw [← heZ, Iso.inv_hom_id_assoc]
    change Smooth (I.subschemeι ≫ Y.structureMap)
    rw [← h]
    infer_instance
  have : ConnectedSpace Y.over.left := ‹ConnectedSpace Y.scheme›
  obtain ⟨n, r, hr, hrn, hY, hC, hc⟩ :=
    smoothCenter_uniformCodimension_dimensions Y.over I 2 hpoint
  have hZ : SmoothOfRelativeDimension (n - r) Z.over.hom := by
    have : SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ Y.structureMap) := hC
    change SmoothOfRelativeDimension (n - r) Z.structureMap
    rw [← heZ]
    simpa only [Nat.zero_add] using
      (smoothOfRelativeDimension_comp (f := eZ.hom) (n := 0) (m := n - r) (I.subschemeι ≫ Y.structureMap))
  refine ⟨hI, hS, n, r, hr, hc, hrn, hY, hC, hZ, ⟨Over.isoMk eZ heZ⟩, ?_⟩
  rw [smoothCenterBlowupVariety_over]
  exact ⟨Over.isoMk eB heB⟩

end HodgeAtoms

