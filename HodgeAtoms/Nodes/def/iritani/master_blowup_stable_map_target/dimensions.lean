module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.product_projective_line_smooth_projective
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import Hironaka.Scheme.BlowUpSequence.RestrictDivisors

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- Precomposing with an isomorphism keeps the relative dimension of a smooth morphism. -/
private theorem smoothOfRelativeDimension_iso_comp {A B C : Scheme.{0}} (e : A ⟶ B) [IsIso e]
    (f : B ⟶ C) (d : ℕ) [SmoothOfRelativeDimension d f] : SmoothOfRelativeDimension d (e ≫ f) := by
  have h := smoothOfRelativeDimension_comp 0 d e f
  rwa [zero_add] at h

/-- The dimensions of the master blowup `W`, of the blowup `X̃` and of the center `Z`:
`dim W = dim X + 1`, `dim X̃ = dim X` and `dim Z + r = dim X`. -/
@[blueprint "master_blowup_dimensions"]
theorem masterBlowup_dimensions (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    letI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := (masterBlowupStableMapTarget X I).1
    TopologicalSpace.dim (W[X.over,I]).left = TopologicalSpace.dim X.scheme + 1 ∧
      TopologicalSpace.dim (smoothCenterBlowupVariety X I r hr hcodim).scheme =
        TopologicalSpace.dim X.scheme ∧
      TopologicalSpace.dim (masterCenterNormalData X I r hr hcodim).1.scheme + r =
        TopologicalSpace.dim X.scheme := by
  letI : AlgebraicGeometry.IsIntegral (W[X.over,I]).left := (masterBlowupStableMapTarget X I).1
  haveI : Smooth (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.1
  let n := TopologicalSpace.dim X.over.left
  haveI hX : SmoothOfRelativeDimension n X.over.hom := SmoothOfRelativeDimension.of_isIntegral X.over.hom
  refine ⟨?_, ?_, ?_⟩
  · let Y : Over S := X.over ⊗ Pline
    haveI : SmoothOfRelativeDimension 1 (Pline).hom := projective_space_smooth_relative_dimension 1
    haveI : SmoothOfRelativeDimension 1 (pullback.fst X.over.hom (Pline).hom) := inferInstance
    haveI hY : SmoothOfRelativeDimension (1 + n) Y.hom := by
      change SmoothOfRelativeDimension (1 + n) (pullback.fst X.over.hom (Pline).hom ≫ X.over.hom)
      exact smoothOfRelativeDimension_comp 1 n (pullback.fst X.over.hom (Pline).hom) X.over.hom
    have hcentre : (masterBlowupCentreSubschemeIso X.over I).hom ≫
        (C[X.over,I]).subschemeι ≫ Y.hom = I.subschemeι ≫ X.over.hom := by
      rw [← (Over.w (fst X.over Pline))]
      simpa only [Category.assoc] using congrArg (fun f => f ≫ X.over.hom)
        (masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst X.over I)
    haveI : Smooth ((C[X.over,I]).subschemeι ≫ Y.hom) := by
      rw [← (Iso.inv_comp_eq _).mpr hcentre.symm]
      infer_instance
    have hW := smoothOfRelativeDimension_blowUpπ_comp_of_smooth Y.hom (1 + n) C[X.over,I]
    haveI : SmoothOfRelativeDimension (1 + n) (W[X.over,I]).hom := by
      rw [masterBlowup_hom, masterBlowupBlowdown_left, Category.assoc]
      exact smoothOfRelativeDimension_iso_comp _ ((C[X.over,I]).blowUpπ ≫ Y.hom) (1 + n)
    exact (SmoothOfRelativeDimension.dim_eq (W[X.over,I]).hom (1 + n)).trans (add_comm 1 n)
  · let Y := smoothCenterBlowupVariety X I r hr hcodim
    haveI : AlgebraicGeometry.IsIntegral I.blowUp := Y.isIntegral
    haveI : SmoothOfRelativeDimension n (I.blowUpπ ≫ X.over.hom) :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom n I
    haveI : Smooth (I.blowUpπ ≫ X.over.hom) := SmoothOfRelativeDimension.smooth n _
    exact SmoothOfRelativeDimension.dim_eq (I.blowUpπ ≫ X.over.hom) n
  · obtain ⟨Z, eZ, d, hd, hXd, -⟩ := masterCenterNormalData X I r hr hcodim
    haveI := hd
    haveI : SmoothOfRelativeDimension d Z.over.hom := by
      rw [← Over.w eZ.hom]
      exact smoothOfRelativeDimension_iso_comp eZ.hom.left _ d
    have h1 : TopologicalSpace.dim Z.scheme = d := SmoothOfRelativeDimension.dim_eq Z.over.hom d
    have h2 : TopologicalSpace.dim X.scheme = d + r := by
      have h := (TauCeti.isPureDimensional_iff_topologicalKrullDim_eq (X := X.over.left)).mp hXd
      change ((topologicalKrullDim X.over.left).unbotD 0).toNat = d + r
      rw [h]
      rfl
    change TopologicalSpace.dim Z.scheme + r = _
    rw [h1, h2]

end HodgeAtoms
