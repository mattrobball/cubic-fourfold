module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_line_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class.projective_line_holomorphic_automorphisms_preserve_complex_fundamental_class.projective_line_connected
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.RationalPoint.IdealSheaf
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)

/-- A line in the exceptional divisor of the master blow-up on which the ideal bundle of the
divisor has degree one. -/
theorem exists_exceptionalLine_eulerDegree_one (X : Over Base) [IsIntegral X.left]
    [Smooth X.hom] [IsProjective X.hom] (I : X.left.IdealSheafData) [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : (Pline).left.Over Base := ⟨(Pline).hom⟩
    ∃ f : Pline ⟶ Over.mk ((masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom),
      ((InvertibleSheaf.pullback f.left).obj
        g.deformationCartier.toInvertibleSheaf).eulerDegree ℂ = 1 := by
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  let C := masterBlowupCentre X I
  let w := C.blowUpπ ≫ (X ⊗ Pline).hom
  have : IsProjective w := (masterBlowup_exists_ample X I).1
  have : IsProper w := IsProjective.isProper
  obtain ⟨z, f, -, -, -, -, hsnd, hdeg⟩ :=
    BlowupCoefficientRings.exceptionalFiberLineGeometry (K := ℂ) X I r (by omega) hcodim
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hf : f ≫ w = (Pline).hom := by
    have hM : (snd X Pline).left ≫ (Pline).hom = (X ⊗ Pline).hom := Over.w (snd X Pline)
    have h0 : (scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫ (Pline).hom = 𝟙 Base :=
      Over.w (scalingActionEndpoint (B := Base) (0 : Fin 2))
    calc f ≫ w = (f ≫ C.blowUpπ ≫ (snd X Pline).left) ≫ (Pline).hom := by
          simp only [w, ← hM, Category.assoc]
      _ = (Pline).hom ≫ (scalingActionEndpoint (B := Base) (0 : Fin 2)).left ≫
            (Pline).hom := by rw [hsnd, Category.assoc]; rfl
      _ = (Pline).hom := by rw [h0]; exact Category.comp_id _
  refine ⟨Over.homMk f hf, ?_⟩
  change ((InvertibleSheaf.pullback f).obj
    g.deformationCartier.toInvertibleSheaf).eulerDegree ℂ = 1
  let : C.blowUp.Over Base := ⟨w⟩
  have : (Pline).left.IsCurveOver ℂ :=
    BlowupCoefficientRings.blowupStrictFiberProjectiveLineIsCurve (K := ℂ)
  have : IsNoetherian (Pline).left :=
    Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) Base)
  have : IsProper (C.blowUp ↘ Base) := inferInstanceAs (IsProper w)
  have hPair := BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := ℂ)
    (C := (Pline).left) (Y := C.blowUp) f hf g.deformationCartier.toInvertibleSheaf.dual
  rw [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk,
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient_mk]
    at hdeg
  have h := hPair.symm.trans hdeg
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ Base) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Pline).hom)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk,
    ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
    LineBundleClass.eulerDegree_inv_of_isIntegral, LineBundleClass.pullback_mk,
    LineBundleClass.eulerDegree_mk] at h
  omega

/-- The ideal bundle of the point at infinity of the projective line has degree minus one. -/
theorem endpointIdeal_eulerDegree
    (hInf : (scalingActionEndpoint (B := Base) 1).left.ker.IsEffectiveCartier) :
    letI : (Pline).left.Over Base := ⟨(Pline).hom⟩
    ((InvertibleSheaf.pullback (𝟙 (Pline).left)).obj
      hInf.toInvertibleSheaf).eulerDegree ℂ = -1 := by
  let : (Pline).left.Over Base := ⟨(Pline).hom⟩
  have : SmoothOfRelativeDimension 1 (Pline).hom := by
    simpa using projective_space_smooth_relative_dimension 1
  have : IsProjective (Pline).hom := ⟨⟨{
    ambientDimension := 1
    immersion := 𝟙 (Pline).left
    immersion_toBase := Category.id_comp _ }⟩⟩
  have : IsProper (Pline).hom := IsProjective.isProper
  have : IsProper ((Pline).left ↘ Base) := inferInstanceAs (IsProper (Pline).hom)
  have : SmoothOfRelativeDimension 1 ((Pline).left ↘ Base) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (Pline).hom)
  have : ConnectedSpace (Pline).left := projective_line_connected
  have h := Scheme.Hom.eulerDegree_ker_of_smooth (k := ℂ) (X := (Pline).left)
    (scalingActionEndpoint (B := Base) 1).left (Over.w (scalingActionEndpoint (B := Base) 1))
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.pullback_mk]
  change LineBundleClass.eulerDegree ℂ
    (LineBundleClass.pullback (𝟙 (Pline).left) (LineBundleClass.mk hInf.toInvertibleSheaf)) = -1
  rw [LineBundleClass.pullback_id]
  exact (LineBundleClass.eulerDegree_mk ℂ _).trans h

end HodgeAtoms
