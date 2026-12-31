module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_projective_line_is_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pullback_euler_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
import Hironaka.AnalyticSpace.KSpace
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.LinearAlgebra.TensorPower.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.RingTheory.Nagata

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The strict transform of `{z} × ℙ¹` meets the exceptional divisor of `Z × {0}` once. -/
@[blueprint "blowup_strict_fiber_exceptional_degree"]
theorem blowupStrictFiberExceptionalDegree
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (z : S[K] ⟶ I.subscheme)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι)
    (h₂ : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left = 𝟙 _) :
    let hpr1 : IsProper (fst X Pline[S[K]]).left := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper (X ⊗ Pline[S[K]]).hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let hphi : IsProper C[X,I].blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian (X ⊗ Pline[S[K]]).hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom
    let hw : IsProper w := inferInstance
    let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    let δ := numericalCurveClassOfMap w f
    degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual δ = 1 := by
  intro hpr1 hXP1 hphi w hw hn δ
  letI : IsProper w := hw
  letI : (C[X,I].blowUp).Over S[K] := ⟨w⟩
  letI : IsProper (C[X,I].blowUp ↘ S[K]) := by
    change IsProper w
    exact hw
  letI : (Pline[S[K]].left).Over S[K] := ⟨ProjectiveSpace.toBase (Fin 2) S[K]⟩
  letI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
  letI : (Pline[S[K]]).left.IsCurveOver K := blowupStrictFiberProjectiveLineIsCurve
  have h₂' : f ≫ (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left) = 𝟙 _ := by
    simpa [Category.assoc] using h₂
  have hbase : f ≫ (C[X,I].blowUp ↘ S[K]) = (Pline[S[K]].left ↘ S[K]) := by
    change f ≫ (C[X,I].blowUpπ ≫ (X ⊗ Pline[S[K]]).hom) = _
    rw [← Over.w (snd X Pline[S[K]])]
    calc
      f ≫ (C[X,I].blowUpπ ≫ ((snd X Pline[S[K]]).left ≫
          (Pline[S[K]].left ↘ S[K]))) =
          (f ≫ (C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left)) ≫
            (Pline[S[K]].left ↘ S[K]) := by simp [Category.assoc]
      _ = (𝟙 _) ≫ (Pline[S[K]].left ↘ S[K]) := by rw [h₂']
      _ = (Pline[S[K]].left ↘ S[K]) := by simp
  have hpair := HodgeAtoms.BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing
    (k := K) f hbase g.deformationCartier.toInvertibleSheaf.dual
  have hEuler := blowupStrictFiberPullbackEulerDegree X I model g z f h₁ h₂
  change HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
      (C[X,I].blowUp ↘ S[K]) g.deformationCartier.toInvertibleSheaf.dual
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle f) = 1
  rw [hpair, hEuler]

end HodgeAtoms.BlowupCoefficientRings
