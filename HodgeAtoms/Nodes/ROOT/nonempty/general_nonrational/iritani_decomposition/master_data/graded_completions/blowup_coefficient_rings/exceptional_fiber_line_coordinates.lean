module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.exceptional_fiber_infinity_degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.degeneration_infinity_divisor_effective_cartier
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe v

set_option quotPrecheck false

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- A projective line in the degeneration blowup lying over a point `(z, 0)` of `Z × {0}`,
with degree `-1` against the dual of the exceptional ideal sheaf, has numerical curve
coordinates `(0, ![0, 1, 0])`. -/
@[blueprint "exceptional_fiber_line_coordinates"]
theorem exceptionalFiberLineCoordinates
    {K : Type} [Field K] (R : Type v) [Semiring R]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (z : S[K] ⟶ I.subscheme)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (hX : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι)
    (hzero : f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S[K]]).left =
      ProjectiveSpace.toBase (Fin 2) S[K] ≫
        (scalingActionEndpoint (B := S[K]) (0 : Fin 2)).left)
    (hD :
      let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
        Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
      letI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
      let XP1 : Over S[K] := X ⊗ Pline[S[K]]
      let pr1 := (fst X Pline[S[K]]).left
      let hpr1 : IsProper pr1 := by
        change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
        infer_instance
      let hXP1 : IsProper XP1.hom := by
        rw [← Over.w (fst X Pline[S[K]])]
        infer_instance
      let hphi : IsProper C[X,I].blowUpπ := by
        let _ := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
        exact Scheme.IdealSheafData.blowUp.isProper_π _
      let w := C[X,I].blowUpπ ≫ XP1.hom
      let hw : IsProper w := inferInstance
      letI : IsProper w := hw
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        w g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) = -1) :
    let hn : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left :=
      Scheme.Hom.isNoetherian_of_field (ProjectiveSpace.toBase (Fin 2) S[K])
    letI : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let hphi : IsProper C[X,I].blowUpπ := by
      let _ := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := C[X,I].blowUpπ ≫ XP1.hom
    let hw : IsProper w := inferInstance
    letI : IsProper w := hw
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials
      (K := K) R X I r hr hcodim model g).2.1
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
        w f) = (0, ![0, 1, 0]) := by
  intro hn XP1 pr1 hpr1 hXP1 hphi w hw
  haveI := hn
  haveI := hw
  have hD' :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        w g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) = -1 := hD
  have hInf :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        w (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model
          g).toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) = 0 :=
    exceptionalFiberInfinityDegreeZero X I model g f hzero
  have hNeg :
      -HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
        w g.deformationCartier.toInvertibleSheaf.dual
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) = 1 := by
    simp [hD']
  have hPush0 :
      (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
        (V := XP1.left) (W := X.left) (v := XP1.hom) (w := X.hom) pr1
        (Over.w (fst X Pline[S[K]])))
        ((HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (V := C[X,I].blowUp) (W := XP1.left) (v := w) (w := XP1.hom)
          C[X,I].blowUpπ rfl)
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
            w f)) = 0 :=
    blowupStrictFiberPushforwardZero X I z f hX
  have hFormula :
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials
        (K := K) R X I r hr hcodim model g).2.1
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f) =
      (((HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (V := XP1.left) (W := X.left) (v := XP1.hom) (w := X.hom) pr1
          (Over.w (fst X Pline[S[K]]))).comp
        (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (V := C[X,I].blowUp) (W := XP1.left) (v := w) (w := XP1.hom)
          C[X,I].blowUpπ rfl))
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f),
      ![HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
          w (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model
            g).toInvertibleSheaf.dual
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
            w f),
        -HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.degreeOnNumericalQuotient
          w g.deformationCartier.toInvertibleSheaf.dual
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
            w f),
        0]) :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.coordinatesAndCurveMonomials_apply
      R X I r hr hcodim model g
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
        w f)
  have hPush :
      (((HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (V := XP1.left) (W := X.left) (v := XP1.hom) (w := X.hom) pr1
          (Over.w (fst X Pline[S[K]]))).comp
        (HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward
          (V := C[X,I].blowUp) (W := XP1.left) (v := w) (w := XP1.hom)
          C[X,I].blowUpπ rfl))
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
          w f)) = 0 := by
    simpa using hPush0
  rw [hFormula, hPush, hInf, hNeg]

end HodgeAtoms.BlowupCoefficientRings
