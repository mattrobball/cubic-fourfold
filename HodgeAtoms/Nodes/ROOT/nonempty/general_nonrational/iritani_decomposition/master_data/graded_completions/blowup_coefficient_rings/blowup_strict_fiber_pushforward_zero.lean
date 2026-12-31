module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_point_factor_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Hironaka.Scheme.BlowUp.Glue.BlowUp
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Scheme.SpecOver
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.Nagata

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The strict fiber lies over a point of `X`, so its numerical class pushes to zero there. -/
@[blueprint "blowup_strict_fiber_pushforward_zero"]
theorem blowupStrictFiberPushforwardZero
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (z : S[K] ⟶ I.subscheme)
    (f : (Pline[S[K]]).left ⟶ C[X,I].blowUp)
    (h₁ : f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left =
        ProjectiveSpace.toBase (Fin 2) S[K] ≫ z ≫ I.subschemeι) :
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
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pushPhi :=
      properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
        (v := w) (w := XP1.hom) C[X,I].blowUpπ rfl
    let pushPr1 :=
      properNumericalCurvePushforward (V := XP1.left) (W := X.left)
        (v := XP1.hom) (w := X.hom) (fst X Pline[S[K]]).left
        (Over.w (fst X Pline[S[K]]))
    pushPr1 (pushPhi δ) = 0 := by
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
  letI hnX : AlgebraicGeometry.IsNoetherian (Pline[S[K]]).left := hn
  let δ := numericalCurveClassOfMap w f
  let XP1 : Over S[K] := X ⊗ Pline[S[K]]
  let pushPhi :=
    properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
      (v := w) (w := XP1.hom) C[X,I].blowUpπ rfl
  let pushPr1 :=
    properNumericalCurvePushforward (V := XP1.left) (W := X.left)
      (v := XP1.hom) (w := X.hom) (fst X Pline[S[K]]).left
      (Over.w (fst X Pline[S[K]]))
  let q := C[X,I].blowUpπ ≫ (fst X Pline[S[K]]).left
  have hbaseq : q ≫ X.hom = w := by
    rfl
  have hcompose :
      pushPr1 (pushPhi δ) =
      properNumericalCurvePushforward q hbaseq δ := by
    exact properNumericalCurvePushforward_comp_apply
      (f := C[X,I].blowUpπ) (hfw := rfl)
      (g := (fst X Pline[S[K]]).left)
      (hgu := Over.w (fst X Pline[S[K]])) δ
  have hzero : properNumericalCurvePushforward q hbaseq δ = 0 := by
    exact properNumericalCurvePushforward_pointFactorZero
      (v := w) (w := X.hom) (g := q) hbaseq (f := f)
      (z := z ≫ I.subschemeι) (by simpa [q, Category.assoc] using h₁)
  change pushPr1 (pushPhi δ) = 0
  exact hcompose.trans hzero

end HodgeAtoms.BlowupCoefficientRings
