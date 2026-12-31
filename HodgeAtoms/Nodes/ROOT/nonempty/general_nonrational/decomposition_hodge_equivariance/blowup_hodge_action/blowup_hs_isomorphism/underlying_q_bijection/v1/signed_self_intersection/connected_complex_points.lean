module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
import Hironaka.Scheme.FiniteType

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The blow-up and its exceptional divisor have connected spaces of complex points. -/
@[blueprint "signed_self_intersection_connected_complex_points"]
theorem smoothBlowup_connectedComplexPoints
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX] [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme] [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r) :
    ConnectedSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))) ∧
    ConnectedSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))) := by
  have hXdim : topologicalKrullDim X = (n : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
  have hZdim : topologicalKrullDim I.subscheme = ((n - r : ℕ) : WithBot ℕ∞) :=
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
      (I.subschemeι ≫ fX)
  letI : AlgebraicGeometry.Smooth fX :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth n fX
  let Xsp : AlgebraicGeometry.SmoothProjectiveComplexVariety := ⟨X, fX⟩
  letI : AlgebraicGeometry.SmoothOfRelativeDimension n Xsp.structureMap := by
    change AlgebraicGeometry.SmoothOfRelativeDimension n fX
    infer_instance
  have hXdimSp : topologicalKrullDim Xsp.scheme = (n : WithBot ℕ∞) := by
    change topologicalKrullDim X = (n : WithBot ℕ∞)
    exact hXdim
  have hZX : I ≠ ⊥ := by
    intro hI
    letI : CategoryTheory.IsIso I.subschemeι :=
      (AlgebraicGeometry.Scheme.isIso_subschemeι_iff_eq_bot I).2 hI
    have hdimIso : topologicalKrullDim I.subscheme = topologicalKrullDim X :=
      IsHomeomorph.topologicalKrullDim_eq I.subschemeι I.subschemeι.homeomorph.isHomeomorph
    rw [hZdim, hXdim] at hdimIso
    have hnat : n - r = n := by exact_mod_cast hdimIso
    omega
  have hGeom := HodgeAtoms.exceptionalDivisorSubmanifold Xsp n r hXdimSp I hZdim hr hrn hZX
  rcases hGeom with
    ⟨hBlowUpSmooth, hExceptionalSmooth, hBlowUpProjective, hExceptionalProjective,
      hBlowUpIntegral, hExceptionalIntegral, _⟩
  letI : AlgebraicGeometry.Smooth (Over.mk (I.blowUpπ ≫ fX)).hom := by
    change AlgebraicGeometry.Smooth (I.blowUpπ ≫ fX)
    exact hBlowUpSmooth
  letI : AlgebraicGeometry.Smooth
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := by
    change AlgebraicGeometry.Smooth
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    exact hExceptionalSmooth
  letI : IsProjective (I.blowUpπ ≫ fX) := hBlowUpProjective
  letI : IsProjective (Over.mk (I.blowUpπ ≫ fX)).hom := by
    change IsProjective (I.blowUpπ ≫ fX)
    exact hBlowUpProjective
  letI : AlgebraicGeometry.IsNoetherian (Over.mk (I.blowUpπ ≫ fX)).left :=
    AlgebraicGeometry.isNoetherian_of_isProjective (Over.mk (I.blowUpπ ≫ fX))
  letI : IsProjective
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) := hExceptionalProjective
  letI : IsProjective
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := by
    change IsProjective
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    exact hExceptionalProjective
  letI : AlgebraicGeometry.IsNoetherian
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).left :=
    AlgebraicGeometry.isNoetherian_of_isProjective
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))
  letI : AlgebraicGeometry.IsIntegral (Over.mk (I.blowUpπ ≫ fX)).left := hBlowUpIntegral
  letI : AlgebraicGeometry.IsIntegral
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).left := hExceptionalIntegral
  have hBlowUp : ConnectedSpace (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))) := by
    exact AlgebraicGeometry.ComplexPoint.connectedSpace _
  have hExceptional : ConnectedSpace (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))) := by
    exact AlgebraicGeometry.ComplexPoint.connectedSpace _
  exact ⟨hExceptional, hBlowUp⟩

end HodgeAtoms
