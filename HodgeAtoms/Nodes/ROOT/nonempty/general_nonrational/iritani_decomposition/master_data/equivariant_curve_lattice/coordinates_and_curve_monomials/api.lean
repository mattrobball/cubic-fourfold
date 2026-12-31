module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (degreeOnNumericalQuotient)

universe v

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The curve coordinate map sends a numerical class to its pushforward to `X`, its infinity
degree, the negative of its exceptional degree, and zero. -/
theorem coordinatesAndCurveMonomials_apply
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
    (g : degenerationGeometry X I model) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    ∀ δ : NW,
      (coordinatesAndCurveMonomials (K := K) R X I r hr hcodim model g).2.1 δ =
        ((properNumericalCurvePushforward (V := XP1.left) (W := X.left)
            (v := XP1.hom) (w := X.hom) pr1 (Over.w (fst X Pline[S[K]]))).comp
          (properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
            (v := w) (w := XP1.hom) phiHat rfl) δ,
        ![degreeOnNumericalQuotient w
            (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model
              g).toInvertibleSheaf.dual δ,
          -degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual δ,
          0]) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW δ
  rfl

/-- The blowup curve coordinate homomorphism sends a numerical class to its pushforward to
`X`, its infinity degree, the negative of its exceptional degree, and zero. -/
theorem blowupCurveCoordinateHomomorphism_apply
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
    (g : degenerationGeometry X I model) :
    let XP1 : Over S[K] := X ⊗ Pline[S[K]]
    let pr1 := (fst X Pline[S[K]]).left
    let hpr1 : IsProper pr1 := by
      change IsProper (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
      infer_instance
    let hXP1 : IsProper XP1.hom := by
      rw [← Over.w (fst X Pline[S[K]])]
      infer_instance
    let phiHat := C[X,I].blowUpπ
    let hphiHat : IsProper phiHat := by
      let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    let w := phiHat ≫ XP1.hom
    let hw : IsProper w := inferInstance
    let NX := oneCycleGroup X.left ⧸
      (⨅ L : InvertibleSheaf X.left, (oneCyclePairing X.hom L).ker)
    let NW := oneCycleGroup (C[X,I].blowUp) ⧸
      (⨅ L : InvertibleSheaf (C[X,I].blowUp), (oneCyclePairing w L).ker)
    ∀ δ : NW,
      (blowupCurveCoordinateHomomorphism (K := K) R X I r hr hcodim model g).1 δ =
        ((properNumericalCurvePushforward (V := XP1.left) (W := X.left)
            (v := XP1.hom) (w := X.hom) pr1 (Over.w (fst X Pline[S[K]]))).comp
          (properNumericalCurvePushforward (V := C[X,I].blowUp) (W := XP1.left)
            (v := w) (w := XP1.hom) phiHat rfl) δ,
        ![degreeOnNumericalQuotient w
            (HodgeAtoms.degenerationInfinityDivisorEffectiveCartier X I model
              g).toInvertibleSheaf.dual δ,
          -degreeOnNumericalQuotient w g.deformationCartier.toInvertibleSheaf.dual δ,
          0]) := by
  intro XP1 pr1 hpr1 hXP1 phiHat hphiHat w hw NX NW δ
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
