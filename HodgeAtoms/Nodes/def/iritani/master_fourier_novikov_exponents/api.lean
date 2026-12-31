module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The second component of the center Novikov exponent in `masterFourierNovikovExponents`
is the numerical degree pairing of the curve class `d` against the determinant of the
rank-`r` normal bundle `N_{Z/X}`. -/
theorem masterFourierNovikovExponents_center_snd
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses (masterCenterNormalData X I r hr codimension).1.structureMap) :
    ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).2 =
      degreeOnNumericalQuotient (masterCenterNormalData X I r hr codimension).1.over.hom
        ((FiniteLocallyFreeSheaf.determinant
          (masterCenterNormalData X I r hr codimension).1.scheme r).obj
          (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1)
        d.val := by
  rfl

/-- Unfolding formula for the blowup component of `masterFourierNovikovExponents`. -/
theorem masterFourierNovikovExponents_blowup_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr codimension).structureMap) :
    letI : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π _
    letI : IsProper (Bl[X.over,I]).hom := inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
    let push : _ →+ _ := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.over.hom = (Bl[X.over,I]).hom)
    let exceptional := degreeOnNumericalQuotient (Bl[X.over,I]).hom g.ordinaryCartier.toInvertibleSheaf.dual
    (masterFourierNovikovExponents X I r hr codimension g).2.1 d =
      (push d.val, ![0, -exceptional d.val, exceptional d.val]) := by
  rfl

/-- The first component of the master Fourier Novikov exponents is the class itself
with zero auxiliary coordinates. -/
theorem masterFourierNovikovExponents_fst_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses X.structureMap) :
    (masterFourierNovikovExponents X I r hr codimension g).1 d =
      (d.val, (0 : Fin 3 → ℤ)) := by
  rfl

/-- The center Novikov exponent is additive in the curve class. -/
theorem masterFourierNovikovExponents_center_add
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d d' : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr codimension).1.structureMap) :
    (masterFourierNovikovExponents X I r hr codimension g).2.2 (d + d') =
      (masterFourierNovikovExponents X I r hr codimension g).2.2 d +
        (masterFourierNovikovExponents X I r hr codimension g).2.2 d' := by
  let data := masterCenterNormalData X I r hr codimension
  let Z := data.1
  let incl : Z.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
  have : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
  have commutes : incl ≫ X.structureMap = Z.structureMap := by
    rw [Category.assoc]
    exact Over.w data.2.1.hom
  show (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward incl commutes (d + d')).val, (0 : Fin 3 → ℤ)),
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj
          data.2.2.2.2.2.2.1) (d + d').val) =
    (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward incl commutes d).val, (0 : Fin 3 → ℤ)),
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj
          data.2.2.2.2.2.2.1) d.val) +
    (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward incl commutes d').val, (0 : Fin 3 → ℤ)),
      degreeOnNumericalQuotient Z.over.hom
        ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj
          data.2.2.2.2.2.2.1) d'.val)
  rw [map_add]
  have hval : (d + d').val = d.val + d'.val := rfl
  rw [hval, map_add]
  rfl

/-- The first component of the center Novikov exponent at `d` is the pushforward of `d`
along the inclusion of the center into `X`, at zero shift. -/
theorem masterFourierNovikovExponents_center_fst_apply
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses
      (masterCenterNormalData X I r hr codimension).1.structureMap) :
    let data := masterCenterNormalData X I r hr codimension
    let incl : data.1.scheme ⟶ X.scheme := data.2.1.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion incl := by dsimp only [incl]; infer_instance
    let commutes : incl ≫ X.structureMap = data.1.structureMap := by
      rw [Category.assoc]
      exact Over.w data.2.1.hom
    ((masterFourierNovikovExponents X I r hr codimension g).2.2 d).1 =
      (((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numericalInclusionPushforward incl commutes d).val),
        (0 : Fin 3 → ℤ)) := by
  rfl

/-- Unfolding formula for the source component of `masterFourierNovikovExponents`:
the exponent of `d` is `(d, 0)`. -/
theorem masterFourierNovikovExponents_fst
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (d : effectiveNumericalCurveClasses X.structureMap) :
    (masterFourierNovikovExponents X I r hr codimension g).1 d =
      (d.val, (0 : Fin 3 → ℤ)) := by
  rfl

end HodgeAtoms
