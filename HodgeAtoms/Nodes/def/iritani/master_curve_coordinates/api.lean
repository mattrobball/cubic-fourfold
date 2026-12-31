module

import all HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates
public import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinate_equiv
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter
import all HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates_public.masterCocharacter

public noncomputable section

namespace HodgeAtoms

universe u

/-- The master curve coordinates in the lattice convention with three indexed integers. -/
def MasterCurveCoordinate.finAddEquiv (N1 : Type u) [AddCommGroup N1] :
    MasterCurveCoordinate N1 ≃+ N1 × (Fin 3 → ℤ) :=
  (prodAddEquiv N1).trans <| AddEquiv.prodCongr (AddEquiv.refl N1) <|
    (AddEquiv.prodCongr (AddEquiv.refl ℤ) (LinearEquiv.finTwoArrow ℤ ℤ).symm.toAddEquiv).trans
      (Fin.consLinearEquiv ℤ (fun _ : Fin 3 => ℤ)).toAddEquiv

/-- The lattice comparison sends a master curve coordinate to its fields in order. -/
@[simp] theorem MasterCurveCoordinate.finAddEquiv_apply {N1 : Type u} [AddCommGroup N1]
    (β : MasterCurveCoordinate N1) :
    finAddEquiv N1 β = (β.curveDegree, ![β.infinityDegree, β.exceptionalDegree, β.cocharacter]) := by
  rw [finAddEquiv, AddEquiv.trans_apply, prodAddEquiv_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The inverse lattice comparison reads the numerical degree and entries zero through two. -/
@[simp] theorem MasterCurveCoordinate.finAddEquiv_symm_apply {N1 : Type u} [AddCommGroup N1]
    (v : N1 × (Fin 3 → ℤ)) :
    (finAddEquiv N1).symm v = .mk v.1 (v.2 0) (v.2 1) (v.2 2) := by
  apply (finAddEquiv N1).injective
  rw [AddEquiv.apply_symm_apply, finAddEquiv_apply]
  refine Prod.ext rfl (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The zero master curve coordinate has zero in each field. -/
theorem MasterCurveCoordinate.zero_eq_mk {N1 : Type u} [AddCommGroup N1] :
    (0 : MasterCurveCoordinate N1) = .mk 0 0 0 0 := by
  apply (prodAddEquiv N1).injective
  rw [map_zero, prodAddEquiv_apply]
  simp only [Prod.zero_eq_mk]

/-- The cocharacter of a coordinate formed from four fields is its last field. -/
theorem masterCocharacter_mk {N1 : Type u} (d : N1) (x y m : ℤ) :
    masterCocharacter (MasterCurveCoordinate.mk d x y m) = m := by
  rfl

/-- The cocharacter adds componentwise. -/
theorem masterCocharacter_add {N1 : Type u} [AddCommGroup N1] (a b : MasterCurveCoordinate N1) :
    masterCocharacter (a + b) = masterCocharacter a + masterCocharacter b := by
  have h := (MasterCurveCoordinate.prodAddEquiv N1).map_add a b
  simp only [MasterCurveCoordinate.prodAddEquiv_apply] at h
  exact congrArg (fun p : N1 × ℤ × ℤ × ℤ => p.2.2.2) h

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Comparison with the product-coordinate isomorphism used to construct the named coordinates. -/
theorem masterCurveCoordinates_prod
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    MasterCurveCoordinate.prodAddEquiv _ ∘ masterCurveCoordinates X I r hr hcodim g =
      ⇑(Classical.choose (master_curve_coordinate_equiv X I r hr hcodim g)) := by
  funext β
  exact AddEquiv.apply_symm_apply _ _

end HodgeAtoms
