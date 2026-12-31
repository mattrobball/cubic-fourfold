module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.centerUnitRingInverse

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- The underlying class of the ZPos normal-factor central unit is `λ + c z`. -/
theorem seidelNormalFactorZPosUnit_val
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
    (seidelNormalFactorZPosUnit X I r hr hcodim g c).1.1 = masterNormalFactorZPos X I c := by
  letI : MulAction ℂˣ (ComplexPoint Z[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Z[X,I])
  rw [seidelNormalFactorZPosUnit_def]
  exact congrArg Subtype.val (IsUnit.unit_spec _)

/-- The underlying class of the Xt normal-factor central unit is `-D + λ + c z`. -/
theorem seidelNormalFactorXtUnit_val
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)] (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (c : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
    (seidelNormalFactorXtUnit X I r hr hcodim g c).1.1 = masterNormalFactorXt X I g c := by
  letI : MulAction ℂˣ (ComplexPoint Bl[X,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X,I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Bl[X,I])
  rw [seidelNormalFactorXtUnit_def]
  exact congrArg Subtype.val (IsUnit.unit_spec _)

/-- Underlying values multiply for central units. -/
theorem seidelCenterUnit_mul_val {R : Type} [CommRing R]
    (u v : (Subring.center R)ˣ) :
    (u * v).val.val = u.val.val * v.val.val := by
  rw [Units.val_mul]
  rfl

/-- The `Ring.inverse` of a product of values of two central units is the product of the
underlying values of their inverses. -/
theorem seidelCenterUnit_ringInverse_mul {R : Type} [CommRing R]
    (u v : (Subring.center R)ˣ) :
    Ring.inverse (u.val.val * v.val.val) = u.inv.val * v.inv.val := by
  rw [← seidelCenterUnit_mul_val u v, seidelCenterUnit_ringInverse_val (u * v)]
  have h : (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
    rw [mul_inv_rev]
    exact mul_comm v⁻¹ u⁻¹
  change ((u * v)⁻¹ : (Subring.center R)ˣ).val.val =
    ((u⁻¹ * v⁻¹ : (Subring.center R)ˣ)).val.val
  rw [h]

end HodgeAtoms

end

