module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_flat_equations

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped TensorProduct
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- A character of the curve lattice is determined by its values at the coordinates of the equivariant curve
classes. -/
theorem masterCharacter_ext (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let curves := borelGeneratedCurveSubgroup W[X.over,I]
    let K := equivariantDivisorPairingKernel F curves
    let pack (v : MasterCurveCoordinate N₁[X.over]) : N₁[X.over] × (Fin 3 → ℤ) :=
      MasterCurveCoordinate.finAddEquiv _ v
    ∀ χ χ' : N₁[X.over] × (Fin 3 → ℤ) →+ ℂ,
      (∀ β : curves, χ (pack (masterCurveCoordinates X.over I r hr codimension g
          (QuotientAddGroup.mk' K β))) =
        χ' (pack (masterCurveCoordinates X.over I r hr codimension g (QuotientAddGroup.mk' K β)))) →
      χ = χ' := by
  intro F curves K pack χ χ' h
  refine AddMonoidHom.ext fun l => ?_
  obtain ⟨β, hβ⟩ := QuotientAddGroup.mk'_surjective K
    ((masterCurveCoordinates X.over I r hr codimension g).symm ((MasterCurveCoordinate.finAddEquiv _).symm l))
  have h1 := h β
  rw [hβ, AddEquiv.apply_symm_apply] at h1
  have h2 : pack ((MasterCurveCoordinate.finAddEquiv _).symm l) = l := AddEquiv.apply_symm_apply _ l
  rwa [h2] at h1

end HodgeAtoms
