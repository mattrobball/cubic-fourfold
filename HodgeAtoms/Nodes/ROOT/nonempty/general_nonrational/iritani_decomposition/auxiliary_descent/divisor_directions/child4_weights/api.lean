module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj DirectSum TensorProduct BigOperators Classical

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

set_option cleanup.letToHave false in
/-- The character and weight components of `divisorChild4Weights` are, for
`ξ ∈ H_T²(W)`, the restriction to `Q_W` of the full lattice character
`masterNumericalCharacter` (read in lattice coordinates) and that full
character at `(0, 0, -1, 1)` divided by the ramification index. -/
theorem divisorChild4Weights_chi_w
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X.over,I]
    ∀ ξ : Ξ,
      (divisorChild4Weights X I r hr hcodim g gKir).2.1 ξ =
        ((masterNumericalCharacter W[X.over,I] ξ
            (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
            (MasterCurveCoordinate.finAddEquiv _).symm.toAddMonoidHom)).comp
          (equivariantCurveLattice ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g).2.1.1.subtype ∧
      (divisorChild4Weights X I r hr hcodim g gKir).2.2 ξ =
        ((masterNumericalCharacter W[X.over,I] ξ
            (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
            (MasterCurveCoordinate.finAddEquiv _).symm.toAddMonoidHom))
          (0, ![0, -1, 1]) /
          (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℂ) := by
  intro _Ξ ξ
  exact ⟨rfl, rfl⟩

set_option cleanup.letToHave false in
/-- The full-character component of `divisorChild4Weights` at `ξ` is the
Kronecker character `masterNumericalCharacter` read in lattice coordinates. -/
theorem divisorChild4Weights_fst
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Ξ : Type :=
      letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
      letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
      letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul W[X.over,I]
      borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) 2
    letI : ModObj (Grp.X Ttor) W[X.over,I] := gKir.action
    letI : MulAction (𝟙_ (Over Base) ⟶ Grp.X Ttor) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over Base))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X.over,I]
    ∀ ξ : Ξ,
      (divisorChild4Weights X I r hr hcodim g gKir).1 ξ =
        (masterNumericalCharacter W[X.over,I] ξ
            (masterNumericalPairingKernel X.over I r hr hcodim gKir ξ)).comp
          ((masterCurveCoordinates X.over I r hr hcodim gKir).symm.toAddMonoidHom.comp
            (MasterCurveCoordinate.finAddEquiv _).symm.toAddMonoidHom) := by
  intro _Ξ ξ
  exact rfl

end HodgeAtoms
