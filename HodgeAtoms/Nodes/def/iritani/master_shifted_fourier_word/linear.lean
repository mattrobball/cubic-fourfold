module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.master_shifted_fourier_word.operator
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The word with offset and shift zero is linear in the family of inputs. -/
theorem masterShiftedFourierWord_zero_linear
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (M : Type) :
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let word : rat → masterOrdinaryCoordinateSubgroup N₁[X.over] → M →
        LocalizedBorelLoopCohomology (ComplexPoint W[X.over,I]) ℂ :=
      masterShiftedFourierWord X I r hr codimension g ω 0 0
    word 0 = 0 ∧ (∀ R R' : rat, word (R + R') = word R + word R') ∧
      ∀ (c : ℂ) (R : rat), word (fun m => c • R m) = c • word R := by
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  intro rat word
  have hword : ∀ (R : rat) (l : masterOrdinaryCoordinateSubgroup N₁[X.over]) (m : M), word R l m =
      (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω (R m)).coeff l :=
    (masterShiftedFourierWord_operator X I r hr codimension g ω M).1
  refine ⟨?_, fun R R' => ?_, fun c R => ?_⟩
  · funext l m
    refine (hword 0 l m).trans ((congrArg (fun s => s.coeff l) (map_zero
      (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω))).trans ?_)
    rfl
  · funext l m
    refine (hword (R + R') l m).trans ((congrArg (fun s => s.coeff l) (map_add
      (intoAmbientLocalizedGiventalSpace X.over I r hr codimension g ω) (R m) (R' m))).trans ?_)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (hword R l m) (hword R' l m)).symm
    rfl
  · funext l m
    refine (hword _ l m).trans (Eq.trans ?_ (congrArg (c • ·) (hword R l m)).symm)
    refine (intoAmbientLocalizedGiventalSpace_coeff X.over I r hr codimension g ω (c • R m) l).trans
      (Eq.trans ?_ (congrArg (c • ·) (intoAmbientLocalizedGiventalSpace_coeff X.over I r hr
        codimension g ω (R m) l)).symm)
    by_cases h : l.val ∈ (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1
    · rw [dite_cond_eq_true (eq_true h), dite_cond_eq_true (eq_true h),
        localizedRationalGiventalToSeries_smul]
      rfl
    · rw [dite_cond_eq_false (eq_false h), dite_cond_eq_false (eq_false h), smul_zero]

end HodgeAtoms
