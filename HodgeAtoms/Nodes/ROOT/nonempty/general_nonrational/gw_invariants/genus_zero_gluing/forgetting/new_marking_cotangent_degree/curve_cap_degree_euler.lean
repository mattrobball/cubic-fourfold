module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.finsum_cohomology_eq_euler_char_below
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardClosedSubscheme
import StacksFrontier.AlgebraicGeometry.Curves.Models.StableModel.TwistDescent
import TauCeti.AlgebraicGeometry.Chow.TopDimension

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms.Stack

/-- On a proper complex curve, including reducible curves, the degree of the first
Chern cap on the fundamental cycle is the Euler degree of the line bundle. -/
@[blueprint "HodgeAtoms.Stack.curveCapDegreeEuler"]
theorem curveCapDegreeEuler (X : Scheme.{0}) [IsLocallyNoetherian X]
    [X.Over (Spec (.of ℂ))] [IsProper (X ↘ Spec (.of ℂ))]
    (hd : topologicalKrullDim X = 1) (L : InvertibleSheaf X) :
    (properDegreeOfZeroCycles ℂ X).1
      (ChowGroup.chernCap ℂ L.obj (n := 0) (cycleClass (closedSubschemeCycle (𝟙 X) 1))) =
        L.eulerDegree ℂ := by
  classical
  let f := X ↘ Spec (.of ℂ)
  let C := Stacks.Chow.fieldChowSituation ℂ
  let a := closedSubschemeCycle (𝟙 X) 1
  let b := Stacks.Chow.cycleAssociatedToClosedSubscheme C f (𝟙 X) 1
  have hd' : topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞) := by simpa using hd
  have hmap : tauCeti_chowEquiv f 1 (cycleClass a) =
      QuotientAddGroup.mk' (Stacks.Chow.rationalEquivalences C f 1) b := by
    rw [tauCeti_chowEquiv_mk]
    refine congrArg _ (Subtype.ext ?_)
    change a.val = b.val
    ext x
    by_cases hx : x ∈ pointsOfDimension X ((1 : ℕ) : ℤ)
    · have hg := ((mem_pointsOfDimension_iff_of_topologicalKrullDim_le hd'.le).mp hx).1
      have hmem : Function.locallyFinsuppWithin.single x (1 : ℤ) ∈
          Stacks.Chow.cyclesOfDimension C f 1 :=
        tauCeti_cycles_eq f 1 ▸ single_mem_cyclesOfDimension hx
      have hk := (Stacks.Chow.mem_cyclesOfDimension_iff_forall_point _ _ _ _).mp hmem x (by simp)
      exact (closedSubschemeCycle_apply_of_generic (𝟙 X) 1 x hg hx).trans
        ((Stacks.Chow.cycleAssociatedToClosedSubscheme_apply C f (𝟙 X) 1 ⟨x, hg⟩ hk).trans
          (Stacks.Chow.componentMultiplicity_eq_length_stalk (𝟙 X) ⟨x, hg⟩)).symm
    · have hb : b.val ∈ cyclesOfDimension X 1 := by rw [tauCeti_cycles_eq f]; exact b.property
      exact (not_ne_iff.mp fun h => hx (mem_cyclesOfDimension_iff.mp a.property h)).trans
        (not_ne_iff.mp fun h => hx (mem_cyclesOfDimension_iff.mp hb h)).symm
  have hinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf
      X.ringCatSheaf.property L.obj := stacks_isInvertible_of_isInvertible L.obj inferInstance
  have hcap := capDegree_tauCeti_chowEquiv (k := ℂ) (X := X) L.obj 1 (cycleClass a)
  erw [hmap] at hcap
  have hi := Stacks.AlgebraicGeometry.intersectionNumber_eq_chowDegree_iteratedFirstChernCap
    ℂ f (𝟙 X) 1 hd' (fun _ => L.obj)
  have hi' := Stacks.AlgebraicGeometry.intersectionNumber_one_eq_invertibleCurveDegree
    ℂ f (𝟙 X) hd.le L.obj
  have hdeg := Stacks.AlgebraicGeometry.invertibleCurveDegree_congr (L' := L.obj) ℂ (Category.id_comp f) hd.le
    ((Scheme.Modules.pullbackId X).app L.obj)
  have he := (hi'.trans hdeg).symm.trans (hi.trans hcap)
  refine Eq.trans ?_ (Eq.trans he.symm ?_)
  · rw [ChernOperators.chernCapPow_succ_apply, ChernOperators.chernCapPow_zero_apply]
    rfl
  · unfold Stacks.AlgebraicGeometry.invertibleCurveDegree
    rw [InvertibleSheaf.eulerDegree_def, InvertibleSheaf.trivial_obj]
    exact congrArg₂ (· - ·)
      (BlowupCoefficientRings.finsum_cohomologyOverField_eq_eulerCharBelow (k := ℂ) hd.le L.obj)
      ((BlowupCoefficientRings.finsum_cohomologyOverField_eq_eulerCharBelow (k := ℂ) hd.le
          (_root_.SheafOfModules.unit X.ringCatSheaf)).trans
        (Scheme.Modules.eulerCharBelow_congr ℂ
          (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf).symm 2))

end HodgeAtoms.Stack
