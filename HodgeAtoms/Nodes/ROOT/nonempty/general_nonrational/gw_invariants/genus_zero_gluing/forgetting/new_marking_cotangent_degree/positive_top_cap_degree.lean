module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.chern_cap_pow
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing.cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.stable_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.Positivity
import StacksFrontier.AlgebraicGeometry.AmpleBridge.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.SectionPowerThickenings
import TauCeti.AlgebraicGeometry.Chow.DivisorClass

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow HodgeAtoms.Chow.StacksHomotopyBridge

namespace HodgeAtoms.Stack

/-- Top intersection with a suitable line bundle detects multiples of the fundamental class. -/
@[blueprint "HodgeAtoms.Stack.existsPositiveTopCapDegree"]
theorem existsPositiveTopCapDegree (T : Over (Spec (.of ℂ))) (d : ℕ)
    [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left]
    [IsProjective T.hom] [SmoothOfRelativeDimension d T.hom] :
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
    ∃ L : InvertibleSheaf T.left,
      0 < (properDegreeOfZeroCycles ℂ T.left).1 (ChernOperators.chernCapPow ℂ L.obj d 0
        (Eq.mp (congrArg (ChowGroup T.left) (zero_add (d : ℤ)).symm)
          (cycleClass (closedSubschemeCycle (𝟙 T.left) (d : ℤ))))) := by
  classical
  let : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  let : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth d T.hom
  let Y : SmoothProjectiveComplexVariety := { scheme := T.left, structureMap := T.hom }
  obtain ⟨L, hL⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety Y
  refine ⟨L, ?_⟩
  have hs := stacks_isInvertible_of_isInvertible L.obj L.property
  have hI := Stacks.Algebraization.isInvertibleModule_of_isInvertible_sheafObj T.left L.obj
  have ha := (Stacks.AmpleBridge.isAmple_iff_isAmple T.left L.obj).mp
    (HilbertGraph.stacks_isAmple_of_isVeryAmple (K := ℂ) (X := T.left) L hL)
  have hinv : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible T.left.presheaf
      T.left.ringCatSheaf.property L.obj := hs
  have hd := HodgeAtoms.topologicalKrullDim_eq_of_smoothOfRelativeDimension T d
  have hp := Stacks.AlgebraicGeometry.intersectionNumber_pos ℂ T.hom (𝟙 T.left) d hd
    (fun _ => L.obj) (fun _ => ha)
  let a := closedSubschemeCycle (𝟙 T.left) (d : ℤ)
  have hξ : genericPoint T.left ∈ pointsOfDimension T.left (d : ℤ) :=
    (mem_pointsOfDimension_iff_eq_genericPoint ℂ hd).2 rfl
  have hcycle : a = ⟨Function.locallyFinsuppWithin.single (genericPoint T.left) (1 : ℤ),
      single_mem_cyclesOfDimension hξ⟩ := by
    simpa [a] using closedSubschemeCycle_eq_single_genericPoint (𝟙 T.left) d hd
  have hcap := capDegree_tauCeti_chowEquiv (k := ℂ) (X := T.left) L.obj d (cycleClass a)
  rw [hcycle, tauCeti_chowEquiv_genericPoint (k := ℂ) (X := T.left) _ hξ] at hcap
  rw [Stacks.AlgebraicGeometry.intersectionNumber_eq_chowDegree_iteratedFirstChernCap
    ℂ T.hom (𝟙 T.left) d hd (fun _ => L.obj)] at hp
  change 0 < (properDegreeOfZeroCycles ℂ T.left).1 (ChernOperators.chernCapPow ℂ L.obj d 0
    (Eq.mp (congrArg (ChowGroup T.left) (zero_add (d : ℤ)).symm) (cycleClass a)))
  rw [hcycle, ← hcap]
  exact hp

end HodgeAtoms.Stack
