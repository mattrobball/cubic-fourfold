module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.prestable_curve_fundamental_cycle_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_projection_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- For a genus-zero marked map over the complex point, the degree of the pulled-back invertible
sheaf on the source curve equals the degree pairing of the sheaf with the image one-cycle. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.point_fiber_degree_eq_cycle_pairing"]
theorem markedMapPoint_fiberEulerDegree_eq_oneCyclePairing
    (Y : Over (Spec (.of ℂ))) [IsProper Y.hom] {n : ℕ}
    (F : Stack.MarkedMapObject Y.hom (𝟙 (Spec (.of ℂ))) n) (L : InvertibleSheaf Y.left) :
    fiberEulerDegree F.of.obj.curve.toBase (F.of.obj.map ≫ pullback.fst Y.hom (𝟙 _)) L ℂ (𝟙 _) =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.hom L (markedMapPointImageCycle Y.hom F) := by
  classical
  let C : Over (Spec (.of ℂ)) := Over.mk F.of.obj.curve.toBase
  letI : PrestableFamily C.hom := F.of.obj.curve.prestableFamily
  letI : IsLocallyNoetherian (Spec (.of ℂ)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ)))
  letI : IsNoetherian C.left :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian C.hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace C.hom }
  let f : C.left ⟶ Y.left := F.of.obj.map ≫ pullback.fst Y.hom (𝟙 _)
  have hbase : f ≫ Y.hom = C.hom := by
    dsimp [f, C]
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact F.of.obj.w
  haveI : IsProper f := by
    have hcomp : IsProper (f ≫ Y.hom) := by rw [hbase]; infer_instance
    exact IsProper.of_comp f Y.hom
  let M : InvertibleSheaf C.left := (InvertibleSheaf.pullback f).obj L
  have hcurve := prestableCurve_fundamentalCycle_pairing C M
  have hfiber := fiberEulerDegree_identity C f L
  have hproj :=
    HodgeAtoms.BlowupCoefficientRings.properCyclePairing_projection_formula
      (K := ℂ) f hbase L
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle
        (𝟙 C.left))
  calc
    fiberEulerDegree F.of.obj.curve.toBase f L ℂ (𝟙 _) =
        M.eulerDegree ℂ := by simpa [M, f, C] using hfiber
    _ = HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        C.hom M
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle
          (𝟙 C.left)) := by simpa [M] using hcurve.symm
    _ = HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        Y.hom L (markedMapPointImageCycle Y.hom F) := by
      simpa [f, C, markedMapPointImageCycle,
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle,
        AlgebraicGeometry.AlgebraicCycle.map_comp] using hproj.symm

end HodgeAtoms.HilbertGraph
