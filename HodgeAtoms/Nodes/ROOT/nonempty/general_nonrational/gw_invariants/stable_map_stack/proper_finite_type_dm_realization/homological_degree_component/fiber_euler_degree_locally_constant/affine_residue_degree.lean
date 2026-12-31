module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.affine_residue_line_euler_characteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.affine_residue_structure_euler_characteristic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_rigidified_cut_exists_public.fiberEulerDegree
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Data.FunLike.Fintype
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- The fibre Euler degree at residue-field points is locally constant over an affine base. -/
@[blueprint "affine_residue_fiber_euler_degree"]
theorem fiberEulerDegree_affineResidue_locallyConstant.{u} {X S Y : Scheme.{u}}
    [IsAffine S] (p : X ⟶ S) [FamilyOfCurves p] (g : X ⟶ Y) (H : InvertibleSheaf Y) :
    IsLocallyConstant fun x : S ↦
      fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x) := by
  let chi0 : S → ℤ := fun x =>
    let K := S.residueField x
    let a := S.fromSpecResidueField x
    let fiber := pullback p a
    letI : fiber.Over (Spec (.of K)) := ⟨pullback.snd p a⟩
    Scheme.Modules.eulerCharBelow K fiber (InvertibleSheaf.trivial fiber).obj 2
  have hLine : IsLocallyConstant fun x : S =>
      fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x) + chi0 x :=
    affineResidue_lineEulerCharacteristic_locallyConstant p g H
  have hStructure : IsLocallyConstant chi0 :=
    affineResidue_structureEulerCharacteristic_locallyConstant p
  have hDifference : IsLocallyConstant (fun x : S =>
      (fiberEulerDegree p g H (S.residueField x) (S.fromSpecResidueField x) + chi0 x) - chi0 x) :=
    hLine.sub hStructure
  simpa only [add_sub_cancel_right] using hDifference

end HodgeAtoms.HilbertGraph
