module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Family
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Order.SuccPred.Int
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_locally_constant.affine_residue_line_euler_characteristic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.fiber_euler_degree_pullback
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

set_option linter.style.haveILetI false in
/-- The Euler characteristic of the structure sheaf of the fibres of a family of curves over an
affine base is locally constant. -/
@[blueprint "affine_residue_structure_euler_characteristic"]
theorem affineResidue_structureEulerCharacteristic_locallyConstant.{u}
    {X S : Scheme.{u}} [IsAffine S] (p : X ⟶ S) [FamilyOfCurves p] :
    IsLocallyConstant fun x : S =>
      letI := p.fiberOverSpecResidueField x
      Scheme.Modules.eulerCharBelow (S.residueField x) (p.fiber x)
        (InvertibleSheaf.trivial (p.fiber x)).obj 2 := by
  have hzero : ∀ x : S, fiberEulerDegree p (𝟙 X) (InvertibleSheaf.trivial X)
      (S.residueField x) (S.fromSpecResidueField x) = 0 := by
    intro x
    letI : (pullback p (S.fromSpecResidueField x)).Over
        (Spec (.of (S.residueField x))) :=
      ⟨pullback.snd p (S.fromSpecResidueField x)⟩
    calc fiberEulerDegree p (𝟙 X) (InvertibleSheaf.trivial X)
          (S.residueField x) (S.fromSpecResidueField x)
        = fiberEulerDegree (pullback.snd p (S.fromSpecResidueField x))
            (pullback.fst p (S.fromSpecResidueField x) ≫ 𝟙 X)
            (InvertibleSheaf.trivial X) (S.residueField x)
            (𝟙 (Spec (.of (S.residueField x)))) := by
          simpa using (fiberEulerDegree_pullback p (𝟙 X) (InvertibleSheaf.trivial X)
            (S.residueField x) (S.fromSpecResidueField x)
            (𝟙 (Spec (.of (S.residueField x))))).symm
      _ = ((InvertibleSheaf.pullback
            (pullback.fst p (S.fromSpecResidueField x) ≫ 𝟙 X)).obj
            (InvertibleSheaf.trivial X)).eulerDegree (S.residueField x) :=
          fiberEulerDegree_identity
            (Over.mk (pullback.snd p (S.fromSpecResidueField x)))
            (pullback.fst p (S.fromSpecResidueField x) ≫ 𝟙 X)
            (InvertibleSheaf.trivial X)
      _ = 0 :=
          (InvertibleSheaf.eulerDegree_congr (S.residueField x)
            (eqToIso (InvertibleSheaf.pullback_obj_obj
              (pullback.fst p (S.fromSpecResidueField x) ≫ 𝟙 X)
              (InvertibleSheaf.trivial X)) ≪≫
              InvertibleSheaf.pullbackTrivialObjIso
                (pullback.fst p (S.fromSpecResidueField x) ≫ 𝟙 X))).trans
            (InvertibleSheaf.eulerDegree_trivial (S.residueField x))
  have h := affineResidue_lineEulerCharacteristic_locallyConstant p (𝟙 X)
    (InvertibleSheaf.trivial X)
  simpa only [hzero, zero_add] using h

end HodgeAtoms.HilbertGraph
