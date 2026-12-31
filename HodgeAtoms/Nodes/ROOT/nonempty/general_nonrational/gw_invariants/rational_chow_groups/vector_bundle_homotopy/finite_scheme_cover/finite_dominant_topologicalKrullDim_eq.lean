module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.finite_curve_degree_projection.pushforward_generic_stalk_rank

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A finite dominant morphism of integral schemes locally of finite type over a field preserves
the topological Krull dimension: the function field of the source is a finite extension of the
function field of the target, so the two have the same transcendence degree over `k`. -/
@[blueprint "finite_dominant_topologicalKrullDim_eq"]
theorem finite_dominant_topologicalKrullDim_eq {k : Type u} [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [IsDominant f] [f.IsOver (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] :
    topologicalKrullDim X = topologicalKrullDim Y := by
  rw [TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k (X := X),
    TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField k (X := Y)]
  congr 1
  letI : Algebra Y.functionField X.functionField := (Scheme.Hom.functionFieldMap f).hom.toAlgebra
  have hfin : FiniteDimensional Y.functionField X.functionField :=
    (pushforward_generic_stalk_rank f).1
  haveI : IsScalarTower k Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.functionFieldMap_algebraMap k r).symm)
  have h0 : Algebra.trdeg Y.functionField X.functionField = 0 :=
    trdeg_eq_zero_iff.mpr inferInstance
  have htr := lift_trdeg_add_eq k Y.functionField X.functionField
  rw [h0] at htr
  simp at htr
  exact congrArg Cardinal.toNat htr.symm

end HodgeAtoms
