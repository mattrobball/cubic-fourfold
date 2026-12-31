module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

set_option synthInstance.maxHeartbeats 1000000 in
/-- A constant component map contributes zero to the integral homology sum. -/
@[blueprint "complex_fiber_class_contracted_component"]
theorem stableMapHomologyClass_contracted_component (Y : Over B) (y : ComplexPoint Y) :
    stableMapHomologyClass Y Unit (fun _ =>
      ContinuousMap.const (ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin 2) B))) y) = 0 := by
  let P := Over.mk (ProjectiveSpace.toBase (Fin 2) B)
  let F := (singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)
  let a : TopCat.of (ComplexPoint P) ⟶ TopCat.of Unit :=
    TopCat.ofHom (ContinuousMap.const _ ())
  let b : TopCat.of Unit ⟶ TopCat.of (ComplexPoint Y) :=
    TopCat.ofHom (ContinuousMap.const _ y)
  have hPoint : IsZero (F.obj (TopCat.of Unit)) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2
      (AddCommGrpCat.of ℤ) (TopCat.of Unit) (by decide)
  have hb : F.map b = 0 := hPoint.eq_of_src _ _
  have hconst : F.map (TopCat.ofHom (ContinuousMap.const (ComplexPoint P) y)) = 0 := by
    change F.map (a ≫ b) = 0
    rw [Functor.map_comp, hb, comp_zero]
  unfold stableMapHomologyClass
  simp only [Fintype.sum_unique]
  change (F.map (TopCat.ofHom (ContinuousMap.const (ComplexPoint P) y))).hom _ = 0
  rw [hconst]
  rfl

end HodgeAtoms
