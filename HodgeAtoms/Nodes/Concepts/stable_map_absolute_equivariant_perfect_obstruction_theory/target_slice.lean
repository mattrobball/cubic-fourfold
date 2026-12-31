module

public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition translates evaluation at any section of a stable map,
including the extra section of the tautological curve. -/
theorem degreeStableMapAct_universalTarget (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (g : U ⟶ T.X)
    (x : (tautologicalCurve Y n β).1.obj ⟨op U⟩) :
    letI := degreeStableMapProperty_isClosed Y n β
    let x' : (tautologicalCurve Y n β).1.obj ⟨op U⟩ :=
      ⟨(degreeStableMapAct Y T hT n β U g).obj x.fst, x.snd, x.iso⟩
    ∃ y : U ⟶ Y.over,
      (ULift.down (((universalTargetMorphism Y n β).app ⟨op U⟩).toFunctor.obj x)).as = y.left ∧
      (ULift.down (((universalTargetMorphism Y n β).app ⟨op U⟩).toFunctor.obj x')).as = (g • y).left := by
  letI := degreeStableMapProperty_isClosed Y n β
  let σ := yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
  let b := σ ≫ x.fst.obj.of.obj.map
  have hb : b ≫ pullback.snd Y.structureMap U.hom = 𝟙 U.left := by
    rw [show b = σ ≫ x.fst.obj.of.obj.map from rfl, Category.assoc, x.fst.obj.of.obj.w]
    exact section_comp_toBase Y n β U x
  let y : U ⟶ Y.over := Over.homMk (b ≫ pullback.fst Y.structureMap U.hom) (by
    change (b ≫ pullback.fst Y.structureMap U.hom) ≫ Y.structureMap = U.hom
    rw [Category.assoc, pullback.condition, ← Category.assoc, hb]
    exact Category.id_comp _)
  refine ⟨y, (Category.assoc σ x.fst.obj.of.obj.map _).symm, ?_⟩
  have e := schemeTargetAction_point (V := U) T Y.over U g b (𝟙 U) y hb rfl
  rw [Category.id_comp] at e
  change σ ≫ (x.fst.obj.of.obj.map ≫ ((TargetPresheafAction.ofModObj T Y.over).act U g).hom) ≫
    pullback.fst Y.structureMap U.hom = _
  rw [Category.assoc, ← Category.assoc σ]
  exact e

end HodgeAtoms
