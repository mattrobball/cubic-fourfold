module
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
import all HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.witness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
import HodgeAtoms.Nodes.def.stack_layer.pseudofunctor_shrink_homs

public section
open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting a fixing arrow and applying the base-change comparison
recovers its source curve map followed by first projection. -/
theorem bigJFixed_label_forgetting (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over S) :
    letI := degreeStableMapProperty_isClosed Y n β
    let v := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    let c := stableMapLabelledCurveForgettingWitness Y T hT n β
    ∀ (y : B.obj ⟨v⟩),
      let z : MarkedCurveSections.Family n U.left := (c.app ⟨v⟩).toFunctor.obj y
      ∃ e : MarkedCurveFamily.ofPointed y.obj.of.obj.curve ≅ MarkedCurveSections.familyOf z,
      ∀ g : U ⟶ T.X,
      let f : v ⟶ v := ⟨𝟙 _,g⟩
      ∀ a : y ⟶ (B.map f.toLoc).toFunctor.obj y,
      let u := (c.app ⟨v⟩).toFunctor.map a ≫ (c.naturality f.toLoc).hom.toNatTrans.app y
      e.hom.1.left.hom ≫ (MarkedCurveSections.familyHom (n := n) (T := U.left) u).left.hom ≫
        pullback.fst (MarkedCurveSections.familyOf z).space.hom.hom (yoneda.map (𝟙 U.left)) ≫
          e.inv.1.left.hom =
        yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst y.obj.of.obj.curve.toBase (𝟙 U.left)) := by
  intro v B c y z
  refine ⟨Iso.refl _,?_⟩
  intro g f a u
  change 𝟙 _ ≫ (MarkedCurveSections.familyHom (n := n) (T := U.left) u).left.hom ≫
    pullback.fst (yoneda.map y.obj.of.obj.curve.toBase) (yoneda.map (𝟙 U.left)) ≫ 𝟙 _ = _
  rw [Category.id_comp,Category.comp_id]
  dsimp only [MarkedCurveSections.familyHom,u]
  rw [Functor.map_comp]
  erw [shrinkHoms_inverse_map_functor_map, shrinkHoms_inverse_map_functor_map]
  change (yoneda.map a.hom.iso.hom.hom.curve.hom ≫
    (PreservesPullback.iso yoneda y.obj.of.obj.curve.toBase (𝟙 U.left)).hom) ≫ _ = _
  rw [Category.assoc, PreservesPullback.iso_hom_fst, yoneda.map_comp]
end HodgeAtoms
