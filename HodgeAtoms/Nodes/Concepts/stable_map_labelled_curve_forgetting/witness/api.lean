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


/-- The same chosen chart for every labelled arrow identifies the source
curve map with its Yoneda image, also for a change of test scheme. -/
theorem bigJFixed_cap_forgetting (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let v := fun U : Over S => (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op U)
    let B := (degreeStableMapCoherentAction Y T hT n β).action
    let c := stableMapLabelledCurveForgettingWitness Y T hT n β
    let z := fun {U} (y : B.obj ⟨v U⟩) =>
      (show MarkedCurveSections.Family n U.left from (c.app ⟨v U⟩).toFunctor.obj y)
    ∃ e : ∀ {U} (y : B.obj ⟨v U⟩),
      MarkedCurveFamily.ofPointed y.obj.of.obj.curve ≅ MarkedCurveSections.familyOf (z y),
      ∀ {U V} (x : B.obj ⟨v U⟩) (y : B.obj ⟨v V⟩) (f : v V ⟶ v U)
        (a : x ⟶ (B.map f.toLoc).toFunctor.obj y),
      let u := (c.app ⟨v U⟩).toFunctor.map a ≫ (c.naturality f.toLoc).hom.toNatTrans.app y
      (e x).hom.1.left.hom ≫ (MarkedCurveSections.familyHom (n := n) (T := U.left) u).left.hom ≫
        pullback.fst (MarkedCurveSections.familyOf (z y)).space.hom.hom (yoneda.map f.base.unop.left) ≫
          (e y).inv.1.left.hom =
        yoneda.map (a.hom.iso.hom.hom.curve.hom ≫ pullback.fst y.obj.of.obj.curve.toBase f.base.unop.left) := by
  intro v B c z
  refine ⟨fun _ => Iso.refl _,?_⟩
  intro U V x y f a u
  change 𝟙 _ ≫ (MarkedCurveSections.familyHom (n := n) (T := U.left) u).left.hom ≫
    pullback.fst (yoneda.map y.obj.of.obj.curve.toBase) (yoneda.map f.base.unop.left) ≫ 𝟙 _ = _
  erw [Category.id_comp,Category.comp_id]
  dsimp only [MarkedCurveSections.familyHom,u]
  erw [Functor.map_comp]
  erw [shrinkHoms_inverse_map_functor_map, shrinkHoms_inverse_map_functor_map]
  change (yoneda.map a.hom.iso.hom.hom.curve.hom ≫
    (PreservesPullback.iso yoneda y.obj.of.obj.curve.toBase f.base.unop.left).hom) ≫ _ = _
  erw [Category.assoc, PreservesPullback.iso_hom_fst, yoneda.map_comp]
  rfl
end HodgeAtoms
