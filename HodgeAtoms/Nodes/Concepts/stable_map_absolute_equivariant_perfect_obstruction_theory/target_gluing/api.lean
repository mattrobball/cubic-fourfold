module

public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.torus.api
import all HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.api
import all HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.descend_curve_lift_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Choose the comparison with the explicit forgetful map so that the
gluing of any tautological point is unchanged by postcomposition. -/
theorem postcompSliceGluing
    (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let P := (degreeStableMapProperty Y n β).fullsubcategory
    let L := markedCurveStackLiftToFamilies n S
    let r := stableMapExplicitForgetfulSlice Y n β
    ∀ (p : P ⟶ prestableCurveStack n S)
      (mp : liftStrongTrans.{1} p ≫ L ≅ degreeForgetfulMorphism Y n β),
    ∃ e : r ≅ p, ∀ (U : Over S) (g : U ⟶ T.X),
      let t := (⟨op U⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      let J := (L.app t).toFunctor
      let D := ((degreeForgetfulMorphism Y n β).app t).toFunctor
      ∀ (x : P.obj t) {b : (prestableCurveStack n S).obj t}
        (z : D.obj x ⟶ J.obj b),
        let y := (degreeStableMapAct Y T hT n β U g).obj x
        ∀ (m : (p.app t).toFunctor.obj x ≅ b) (m' : (p.app t).toFunctor.obj y ≅ b),
          J.map (ULiftHom.up.map m.hom) = (mp.hom.as.app t).toNatTrans.app x ≫ z →
          J.map (ULiftHom.up.map m'.hom) = (mp.hom.as.app t).toNatTrans.app y ≫ z →
          (e.hom.as.app t).toNatTrans.app y ≫ m'.hom =
            eqToHom (stableMapExplicitForgetful_postcomp_obj Y T hT n β U g x) ≫
              (e.hom.as.app t).toNatTrans.app x ≫ m.hom := by
  intro S P L r p mp
  let := degreeStableMapProperty_isClosed Y n β
  let c := stableMapExplicitForgetfulComparison Y n β
  obtain ⟨e, he⟩ := descendAlongMarkedCurveLift_map n S (f := r) (g := p) (c ≪≫ mp.symm)
  refine ⟨e, ?_⟩
  intro U g t J D x b z y m m' hm hm'
  have : J.Faithful := markedCurveStackLiftToFamilies_faithful n S t
  have calcMap (u : P.obj t) (v : (p.app t).toFunctor.obj u ≅ b)
      (w : D.obj u ⟶ J.obj b)
      (h : J.map (ULiftHom.up.map v.hom) = (mp.hom.as.app t).toNatTrans.app u ≫ w) :
      J.map (ULiftHom.up.map ((e.hom.as.app t).toNatTrans.app u ≫ v.hom)) =
        (c.hom.as.app t).toNatTrans.app u ≫ w := by
    have hh : J.map (ULiftHom.up.map ((e.hom.as.app t).toNatTrans.app u)) =
        (c.hom.as.app t).toNatTrans.app u ≫ (mp.inv.as.app t).toNatTrans.app u := he t u
    have hi : (mp.inv.as.app t).toNatTrans.app u ≫ (mp.hom.as.app t).toNatTrans.app u = 𝟙 (D.obj u) :=
      congrArg (fun j => (j.as.app t).toNatTrans.app u) mp.inv_hom_id
    rw [Functor.map_comp, Functor.map_comp, hh, h, Category.assoc,
      ← Category.assoc _ _ w, hi, Category.id_comp]
  have hc : (c.hom.as.app t).toNatTrans.app y =
      J.map (ULiftHom.up.map (eqToHom (stableMapExplicitForgetful_postcomp_obj Y T hT n β U g x))) ≫
        (c.hom.as.app t).toNatTrans.app x := by
    rw [eqToHom_map, eqToHom_map]
    change _ = 𝟙 _ ≫ _
    rw [Category.id_comp]
    rfl
  have h := calcMap y m' z hm'
  rw [hc, Category.assoc, ← calcMap x m z hm, ← J.map_comp, ← ULiftHom.up.map_comp] at h
  exact congrArg ULift.down (J.map_injective h)

end HodgeAtoms.Stack
