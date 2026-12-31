module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.prestable_extra_mark_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_intrinsic_cone_square_piece1b_curve_aux.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h1_stable_range_contraction.api
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A section and its contracted image have equal evaluations after transport
through the two presentations of the underlying curve. -/
theorem forgettingSectionEvaluation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let S := Spec (.of ℂ)
    let M := (degreeStableMapProperty Y n β).fullsubcategory
    let N := (degreeStableMapProperty Y (n+1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    ∀ (p : M ⟶ prestableCurveStack n S)
      (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n S ≅
        degreeForgetfulMorphism Y n β)
      (p' : N ⟶ prestableCurveStack (n+1) S)
      (mp' : liftStrongTrans.{1} p' ≫ markedCurveStackLiftToFamilies (n+1) S ≅
        degreeForgetfulMorphism Y (n+1) β)
      (θ : d.2.2.1 ≫ (tautologicalCurve Y n β).2 ≅ liftStrongTrans.{1} d.1)
      (T : Over S),
      let tW := (⟨op T⟩ : LocallyDiscrete (Over S)ᵒᵖ)
      ∀ (a : N.obj tW),
      let x := (d.2.2.1.app tW).toFunctor.obj a
      let l := ((θ.hom.as.app tW).toNatTrans.app a).down.hom.iso.hom.hom.curve.hom
      let b := ((mp'.hom.as.app tW).toNatTrans.app a).hom.iso.hom.1.left.hom
      ∀ (m : (p.app tW).toFunctor.obj x.fst ≅ x.snd.obj)
        (X : Family (n+1) T.left) (e : (p'.app tW).toFunctor.obj a ≅ X)
        (r : (familyOf X).space ⟶ (familyOf x.snd.obj).space)
        (u : ((universalPrestableCurve.{0} (n+1)).over S).obj tW)
        (ε : u.obj ≅ X)
        (o : ((universalPrestableCurve.{0} n).over S).obj tW)
        (ho : o.obj = x.snd.obj),
      ((markedCurveStackLiftToFamilies n S).app tW).toFunctor.map (ULiftHom.up.map m.hom) =
        (mp.hom.as.app tW).toNatTrans.app x.fst ≫ x.iso.hom →
      (familyHom e.hom).left.hom ≫ r.left.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom ≫
        yoneda.map l = b ≫ yoneda.map (d.2.2.2 T a) →
      HEq o.val.section_ (((sections (n+1) T.left).map ε.hom u.val).section_ ≫ r.left) →
      u.val.section_.hom ≫ (familyHom (e ≪≫ ε.symm).inv).left.hom ≫ b ≫
        yoneda.map (a.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) =
      o.val.section_.hom ≫ (familyHom (m ≪≫ eqToIso ho.symm).inv).left.hom ≫
        ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
        yoneda.map (x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom) := by
  have := degreeStableMapProperty_isClosed Y n β
  have := degreeStableMapProperty_isClosed Y (n+1) β
  intro S M N d p mp p' mp' θ T tW a x l b m X e r u ε o ho hm_fam he hs
  let L := ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app tW).toFunctor
  have hm_fam' : L.map (ULiftHom.up.map m.hom) = (mp.hom.as.app tW).toNatTrans.app x.fst ≫ x.iso.hom :=
    hm_fam
  have hinv_eq :
      x.iso.inv = L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst := by
    have h1 := congrArg (fun φ => L.map (ULiftHom.up.map m.inv) ≫ φ ≫ x.iso.inv) hm_fam'
    simp only [Category.assoc] at h1
    rw [x.iso.hom_inv_id, Category.comp_id, ← L.map_comp_assoc, ← ULiftHom.up.map_comp,
      m.inv_hom_id, ULiftHom.up.map_id, L.map_id, Category.id_comp] at h1
    exact h1
  have hinv_left :
      x.iso.inv.hom.iso.hom.1.left.hom =
        (MarkedCurveSections.familyHom m.inv).left.hom ≫
          ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
    have h2 := congrArg (fun φ => φ.hom.iso.hom.1.left.hom) hinv_eq
    have hLcomp :
        ((L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom =
        (L.map (ULiftHom.up.map m.inv)).hom.iso.hom.1.left.hom ≫
          ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
      have hc :
          ((L.map (ULiftHom.up.map m.inv) ≫ (mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom =
          ((L.map (ULiftHom.up.map m.inv)).hom.iso.hom ≫
            ((mp.hom.as.app tW).toNatTrans.app x.fst).hom.iso.hom).1.left.hom := rfl
      rw [hc, MarkedCurveFamily.comp_left_hom]
    have hLfam :
        (L.map (ULiftHom.up.map m.inv)).hom.iso.hom.1.left.hom =
          (MarkedCurveSections.familyHom m.inv).left.hom := rfl
    exact h2.trans (hLcomp.trans (congrArg (· ≫ _) hLfam))
  have transport (Z : Family n T.left) (z : _ ⟶ (familyOf Z).space.left)
      (hz : Z = x.snd.obj)
      (h : HEq z (((sections (n+1) T.left).map ε.hom u.val).section_ ≫ r.left)) :
      z.hom ≫ (familyHom (m ≪≫ eqToIso hz.symm).inv).left.hom =
        (u.val.section_.hom ≫ (familyHom ε.hom).left.hom ≫ r.left.hom) ≫
          (familyHom m.inv).left.hom := by
    subst Z
    rw [eq_of_heq h, Iso.trans_inv, eqToIso_refl, Iso.refl_inv, Category.id_comp]
    exact congrArg (· ≫ (familyHom m.inv).left.hom)
      (Category.assoc u.val.section_.hom (familyHom ε.hom).left.hom r.left.hom)
  have hi : (familyHom e.inv).left.hom ≫ (familyHom e.hom).left.hom = 𝟙 _ := by
    rw [← familyHom_comp_left_hom, e.inv_hom_id, familyHom_id_left_hom_aux]
  obtain ⟨_, hmap, _⟩ := forgettingStableRangeContraction Y n β hStable T a
  let g := ((d.1.app tW).toFunctor.obj a).obj.of.obj.map
  have hl : l ≫ g = x.fst.obj.of.obj.map :=
    ((θ.hom.as.app tW).toNatTrans.app a).down.hom.iso.hom.hom.hom_comp_map
  have hg : d.2.2.2 T a ≫ g = a.obj.of.obj.map := hmap
  erw [← Category.assoc o.val.section_.hom, transport o.obj o.val.section_ ho hs,
    Iso.trans_inv, Iso.symm_inv, familyHom_comp_left_hom, ← hl, ← hg]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc (familyHom m.inv).left.hom, ← hinv_left,
    ← Category.assoc b, ← he]
  simp only [Category.assoc]
  erw [← Category.assoc (familyHom e.inv).left.hom, hi, Category.id_comp]

end HodgeAtoms.Stack
