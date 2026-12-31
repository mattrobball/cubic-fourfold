module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.forgetful_components.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_reindex_components
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.descend_curve_lift_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.lift_comp_components

public section

open CategoryTheory AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Relabelling commutes with any small slice presentation of the forgetful map. -/
theorem relabelForgetfulSliceWithComponents
    {S Y : Scheme.{0}} (sY : Y ⟶ S) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ (T : LocallyDiscrete (Over S)ᵒᵖ)
      (η : (markedMapSlicePseudofunctor sY n).obj T),
      P.prop T η → P.prop T ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (p : P.fullsubcategory ⟶ prestableCurveStack n S)
    (mp : liftStrongTrans.{1} p ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P) :
    let r := markedMapReindexSlice sY n P σ hP
    let b := UniversalPrestableCurve.restrictMorphism S (markedCurveStackReindex.{0} n σ)
    let L := markedCurveStackLiftToFamilies n S
    let t := (Over.forget S).op.toPseudofunctor.whiskerLeft (markedCurveFamiliesReindex.{0} n σ)
    ∃ e : r ≫ p ≅ p ≫ b, ∀ a (x : P.fullsubcategory.obj a),
      HEq ((L.app a).toFunctor.map (ULift.up ((e.hom.as.app a).toNatTrans.app x)) ≫
        (t.app a).toFunctor.map ((mp.hom.as.app a).toNatTrans.app x))
        ((mp.hom.as.app a).toNatTrans.app ((r.app a).toFunctor.obj x)) := by
  intro r b L t
  obtain ⟨er, hr⟩ := forgetfulMorphismOn_reindexComponents sY n P σ hP
  obtain ⟨eb, hb⟩ := markedCurveStackLiftToFamilies_reindexComponents n S σ
  obtain ⟨u, hu⟩ := liftStrongTrans_vcomp_components.{1} r p
  obtain ⟨v, hv⟩ := liftStrongTrans_vcomp_components.{1} p b
  let α : liftStrongTrans.{1} (r ≫ p) ≫ L ≅ liftStrongTrans.{1} (p ≫ b) ≫ L :=
    whiskerRightIso u L ≪≫
    (α_ (liftStrongTrans.{1} r) (liftStrongTrans.{1} p) L) ≪≫
    whiskerLeftIso (liftStrongTrans.{1} r) mp ≪≫ er ≪≫
    whiskerRightIso mp.symm t ≪≫ (α_ (liftStrongTrans.{1} p) L t) ≪≫
    whiskerLeftIso (liftStrongTrans.{1} p) eb.symm ≪≫
    (α_ (liftStrongTrans.{1} p) (liftStrongTrans.{1} b) L).symm ≪≫ whiskerRightIso v.symm L
  obtain ⟨e, he⟩ := descendAlongMarkedCurveLift_map n S (f := r ≫ p) (g := p ≫ b) α
  refine ⟨e, ?_⟩
  intro a x
  have cancel {C : Type 1} [Category.{1} C] (T : C ⥤ C)
      {A B X Y : C} (m : A ⟶ B) (h : B = T.obj Y) (i : X ⟶ Y) (j : Y ⟶ X)
      (hji : j ≫ i = 𝟙 Y) (l : A ⟶ A) (k q : T.obj X ⟶ T.obj X) (z : A ⟶ T.obj X)
      (hl : l = 𝟙 _) (hk : k = 𝟙 _) (hq : q = 𝟙 _)
      (hz : z = l ≫ 𝟙 _ ≫ m ≫ eqToHom h ≫ T.map j ≫ 𝟙 _ ≫ k ≫ 𝟙 _ ≫ q) :
      HEq (z ≫ T.map i) m := by
    subst B
    apply heq_of_eq
    rw [hz, hl, hk, hq, eqToHom_refl]
    simp only [Category.id_comp, Category.comp_id, Category.assoc, ← T.map_comp, hji, T.map_id]
  obtain ⟨h, hh⟩ := hr a x
  let U := (L.app a).toFunctor
  have hji : (mp.inv.as.app a).toNatTrans.app x ≫ (mp.hom.as.app a).toNatTrans.app x =
      𝟙 (((forgetfulMorphismOn P).app a).toFunctor.obj x) :=
    congrArg (fun z : Pseudofunctor.StrongTrans.Hom (forgetfulMorphismOn P) (forgetfulMorphismOn P) =>
      (z.as.app a).toNatTrans.app x) mp.inv_hom_id
  refine cancel (t.app a).toFunctor
    ((mp.hom.as.app a).toNatTrans.app ((r.app a).toFunctor.obj x)) h
    ((mp.hom.as.app a).toNatTrans.app x) ((mp.inv.as.app a).toNatTrans.app x) hji
    (U.map ((u.hom.as.app a).toNatTrans.app x))
    ((eb.inv.as.app a).toNatTrans.app ((p.app a).toFunctor.obj x))
    (U.map ((v.inv.as.app a).toNatTrans.app x)) _
    ((congrArg U.map (hu a x).1).trans (U.map_id _)) (hb a _)
    ((congrArg U.map (hv a x).2).trans (U.map_id _)) ?_
  refine (he a x).trans ?_
  rw [← hh]
  rfl

end HodgeAtoms.Stack
