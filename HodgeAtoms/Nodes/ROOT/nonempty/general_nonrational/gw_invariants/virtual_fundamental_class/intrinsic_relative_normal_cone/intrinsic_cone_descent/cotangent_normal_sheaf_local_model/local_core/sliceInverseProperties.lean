module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedPushInverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.slicePushCommute
public noncomputable section
open CategoryTheory Opposite
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

theorem additiveQuotientPushforward_sliceInverse
    {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C} (q : C)
    [∀ U : C, HasWeakSheafify (J.over U) (Type 1)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type 1)]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    {a b : Arrow (Sheaf J AddCommGrpCat.{1})} (i : a ≅ b) :
    let S := (J.overPullback AddCommGrpCat.{1} q).mapArrow
    let back := (Over.forget q).op.toPseudofunctor.whiskerLeft
      (additiveQuotientPushforward J i.inv).toStrongTrans
    (∀ W : Over q, (back.app ⟨op W⟩).toFunctor.IsEquivalence) ∧
    Nonempty (back ≫ abelianQuotientStackSliceRestriction J a.left a.right a.hom q ≅
      abelianQuotientStackSliceRestriction J b.left b.right b.hom q ≫
        selectedPushforwardStackCoherence J q (S.obj b).hom (S.obj a).hom
          (S.mapIso i).inv.left (S.mapIso i).inv.right (S.mapIso i).inv.w.symm) ∧
    Nonempty (back ≫ (Over.forget q).op.toPseudofunctor.whiskerLeft
      (additiveQuotientPushforward J i.hom).toStrongTrans ≅ 𝟙 _) := by
  intro S back
  have ε := (additiveQuotientPushforward_comp_id_iso J i).some
  have η := (additiveQuotientPushforward_comp_id_iso J i.symm).some
  refine ⟨?_, ?_, ?_⟩
  · intro W
    let e := CategoryTheory.Equivalence.mk
      ((additiveQuotientPushforward J i.inv).toStrongTrans.app ⟨op W.left⟩).toFunctor
      ((additiveQuotientPushforward J i.hom).toStrongTrans.app ⟨op W.left⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ε ⟨op W.left⟩)).symm
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp η ⟨op W.left⟩))
    exact e.isEquivalence_functor
  · cases a
    cases b
    exact whisker_additiveQuotientPushforward_sliceRestriction_iso q i
  · exact ⟨Pseudofunctor.StrongTrans.isoMk
      (fun c => Pseudofunctor.StrongTrans.isoApp ε ⟨op c.as.unop.left⟩)
      (fun f => by
        rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
        exact ε.hom.as.naturality ((Over.forget q).op.toPseudofunctor.map f))⟩

end HodgeAtoms.Stack.CotangentLocal
