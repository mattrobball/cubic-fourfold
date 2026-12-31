module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.smooth_derived_restriction_two_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.derived_restriction_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Restriction along a face intertwines the given automorphism with the label
transported to the common composite. -/
theorem smoothDerivedRestriction_face {W P X Z : StackInGroupoids.{u}}
    (g : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (f : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (π : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (e : g ≫ f = π)
    (hq : IsRepresentableWith (HoldsViaSome @Smooth) q)
    (hfq : IsRepresentableWith (HoldsViaSome @Smooth) (f ≫ q))
    (hπq : IsRepresentableWith (HoldsViaSome @Smooth) (π ≫ q))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hW : IsDeligneMumford W)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules W)]
    (E : (chartQcDerivedSubcategory Z.toSchPseudofunctor @Smooth).FullSubcategory)
    (σ : (f ≫ q) ≅ (f ≫ q))
    (α : (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj) ≅
      (dmStackDerivedPullback f hX hP).obj ((smoothAtlasDerivedRestriction q hq hX).obj E.obj))
    (hα : α.hom ≫ (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj =
      (smoothDerivedRestrictionComposition f q hq hfq hX hP).app E.obj ≫
        (smoothDerivedRestrictionTwoIso hfq hfq hP σ).hom.app E.obj) :
    let A := (smoothAtlasDerivedRestriction q hq hX).obj E.obj
    let k := (dmDerivedPullbackCompIso f g hX hP hW).inv.app A ≫
      (dmStackDerivedPullbackEqualityAppIso _ _ e hX hW A).hom ≫
      (smoothDerivedRestrictionComposition π q hq hπq hX hW).app E.obj
    let b := eqToIso (congrArg (· ≫ q) e.symm) ≪≫ Bicategory.associator g f q
    (dmStackDerivedPullback g hP hW).map α.hom ≫ k = k ≫
      (smoothDerivedRestrictionTwoIso hπq hπq hW
        (b ≪≫ Bicategory.whiskerLeftIso g σ ≪≫ b.symm)).hom.app E.obj := by
  subst π
  have hs := isRepresentableWith_of_iso (Bicategory.associator g f q) hπq
  let a := Bicategory.associator g f q
  let w := Bicategory.whiskerLeftIso g σ
  let t := a ≪≫ w ≪≫ a.symm
  have ht : t ≪≫ a = a ≪≫ w := by
    simp only [t, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hh := congrArg (smoothDerivedRestrictionTwoIso hπq hs hW) ht
  rw [smoothDerivedRestrictionTwoIso_trans hπq hπq hs,
    smoothDerivedRestrictionTwoIso_trans hπq hs hs] at hh
  have ht' := congrArg (fun i => i.hom.app E.obj) hh
  have ha := NatTrans.congr_app
    (smoothDerivedRestrictionComposition_assoc g f q hq hfq hs hπq hX hP hW) E.obj
  have hw := NatTrans.congr_app
    (smoothDerivedRestrictionComposition_whiskerLeft g hfq hfq hs hs hP hW σ) E.obj
  dsimp only [Iso.trans_hom, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app] at ha hw ht'
  have chase {C D : Type (u+2)} [Category.{u+1} C] [Category.{u+1} D] (L : C ⥤ D)
      {U V : C} {x : U ⟶ U} {y : V ⟶ V} {r : U ⟶ V} (hx : x ≫ r = r ≫ y)
      {I J K : D} {s : L.obj V ⟶ I} {z : I ⟶ I}
      (hy : L.map y ≫ s = s ≫ z) {b : I ⟶ J} {v : J ⟶ J}
      (hz : b ≫ v = z ≫ b) {c : K ⟶ L.obj U} {m : K ⟶ J}
      (hm : c ≫ L.map r ≫ s ≫ b = m) {d : L.obj U ⟶ K} (hd : d ≫ c = 𝟙 _) :
      L.map x ≫ d ≫ 𝟙 K ≫ m = (d ≫ 𝟙 K ≫ m) ≫ v := by
    rw [Category.id_comp]
    subst m
    have h := congrArg L.map hx
    rw [Functor.map_comp, Functor.map_comp] at h
    rw [← Category.assoc d c, hd, Category.id_comp]
    rw [← Category.assoc (L.map x), h, Category.assoc, ← Category.assoc (L.map y), hy]
    simp only [Category.assoc, hz]
  dsimp only
  rw [HodgeAtoms.dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom]
  have hb : eqToIso (congrArg (· ≫ q) (rfl : g ≫ f = g ≫ f)) ≪≫ a = a :=
    Iso.refl_trans a
  erw [hb]
  exact chase (dmStackDerivedPullback g hP hW) hα hw ht' ha
    (Iso.inv_hom_id_app (dmDerivedPullbackCompIso f g hX hP hW) _)

end HodgeAtoms.Stack
