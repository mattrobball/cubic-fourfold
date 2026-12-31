module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso

public section

open CategoryTheory AlgebraicGeometry Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open CategoryTheory.Pseudofunctor

set_option backward.isDefEq.respectTransparency false in

/-- Descend a comparison isomorphism, recovering its given components after lifting. -/
theorem descendAlongMarkedCurveLift_map (n : ℕ) (S : Scheme.{0})
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {f g : K ⟶ prestableCurveStack n S}
    (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := K.comp catULift.{1})
      (G := (Over.forget S).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)))
      (liftStrongTrans.{1} f ≫ markedCurveStackLiftToFamilies n S)
      (liftStrongTrans.{1} g ≫ markedCurveStackLiftToFamilies n S)) :
    ∃ e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := K) (G := prestableCurveStack n S)) f g, ∀ a (x : K.obj a),
      ((markedCurveStackLiftToFamilies n S).app a).toFunctor.map
        (ULift.up ((e.hom.as.app a).toNatTrans.app x)) = (α.hom.as.app a).toNatTrans.app x := by
  -- Keep the preimage equations while checking modification naturality.
  have reflectIso {F G H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
      (L : G ⟶ H) (hLfull : ∀ a, (L.app a).toFunctor.Full)
      (hLfaith : ∀ a, (L.app a).toFunctor.Faithful)
      (η θ : F ⟶ G) (e : η ≫ L ≅ θ ≫ L) :
      ∃ i : η ≅ θ, ∀ a (Y : F.obj a),
        (L.app a).toFunctor.map ((i.hom.as.app a).toNatTrans.app Y) =
          (e.hom.as.app a).toNatTrans.app Y := by
    let hmk : ∀ a, η.app a ≅ θ.app a := by
      intro a
      have := hLfull a
      have := hLfaith a
      let fA : ((η ≫ L).app a).toFunctor ≅ ((θ ≫ L).app a).toFunctor :=
        { hom := (e.hom.as.app a).toNatTrans
          inv := (e.inv.as.app a).toNatTrans
          hom_inv_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.hom_inv_id
          inv_hom_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.inv_hom_id }
      let α : (η.app a).toFunctor ⋙ (L.app a).toFunctor ≅
          (θ.app a).toFunctor ⋙ (L.app a).toFunctor := fA
      let R := (L.app a).toFunctor
      refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => R.preimageIso (α.app x)) ?_)
      intro x y k
      apply R.map_injective
      rw [R.map_comp, R.map_comp, Functor.preimageIso_hom, Functor.preimageIso_hom,
        R.map_preimage, R.map_preimage]
      exact α.hom.naturality k
    have hmap : ∀ (a : LocallyDiscrete (Over S)ᵒᵖ) (Y : F.obj a),
        (L.app a).toFunctor.map ((hmk a).hom.toNatTrans.app Y) =
          (e.hom.as.app a).toNatTrans.app Y := by
      intro a Y
      have := hLfull a
      exact Functor.map_preimage (L.app a).toFunctor ((e.hom.as.app a).toNatTrans.app Y)
    refine ⟨StrongTrans.isoMk hmk ?_, hmap⟩
    intro a b f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    have := hLfaith b
    apply (L.app b).toFunctor.map_injective
    have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app X) (e.hom.as.naturality f)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.map_comp]
    rw [hmap b ((F.map f).toFunctor.obj X)]
    rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app] at hnat
    have hΩ := ((L.naturality f).hom.toNatTrans).naturality ((hmk a).hom.toNatTrans.app X)
    have hΩ2 : (L.app b).toFunctor.map ((G.map f).toFunctor.map ((hmk a).hom.toNatTrans.app X)) ≫
        (L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X) =
        (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj X) ≫
          (H.map f).toFunctor.map ((e.hom.as.app a).toNatTrans.app X) := by
      have h := hΩ
      simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, hmap a X] at h
      exact h
    have hiso : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) :=
      ⟨(L.naturality f).inv.toNatTrans.app ((θ.app a).toFunctor.obj X),
        Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
        Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
    have : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) := hiso
    apply (cancel_mono ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X))).mp
    simp only [Category.assoc] at hnat ⊢
    rw [hΩ2]
    exact hnat
  -- Use identity components for the two comparisons with the unlift.
  have roundtrip {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (η : F ⟶ G) :
      ∃ i : unliftStrongTrans.{1} (liftStrongTrans.{1} η) ≅ η, ∀ a (x : F.obj a),
        (i.hom.as.app a).toNatTrans.app x = 𝟙 ((η.app a).toFunctor.obj x) ∧
        (i.inv.as.app a).toNatTrans.app x = 𝟙 ((η.app a).toFunctor.obj x) := by
    refine ⟨Pseudofunctor.StrongTrans.isoMk
      (fun a => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} g => ?_)))
      (fun {a b} f => ?_), fun _ _ => ⟨rfl, rfl⟩⟩
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · apply Cat.Hom₂.ext
      ext x
      have h : ((unliftStrongTrans.{1} (liftStrongTrans.{1} η)).naturality f).hom.toNatTrans.app x =
          (η.naturality f).hom.toNatTrans.app x := by
        change 𝟙 _ ≫ (η.naturality f).hom.toNatTrans.app x ≫ 𝟙 _ = _
        simp only [Category.id_comp, Category.comp_id]
      refine (Category.id_comp _).trans ?_
      refine (Category.comp_id _).symm.trans (congrArg₂ (· ≫ ·) h.symm ?_)
      exact ((G.map f).toFunctor.map_id _).symm

  obtain ⟨e, he⟩ := reflectIso
    (G := (prestableCurveStack n S).comp catULift.{1}) (markedCurveStackLiftToFamilies n S)
    (markedCurveStackLiftToFamilies_full n S) (markedCurveStackLiftToFamilies_faithful n S)
    (liftStrongTrans.{1} f) (liftStrongTrans.{1} g) α
  obtain ⟨i, hi⟩ := roundtrip f
  obtain ⟨j, hj⟩ := roundtrip g
  refine ⟨i.symm ≪≫ unliftStrongTransIso e ≪≫ j, ?_⟩
  intro a x
  refine Eq.trans ?_ (he a x)
  apply congrArg ((markedCurveStackLiftToFamilies n S).app a).toFunctor.map
  change ULift.up ((i.inv.as.app a).toNatTrans.app x ≫
    ((unliftStrongTransIso e).hom.as.app a).toNatTrans.app x ≫
      (j.hom.as.app a).toNatTrans.app x) = _
  rw [(hi a x).2, (hj a x).1]
  apply ULift.ext
  have h := unliftStrongTransIso_hom_app (F := K) (G := prestableCurveStack n S) e a x
  exact (Category.id_comp _).trans ((Category.comp_id _).trans h)

end HodgeAtoms.Stack
