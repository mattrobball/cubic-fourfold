module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.EssentiallySmall
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Shrink the fibres of E using their local smallness and the given fibrewise algebraic charts,
retaining the comparison equivalences over every chart. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model"]
theorem smallModel_of_locallySmall_fibres
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) {I : Type u} (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (hv_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hv_joint : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      ∃ (i : I) (R : SpaceRep (v i) t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (E : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u + 1, u + 1})
    (hEgrp : ∀ S : Scheme.{u}, IsGroupoid (E.obj ⟨op S⟩))
    (hEstk : E.IsStack Scheme.fppfTopology)
    (π : E ⟶ X.toSchPseudofunctor.comp catULift.{u + 1})
    (A : I → StackInGroupoids.{u}) (hA : ∀ i, IsAlgebraicStack (A i))
    (a : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶ E)
    (b : ∀ i, (A i).toSchPseudofunctor.comp catULift.{u + 1} ⟶
      (schemeStack (V i)).toSchPseudofunctor.comp catULift.{u + 1})
    (θ : ∀ i, a i ≫ π ≅ b i ≫ liftStrongTrans (v i))
    (hcart : ∀ (i : I) (S : Scheme.{u}),
      ((CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := (θ i).hom.as.app ⟨op S⟩
               inv := (θ i).inv.as.app ⟨op S⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))).IsEquivalence)
    (hsmall : ∀ S : Scheme.{u}, LocallySmall.{u} (E.obj ⟨op S⟩)) :
    ∃ (E' : StackInGroupoids.{u}) (π' : StackInGroupoids.Hom E' X)
      (e : Bicategory.Equivalence (E'.toSchPseudofunctor.comp catULift.{u + 1}) E),
      Nonempty (e.hom ≫ π ≅ liftStrongTrans π') ∧
    ∀ i, Nonempty (Bicategory.Equivalence (TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))
      (A i).toSchPseudofunctor) := by
  -- `hcart` is the comparison functor written out; `liftApp` is that functor.
  have hcartLift : ∀ (i : I) (S : Scheme.{u}),
      (TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u + 1} π (liftStrongTrans (v i)) (a i) (b i)
        (θ i) ⟨op S⟩).IsEquivalence := by
    intro i S
    let L := TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u + 1} π (liftStrongTrans (v i))
      (a i) (b i) (θ i) ⟨op S⟩
    let R :=
      (CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
        (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩)).obj
        ({ fst := ((a i).app ⟨op S⟩).toFunctor
           snd := ((b i).app ⟨op S⟩).toFunctor
           iso := Cat.Hom.toNatIso
             { hom := (θ i).hom.as.app ⟨op S⟩
               inv := (θ i).inv.as.app ⟨op S⟩
               hom_inv_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).hom_inv_id
               inv_hom_id := congrArg (fun m => m.as.app ⟨op S⟩) (θ i).inv_hom_id } } :
          CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
            (π.app ⟨op S⟩).toFunctor ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor
            (((A i).toSchPseudofunctor.comp catULift.{u + 1}).obj ⟨op S⟩))
    have hR : R.IsEquivalence := hcart i S
    have hhom (k) : (L.obj k).iso.hom = (R.obj k).iso.hom := by
      simp [L, R, TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
        TauCeti.Stack.twoFiberProduct.liftIso_hom,
        CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
        Cat.Hom.toNatIso_hom]
      set_option backward.isDefEq.respectTransparency false in
        rfl
    have hw (k) :
        (π.app ⟨op S⟩).toFunctor.map (𝟙 (R.obj k).fst) ≫ (L.obj k).iso.hom =
          (R.obj k).iso.hom ≫
            ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor.map (𝟙 (R.obj k).snd) := by
      rw [hhom k]
      set_option backward.isDefEq.respectTransparency false in
        erw [(π.app ⟨op S⟩).toFunctor.map_id,
          ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor.map_id,
          Category.id_comp, Category.comp_id]
    let η : R ≅ L := NatIso.ofComponents
      (fun k => {
        hom := ⟨𝟙 (R.obj k).fst, 𝟙 (R.obj k).snd, hw k⟩
        inv := ⟨𝟙 (L.obj k).fst, 𝟙 (L.obj k).snd, by
          rw [← hhom k]
          set_option backward.isDefEq.respectTransparency false in
            erw [(π.app ⟨op S⟩).toFunctor.map_id,
              ((liftStrongTrans (v i)).app ⟨op S⟩).toFunctor.map_id,
              Category.id_comp, Category.comp_id]⟩
        hom_inv_id := by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · set_option backward.isDefEq.respectTransparency false in
              erw [CategoryTheory.Limits.CategoricalPullback.comp_fst, Category.id_comp]
            dsimp [L, R]
            set_option backward.isDefEq.respectTransparency false in rfl
          · set_option backward.isDefEq.respectTransparency false in
              erw [CategoryTheory.Limits.CategoricalPullback.comp_snd, Category.id_comp]
        inv_hom_id := by
          apply CategoryTheory.Limits.CategoricalPullback.hom_ext
          · set_option backward.isDefEq.respectTransparency false in
              erw [CategoryTheory.Limits.CategoricalPullback.comp_fst, Category.id_comp]
            dsimp [L, R]
            set_option backward.isDefEq.respectTransparency false in rfl
          · set_option backward.isDefEq.respectTransparency false in
              erw [CategoryTheory.Limits.CategoricalPullback.comp_snd, Category.id_comp] })
      (fun {k k'} f => by
        apply CategoryTheory.Limits.CategoricalPullback.hom_ext
        · set_option backward.isDefEq.respectTransparency false in
            erw [Category.comp_id, Category.id_comp]
          dsimp only [R, L]
          simp only [
            CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
            TauCeti.Stack.twoFiberProduct.liftApp_map_fst]
          set_option backward.isDefEq.respectTransparency false in rfl
        · set_option backward.isDefEq.respectTransparency false in
            erw [Category.comp_id, Category.id_comp]
          dsimp only [R, L]
          simp only [
            CategoryTheory.Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
            TauCeti.Stack.twoFiberProduct.liftApp_map_snd]
          set_option backward.isDefEq.respectTransparency false in rfl)
    exact @Functor.isEquivalence_of_iso _ _ _ _ R L η hR
  obtain ⟨E', π', e, he⟩ := exists_locallySmallModel_overBase hX V v hv_etale hv_joint
    E hEgrp hEstk π A hA a b θ hcartLift hsmall
  have hcharts := locallySmallModel_chartEquivalenceTransport V v E π A a b θ
    (fun i S => by
      convert hcart i S using 4
      exact congrArg Cat.Hom.toNatIso
        (Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom (θ i) ⟨op S⟩)))
    E' π' e he
  exact ⟨E', π', e, he, hcharts⟩

end HodgeAtoms.Stack
