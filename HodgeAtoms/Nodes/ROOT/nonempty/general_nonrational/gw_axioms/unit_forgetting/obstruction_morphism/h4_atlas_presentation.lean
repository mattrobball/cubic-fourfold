module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem forgettingAtlasPresentation {X Y : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom X Y) {T A : Scheme.{0}}
    (b : StackInGroupoids.Hom (schemeStack T) Y)
    (R : SpaceRep p b) (e : yoneda.obj A ≅ R.space)
    (h : A ⟶ T)
    (eh : e.hom ≫ R.toBase = yoneda.map h) :
    ∃ (k : StackInGroupoids.Hom (schemeStack A) X)
      (c : (show (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor from k) ≫ p ≅
        (show (schemeStack A).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor from
          HodgeAtoms.schemeStackMap h) ≫ b),
      (∀ a : Scheme.{0}ᵒᵖ,
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (p.app ⟨a⟩).toFunctor (b.app ⟨a⟩).toFunctor
          ((schemeStack A).toSchPseudofunctor.obj ⟨a⟩)).obj
          ({ fst := (k.app ⟨a⟩).toFunctor
             snd := ((HodgeAtoms.schemeStackMap h).app ⟨a⟩).toFunctor
             iso := Cat.Hom.toNatIso
               (Pseudofunctor.StrongTrans.isoApp c ⟨a⟩) } :
            CategoricalPullback.CatCommSqOver (p.app ⟨a⟩).toFunctor
              (b.app ⟨a⟩).toFunctor ((schemeStack A).toSchPseudofunctor.obj ⟨a⟩))).IsEquivalence) ∧
      ∀ (W : Scheme.{0}) (x : W ⟶ A),
        R.pointOf ⟨(k.app ⟨op W⟩).toFunctor.obj ⟨⟨x⟩⟩,
          ⟨⟨x ≫ h⟩⟩,
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op W⟩)).app ⟨⟨x⟩⟩⟩ =
        e.hom.app (op W) x := by
  let h₀ : A ⟶ T := yoneda.preimage (e.hom ≫ R.toBase)
  have hh₀_yoneda : e.hom ≫ R.toBase = yoneda.map h₀ := (yoneda.map_preimage _).symm
  have hh : h = h₀ := by
    apply CategoryTheory.Yoneda.fullyFaithful.map_injective
    rw [← eh, hh₀_yoneda]
  subst h
  let q₀ : StackInGroupoids.Hom (schemeStack A) X :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom :
      (schemeStack A).toSchPseudofunctor ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) ≫
      R.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} p b
  let c₀ : (show (schemeStack A).toSchPseudofunctor ⟶ X.toSchPseudofunctor from q₀) ≫ p ≅
      HodgeAtoms.schemeStackMap h₀ ≫ b := spaceRep_commIso p b R e
  have hcomm : ∀ (b' : Scheme.{0}ᵒᵖ) (x : b'.unop ⟶ A),
      ((R.equiv b').obj ⟨⟨e.hom.app b' x⟩⟩).snd = ⟨⟨x ≫ h₀⟩⟩ := fun b' x => by
    apply pt_injective
    exact congrArg (fun φ : yoneda.obj A ⟶ yoneda.obj T => φ.app b' x) hh₀_yoneda
  have hcomm_iso : ∀ (a : Scheme.{0}ᵒᵖ)
      (x : (schemeStack A).toSchPseudofunctor.obj ⟨a⟩),
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩)).app x).hom =
        (((R.equiv a).obj ⟨⟨e.hom.app a x.down.as⟩⟩).iso.hom ≫
          (b.app ⟨a⟩).toFunctor.map (eqToHom (hcomm a x.down.as))) := by
    intro a x
    have hnat : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩)).app x).hom =
        ((spaceRep_commIso p b R e).hom.as.app ⟨a⟩).toNatTrans.app x := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩)).hom.app x = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [hnat]
    exact spaceRep_commIso_hom_app p b R e a x.down.as
  have hcomparison : ∀ a : Scheme.{0}ᵒᵖ,
      ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
        (p.app ⟨a⟩).toFunctor (b.app ⟨a⟩).toFunctor
        ((schemeStack A).toSchPseudofunctor.obj ⟨a⟩)).obj
        ({ fst := (q₀.app ⟨a⟩).toFunctor
           snd := ((HodgeAtoms.schemeStackMap h₀).app ⟨a⟩).toFunctor
           iso := Cat.Hom.toNatIso
             (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩) } :
          CategoricalPullback.CatCommSqOver (p.app ⟨a⟩).toFunctor
            (b.app ⟨a⟩).toFunctor ((schemeStack A).toSchPseudofunctor.obj ⟨a⟩))).IsEquivalence := by
    intro a
    let XA := (schemeStack A).toSchPseudofunctor.obj ⟨a⟩
    let RA := (CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space).obj ⟨a⟩
    let P : X.toSchPseudofunctor.obj ⟨a⟩ ⥤ Y.toSchPseudofunctor.obj ⟨a⟩ :=
      (p.app ⟨a⟩).toFunctor
    let B : (schemeStack T).toSchPseudofunctor.obj ⟨a⟩ ⥤ Y.toSchPseudofunctor.obj ⟨a⟩ :=
      (b.app ⟨a⟩).toFunctor
    let Fe : XA ⥤ RA := ((HodgeAtoms.Stack.ofPresheafHom e.hom).app ⟨a⟩).toFunctor
    let FeInv : RA ⥤ XA := ((HodgeAtoms.Stack.ofPresheafHom e.inv).app ⟨a⟩).toFunctor
    let FR : RA ⥤ CategoricalPullback P B :=
      (R.bicategoricalEquivalence.hom.app ⟨a⟩).toFunctor
    let Fcmp : XA ⥤ CategoricalPullback P B :=
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback P B XA).obj
        ({ fst := (q₀.app ⟨a⟩).toFunctor
           snd := ((HodgeAtoms.schemeStackMap h₀).app ⟨a⟩).toFunctor
           iso := Cat.Hom.toNatIso
             (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩) } :
          CategoricalPullback.CatCommSqOver P B XA)
    let G : XA ⥤ CategoricalPullback P B := Fe ⋙ FR
    have hXA : IsDiscrete XA := Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj A) ⟨a⟩
    have hRA : IsDiscrete RA := Pseudofunctor.isDiscrete_ofPresheaf_obj (P := R.space) ⟨a⟩
    let eA := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A) a
    let eR := Pseudofunctor.ofPresheaf.objEquiv (P := R.space) a
    have hFe_obj : ∀ x : XA, Fe.obj x = eR.symm (e.hom.app a (eA x)) := by
      intro x
      apply eR.injective
      rw [Equiv.apply_symm_apply]
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom x
    have hFeInv_obj : ∀ y : RA,
        FeInv.obj y = eA.symm (e.inv.app a (eR y)) := by
      intro y
      apply eA.injective
      rw [Equiv.apply_symm_apply]
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.inv y
    have he_inv_hom : ∀ z : a.unop ⟶ A, e.inv.app a (e.hom.app a z) = z := by
      intro z
      have h := congrArg (fun φ : yoneda.obj A ⟶ yoneda.obj A => φ.app a z) e.hom_inv_id
      simpa using h
    have he_hom_inv : ∀ z : R.space.obj a, e.hom.app a (e.inv.app a z) = z := by
      intro z
      have h := congrArg (fun φ : R.space ⟶ R.space => φ.app a z) e.inv_hom_id
      simpa using h
    have hFG_obj : ∀ x : XA, (Fe ⋙ FeInv).obj x = x := by
      intro x
      rw [CategoryTheory.Functor.comp_obj, hFe_obj x,
        hFeInv_obj (eR.symm (e.hom.app a (eA x))),
        Equiv.apply_symm_apply, he_inv_hom, Equiv.symm_apply_apply]
    have hGF_obj : ∀ y : RA, (FeInv ⋙ Fe).obj y = y := by
      intro y
      rw [CategoryTheory.Functor.comp_obj, hFeInv_obj y,
        hFe_obj (eA.symm (e.inv.app a (eR y))),
        Equiv.apply_symm_apply, he_hom_inv, Equiv.symm_apply_apply]
    have hFG : Fe ⋙ FeInv = 𝟭 XA := by
      refine CategoryTheory.Functor.ext hFG_obj ?_
      intro x y f
      have hxy : x = y := hXA.eq_of_hom f
      obtain rfl := hxy
      have hf : f = 𝟙 x := @Subsingleton.elim _ (hXA.subsingleton x x) f (𝟙 x)
      subst hf
      simp
    have hGF : FeInv ⋙ Fe = 𝟭 RA := by
      refine CategoryTheory.Functor.ext hGF_obj ?_
      intro x y f
      have hxy : x = y := hRA.eq_of_hom f
      obtain rfl := hxy
      have hf : f = 𝟙 x := @Subsingleton.elim _ (hRA.subsingleton x x) f (𝟙 x)
      subst hf
      simp
    have hFe : Fe.IsEquivalence :=
      CategoryTheory.Functor.IsEquivalence.mk' FeInv (eqToIso hFG.symm) (eqToIso hGF)
    have hFR : FR.IsEquivalence := by
      change (R.equiv a).IsEquivalence
      exact R.isEquivalence a
    have hG : G.IsEquivalence := inferInstance
    change Fcmp.IsEquivalence
    have hFGiso : Fcmp ≅ G := by
      refine NatIso.ofComponents (fun x => ?_) ?_
      · obtain ⟨⟨x0⟩⟩ := x
        let y : R.space.obj a := e.hom.app a x0
        let r : CategoricalPullback P B := (R.equiv a).obj ⟨⟨y⟩⟩
        let z : CategoricalPullback P B :=
          { fst := (q₀.app ⟨a⟩).toFunctor.obj ⟨⟨x0⟩⟩
            snd := ⟨⟨x0 ≫ h₀⟩⟩
            iso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩)).app ⟨⟨x0⟩⟩ }
        have hGobj : G.obj ⟨⟨x0⟩⟩ = r := by
          rw [CategoryTheory.Functor.comp_obj]
          change FR.obj (Fe.obj ⟨⟨x0⟩⟩) = r
          rw [hFe_obj ⟨⟨x0⟩⟩]
          have hx0 : eA ⟨⟨x0⟩⟩ = x0 := by
            rw [← schemePt_eq_mk (T := A) (d := a) x0]
            exact objEquiv_schemePt x0
          rw [hx0]
          exact SpaceRep.bicategoricalEquivalence_hom_app_obj R a ⟨⟨y⟩⟩
        have hFcmp_obj : Fcmp.obj ⟨⟨x0⟩⟩ = z := by
          dsimp only [Fcmp, z]
          rfl
        rw [hGobj, hFcmp_obj]
        have hcommx : r.snd = ⟨⟨x0 ≫ h₀⟩⟩ := hcomm a x0
        refine CategoricalPullback.mkIso (x := z) (y := r) (Iso.refl z.fst)
          (eqToIso hcommx.symm) ?_
        dsimp only [z]
        rw [hcomm_iso a ⟨⟨x0⟩⟩]
        simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, eqToIso.hom]
        rw [Category.assoc]
        have hcancel : B.map (eqToHom (hcomm a x0)) ≫
            B.map (eqToHom (hcomm a x0).symm) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp]
          simp
        rw [hcancel, Category.comp_id]
      · intro x y f
        have hxy : x = y := hXA.eq_of_hom f
        obtain rfl := hxy
        have hf : f = 𝟙 x := @Subsingleton.elim _ (hXA.subsingleton x x) f (𝟙 x)
        rw [hf]
        simp
    exact CategoryTheory.Functor.isEquivalence_of_iso hFGiso.symm
  refine ⟨q₀, c₀, hcomparison, ?_⟩
  intro W x
  let a : Scheme.{0}ᵒᵖ := op W
  let y : R.space.obj a := e.hom.app a x
  let r : CategoricalPullback (p.app ⟨a⟩).toFunctor (b.app ⟨a⟩).toFunctor :=
    (R.equiv a).obj ⟨⟨y⟩⟩
  let z : CategoricalPullback (p.app ⟨a⟩).toFunctor (b.app ⟨a⟩).toFunctor :=
    { fst := (q₀.app ⟨a⟩).toFunctor.obj ⟨⟨x⟩⟩
      snd := ⟨⟨x ≫ h₀⟩⟩
      iso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c₀ ⟨a⟩)).app ⟨⟨x⟩⟩ }
  change R.pointOf z = y
  have hzr : Nonempty (z ≅ R.objOf y) := by
    rw [SpaceRep.objOf_eq R y]
    change Nonempty (z ≅ r)
    have hcommx : r.snd = ⟨⟨x ≫ h₀⟩⟩ := hcomm a x
    refine ⟨CategoricalPullback.mkIso (x := z) (y := r) (Iso.refl z.fst)
      (eqToIso hcommx.symm) ?_⟩
    dsimp only [z]
    rw [hcomm_iso a ⟨⟨x⟩⟩]
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, eqToIso.hom]
    rw [Category.assoc]
    have hcancel : (b.app ⟨a⟩).toFunctor.map (eqToHom (hcomm a x)) ≫
        (b.app ⟨a⟩).toFunctor.map (eqToHom (hcomm a x).symm) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      simp
    rw [hcancel, Category.comp_id]
  calc
    R.pointOf z = R.pointOf (R.objOf y) :=
      (SpaceRep.pointOf_eq_iff (R := R)).2 hzr
    _ = y := SpaceRep.pointOf_objOf R y

end HodgeAtoms.Stack
