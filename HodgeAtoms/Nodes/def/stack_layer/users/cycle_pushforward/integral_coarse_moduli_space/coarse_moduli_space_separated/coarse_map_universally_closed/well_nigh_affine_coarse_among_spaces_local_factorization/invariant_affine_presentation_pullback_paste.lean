module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Pasting a scheme pullback over an algebraic space with a 2-cartesian pullback: if `P`
maps to `V` and to `VA` are pointwise jointly universal over `A`, and `l : P -> W'` is a lift
of the resulting cone to the 2-cartesian pullback `W'`, then the square of `l`, `pV`, `fst`
and `v` is 2-cartesian. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization_invariant_affine_presentation_pullback_paste"]
theorem presentationPullbackPaste
    (W W' : StackInGroupoids.{u})
    (V VA P : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (a : yoneda.obj VA ⟶ A.obj)
    (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (pV : P ⟶ V) (pVA : P ⟶ VA)
    (hpt : ∀ (T : Scheme.{u}) (x : T ⟶ V) (y : T ⟶ VA),
        pt A.obj (((v.vcomp h).app ⟨op T⟩).toFunctor.obj
            (ULift.up (Discrete.mk x))) = a.app (op T) y →
        ∃! t : T ⟶ P, t ≫ pV = x ∧ t ≫ pVA = y)
    (l : StackInGroupoids.Hom (schemeStack P) W')
    (hlfst : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (l.vcomp fst)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).vcomp v)))
    (hlsnd : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ (schemeStack VA).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (l.vcomp snd)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pVA)))) :
    HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) l
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v := by
  classical
  obtain ⟨cellW, hlift⟩ := hCart.exists_lift_isEquivalence
  have keyVA : ∀ (T : Scheme.{u}) (px : T ⟶ P),
      pt (yoneda.obj VA) ((snd.app ⟨op T⟩).toFunctor.obj
        ((l.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk px)))) = px ≫ pVA := by
    intro T px
    have h := Discrete.eq_of_hom
      ((Pseudofunctor.StrongTrans.isoApp hlsnd.some ⟨op T⟩).hom.toNatTrans.app
        (ULift.up (Discrete.mk px)))
    exact h
  have keyA : ∀ (T : Scheme.{u}) (px : T ⟶ P),
      pt A.obj (((v.vcomp h).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (px ≫ pV)))) = a.app (op T) (px ≫ pVA) := by
    intro T px
    have e1 := Discrete.eq_of_hom ((h.app ⟨op T⟩).toFunctor.map
      ((Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨op T⟩).hom.toNatTrans.app
        (ULift.up (Discrete.mk px))))
    have e2 := Discrete.eq_of_hom
      ((Pseudofunctor.StrongTrans.isoApp cellW ⟨op T⟩).hom.toNatTrans.app
        ((l.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk px))))
    have e3 := Discrete.eq_of_hom
      (((HodgeAtoms.Stack.ofPresheafHom a).app ⟨op T⟩).toFunctor.map
        ((Pseudofunctor.StrongTrans.isoApp hlsnd.some ⟨op T⟩).hom.toNatTrans.app
          (ULift.up (Discrete.mk px))))
    exact e1.symm.trans (e2.trans e3)
  refine ⟨{ apex := (schemeStack P).toSchPseudofunctor
            fst := l
            snd := HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)
            comm := hlfst.some
            isGroupoidValued_source := W'.isGroupoid
            isGroupoidValued_target := W.isGroupoid
            isGroupoidValued_base := (schemeStack V).isGroupoid
            isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  intro b
  constructor
  · exact ⟨fun _ => Discrete.hom_eq⟩
  · refine ⟨fun {x y} k => ?_⟩
    set px : b.unop ⟶ P := x.down.as with hpxdef
    set py : b.unop ⟶ P := y.down.as with hpydef
    have hv1 : px ≫ pV = py ≫ pV := Discrete.eq_of_hom k.snd
    have hv2 : px ≫ pVA = py ≫ pVA := by
      have h := Discrete.eq_of_hom ((snd.app ⟨b⟩).toFunctor.map k.fst)
      have h' : pt (yoneda.obj VA) ((snd.app ⟨op b.unop⟩).toFunctor.obj
            ((l.app ⟨op b.unop⟩).toFunctor.obj (ULift.up (Discrete.mk px)))) =
          pt (yoneda.obj VA) ((snd.app ⟨op b.unop⟩).toFunctor.obj
            ((l.app ⟨op b.unop⟩).toFunctor.obj (ULift.up (Discrete.mk py)))) := h
      rw [keyVA b.unop px, keyVA b.unop py] at h'
      exact h'
    have hA : pt A.obj (((v.vcomp h).app ⟨op b.unop⟩).toFunctor.obj
          (ULift.up (Discrete.mk (px ≫ pV)))) = a.app (op b.unop) (py ≫ pVA) := by
      rw [keyA b.unop px, hv2]
    obtain ⟨t, -, huniq⟩ := hpt b.unop (px ≫ pV) (py ≫ pVA) hA
    have hpx : px = t := huniq px ⟨rfl, hv2⟩
    have hpy : py = t := huniq py ⟨hv1.symm, rfl⟩
    have hxy : x = y := by
      apply ULift.ext
      apply Discrete.ext
      exact hpx.trans hpy.symm
    subst hxy
    have hkfst : k.fst = 𝟙 ((l.app ⟨b⟩).toFunctor.obj x) := by
      haveI : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.IsEquivalence :=
        hlift b
      haveI : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.Faithful :=
        CategoryTheory.Functor.IsEquivalence.faithful
      apply CategoryTheory.Functor.Faithful.map_injective
        (F := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor)
      have hkw := k.w
      have hsnd : k.snd = 𝟙 _ := Discrete.hom_eq
      rw [hsnd] at hkw
      simp only [CategoryTheory.Functor.map_id, Category.comp_id] at hkw
      have hkfstW : (fst.app ⟨b⟩).toFunctor.map k.fst =
          𝟙 ((fst.app ⟨b⟩).toFunctor.obj ((l.app ⟨b⟩).toFunctor.obj x)) :=
        (Iso.cancel_iso_hom_right _ _
          ((Cat.Hom.toNatIso
            (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app x)).mp
          (hkw.trans (Category.id_comp _).symm)
      apply Limits.CategoricalPullback.hom_ext
      · show (fst.app ⟨b⟩).toFunctor.map k.fst =
          (fst.app ⟨b⟩).toFunctor.map (𝟙 ((l.app ⟨b⟩).toFunctor.obj x))
        rw [CategoryTheory.Functor.map_id]
        exact hkfstW
      · show (snd.app ⟨b⟩).toFunctor.map k.fst =
          (snd.app ⟨b⟩).toFunctor.map (𝟙 ((l.app ⟨b⟩).toFunctor.obj x))
        rw [CategoryTheory.Functor.map_id]
        exact Discrete.hom_eq
    refine ⟨𝟙 x, ?_⟩
    rw [CategoryTheory.Functor.map_id]
    apply Limits.CategoricalPullback.hom_ext
    · exact hkfst.symm
    · exact Discrete.hom_eq.symm
  · refine ⟨fun z => ?_⟩
    set xV : b.unop ⟶ V := z.snd.down.as with hxV
    set yVA : b.unop ⟶ VA := ((snd.app ⟨b⟩).toFunctor.obj z.fst).down.as with hyVA
    have hAeq : pt A.obj (((v.vcomp h).app ⟨op b.unop⟩).toFunctor.obj
          (ULift.up (Discrete.mk xV))) = a.app (op b.unop) yVA := by
      have e1 := Discrete.eq_of_hom ((h.app ⟨op b.unop⟩).toFunctor.map z.iso.hom)
      have e2 := Discrete.eq_of_hom
        ((Pseudofunctor.StrongTrans.isoApp cellW ⟨op b.unop⟩).hom.toNatTrans.app z.fst)
      exact e1.symm.trans e2
    obtain ⟨t, ht, -⟩ := hpt b.unop xV yVA hAeq
    set xP : (schemeStack P).toSchPseudofunctor.obj ⟨b⟩ :=
      ULift.up (Discrete.mk t) with hxP
    have hvobj : (v.app ⟨b⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).app ⟨b⟩).toFunctor.obj xP) =
        (v.app ⟨b⟩).toFunctor.obj z.snd :=
      congrArg (fun q => (v.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk q))) ht.1
    set isoW : (fst.app ⟨b⟩).toFunctor.obj ((l.app ⟨b⟩).toFunctor.obj xP) ≅
        (fst.app ⟨b⟩).toFunctor.obj z.fst :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app xP).trans
        ((eqToIso hvobj).trans z.iso.symm) with hisoW
    set isoVA : (snd.app ⟨b⟩).toFunctor.obj ((l.app ⟨b⟩).toFunctor.obj xP) ≅
        (snd.app ⟨b⟩).toFunctor.obj z.fst :=
      eqToIso (by
        apply ULift.ext
        apply Discrete.ext
        exact (keyVA b.unop t).trans ht.2) with hisoVA
    set isoPB : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.obj
          ((l.app ⟨b⟩).toFunctor.obj xP) ≅
        ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
          (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.obj z.fst :=
      Limits.CategoricalPullback.mkIso isoW isoVA Discrete.hom_eq with hisoPB
    haveI : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.IsEquivalence :=
      hlift b
    haveI : ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.Full :=
      CategoryTheory.Functor.IsEquivalence.full
    obtain ⟨φW, hφW⟩ := CategoryTheory.Functor.Full.map_surjective (F :=
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor) isoPB.hom
    haveI : IsIso (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor.map φW) := by
      rw [hφW]
      infer_instance
    have hφiso : IsIso φW := CategoryTheory.isIso_of_reflects_iso φW
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW).app ⟨b⟩).toFunctor
    have hVobj : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).app ⟨b⟩).toFunctor.obj xP =
        z.snd := by
      apply ULift.ext
      apply Discrete.ext
      exact ht.1
    set isoV : ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)).app ⟨b⟩).toFunctor.obj xP ≅
        z.snd :=
      eqToIso hVobj with hisoV
    refine ⟨xP, ⟨Limits.CategoricalPullback.mkIso (@asIso _ _ _ _ φW hφiso) isoV ?_⟩⟩
    have hφfst : (fst.app ⟨b⟩).toFunctor.map φW = isoW.hom := by
      have h := congrArg (fun ψ => ψ.fst) hφW
      rw [hisoPB] at h
      exact h
    have e2 : (v.app ⟨b⟩).toFunctor.map isoV.hom = eqToHom hvobj := by
      rw [hisoV, CategoryTheory.eqToIso.hom hVobj]
      exact CategoryTheory.eqToHom_map (v.app ⟨b⟩).toFunctor hVobj
    have key : isoW.hom ≫ z.iso.hom =
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app xP).hom ≫
          (v.app ⟨b⟩).toFunctor.map isoV.hom := by
      have ht1 := CategoryTheory.Iso.trans_hom
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app xP)
        ((eqToIso hvobj).trans z.iso.symm)
      have ht2 := CategoryTheory.Iso.trans_hom (eqToIso hvobj) z.iso.symm
      have step1 : isoW.hom ≫ z.iso.hom =
          ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app xP).hom ≫
            eqToHom hvobj := by
        rw [hisoW, ht1, ht2, CategoryTheory.Iso.symm_hom, CategoryTheory.eqToIso.hom]
        exact (CategoryTheory.Category.assoc _ _ _).trans
          ((congrArg (fun f => _ ≫ f) (CategoryTheory.Category.assoc _ _ _)).trans
            ((congrArg (fun f => _ ≫ f)
              (congrArg (fun f => _ ≫ f) (CategoryTheory.Iso.inv_hom_id z.iso))).trans
              (congrArg (fun f => _ ≫ f) (CategoryTheory.Category.comp_id _))))
      refine step1.trans ?_
      exact congrArg
        (fun f => ((Cat.Hom.toNatIso
          (Pseudofunctor.StrongTrans.isoApp hlfst.some ⟨b⟩)).app xP).hom ≫ f) e2.symm
    show (fst.app ⟨b⟩).toFunctor.map (@asIso _ _ _ _ φW hφiso).hom ≫ z.iso.hom = _ ≫ _
    rw [show (@asIso _ _ _ _ φW hφiso).hom = φW from rfl, hφfst]
    exact key

end HodgeAtoms.Stack
