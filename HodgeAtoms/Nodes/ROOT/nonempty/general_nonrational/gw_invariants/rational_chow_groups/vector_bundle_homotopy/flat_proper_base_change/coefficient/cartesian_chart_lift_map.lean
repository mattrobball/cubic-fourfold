module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem cartesianChartLift_map_isClosed_of_rep
    {WT B1 TB1 X' : StackInGroupoids.{u}}
    {M : WT.Hom B1} {sndB1 : B1.Hom X'} {Ehom : WT.Hom TB1} {piTB1 : TB1.Hom B1}
    {L : WT.Hom X'}
    (e1 : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (Ehom.vcomp piTB1) M)
    (e2 : @CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (M.vcomp sndB1) L)
    (hrep : IsRepresentableWith
      (fun {_} {_} q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      (Ehom.vcomp piTB1))
    (hsnd : IsClosedImmersion sndB1) :
    @IsClosedImmersion WT X' L := by
  have hMclosed : IsClosedImmersion M := isRepresentableWith_of_iso e1 hrep
  have hcomp : IsClosedImmersion (M.vcomp sndB1) :=
    closedImmersionCompositionOnStacks M sndB1 hMclosed hsnd
  exact isRepresentableWith_of_iso e2 hcomp

private theorem cartesianChartLift_map_equiv {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : IntegralClosedSubstack X) (T : IntegralClosedSubstack Y') :
  let fstWT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left)
  let sndWT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left)
  let inclW' : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let inclT' : T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (T.W.inclusionOver Y').left
  let pp' : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gg' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let eL : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      ((fstWT.vcomp (W.W.inclusionOver X).left).vcomp p.left)
      ((sndWT.vcomp (T.W.inclusionOver Y').left).vcomp g.left) :=
    (α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
        gg').symm;
  let sndB1 : StackInGroupoids.Hom (twoFibreProductStack inclW' g'.left)
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclW' g'.left;
  let sndX' : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X Y'.X :=
    (StackOver.twoFibreProductSnd p g).left;
  let piTB1 : StackInGroupoids.Hom
      (twoFibreProductStack inclT' (sndB1.vcomp sndX'))
      (twoFibreProductStack inclW' g'.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} inclT' (sndB1.vcomp sndX');
    ∃ (M : StackInGroupoids.Hom
        (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg'))
        (twoFibreProductStack inclW' g'.left))
      (e : Bicategory.Equivalence
        (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor
        (twoFibreProductStack inclT' (sndB1.vcomp sndX')).toSchPseudofunctor),
      Nonempty (@CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
          (e.hom.vcomp piTB1) M) ∧
        Nonempty (@CategoryTheory.Iso _ CategoryTheory.Pseudofunctor.StrongTrans.homCategory
          (M.vcomp sndB1)
          (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
            (fstWT.vcomp (W.W.inclusionOver X).left)
            (sndWT.vcomp (T.W.inclusionOver Y').left) eL)) := by
  classical
  obtain ⟨g'l, g'r, g'w⟩ := g'
  dsimp only at hg'proj ⊢
  subst hg'proj
  set fstWT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hfstWT
  set sndWT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hsndWT
  let inclW' : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let inclT' : T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (T.W.inclusionOver Y').left
  let pp' : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gg' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let eL : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      ((fstWT.vcomp (W.W.inclusionOver X).left).vcomp p.left)
      ((sndWT.vcomp (T.W.inclusionOver Y').left).vcomp g.left) :=
    (α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
        gg').symm
  let L : StackInGroupoids.Hom
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
    (fstWT.vcomp (W.W.inclusionOver X).left)
    (sndWT.vcomp (T.W.inclusionOver Y').left) eL
  have hinclWclosed : IsClosedImmersion (W.W.inclusionOver X).left :=
    W.W.isClosedImmersion
  have hinclTclosed : IsClosedImmersion (T.W.inclusionOver Y').left :=
    T.W.isClosedImmersion
  let fstpg : StackInGroupoids.Hom (StackOver.twoFibreProduct p g).X X.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left
  set sndB1 : StackInGroupoids.Hom
      (twoFibreProductStack (W.W.inclusionOver X).left fstpg)
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (W.W.inclusionOver X).left fstpg with hsndB1
  let eM : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      (fstWT.vcomp (W.W.inclusionOver X).left) (L.vcomp fstpg) :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst p.left g.left _ _ eL).symm
  let M := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (W.W.inclusionOver X).left
    fstpg fstWT L eM
  set sndX' := (StackOver.twoFibreProductSnd p g).left with hsndX'
  set piTB1 : StackInGroupoids.Hom
      (twoFibreProductStack (T.W.inclusionOver Y').left (sndB1.vcomp sndX'))
      (twoFibreProductStack (W.W.inclusionOver X).left fstpg) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (T.W.inclusionOver Y').left (sndB1.vcomp sndX') with hpiTB1
  let sndpgE := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left g.left
  let sndX'' : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
      Y'.X.toSchPseudofunctor := sndX'
  let eE1 : (sndWT ≫ inclT') ≅ (L ≫ sndpgE) :=
    (TauCeti.Stack.twoFiberProduct.liftCompSnd p.left g.left _ _ eL).symm
  let sndX'' : (StackOver.twoFibreProduct p g).X.toSchPseudofunctor ⟶
      Y'.X.toSchPseudofunctor := sndX'
  let eE2 : (L ≫ sndpgE) ≅ ((M ≫ sndB1) ≫ sndX'') :=
    Bicategory.whiskerRightIso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ eM).symm sndX''
  let sndB1' : (twoFibreProductStack (W.W.inclusionOver X).left fstpg).toSchPseudofunctor ⟶
      (StackOver.twoFibreProduct p g).X.toSchPseudofunctor := sndB1
  let eE3 : ((M ≫ sndB1') ≫ sndX'') ≅ (M ≫ (sndB1' ≫ sndX'')) :=
    α_ M sndB1' sndX''
  let eE : (sndWT ≫ inclT') ≅ (M ≫ (sndB1 ≫ sndX'')) :=
    eE1 ≪≫ eE2 ≪≫ eE3
  let Ehom := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (T.W.inclusionOver Y').left
    (sndB1.vcomp sndX') sndWT M eE
  have hEeq : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (Ehom.app a).toFunctor.IsEquivalence := by
    intro a
    let F := (Ehom.app a).toFunctor
    have heL : ∀ x : (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor.obj a,
        ((F.obj x).snd.snd).iso.hom = x.iso.hom := fun x => by
      change 𝟙 _ ≫ x.iso.hom ≫ 𝟙 _ = x.iso.hom
      simp only [Category.id_comp]
      exact congrArg (x.iso.hom ≫ ·) rfl |>.trans (by erw [Category.comp_id])
    have heM : ∀ x : (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor.obj a,
        ((F.obj x).snd).iso.hom = 𝟙 ((inclW'.app a).toFunctor.obj x.fst) := fun _ => by
      change 𝟙 _ = 𝟙 _
      rfl
    have heE : ∀ x : (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor.obj a,
        (F.obj x).iso.hom = 𝟙 ((inclT'.app a).toFunctor.obj x.snd) := fun x => by
      let y0 := (inclT'.app a).toFunctor.obj x.snd
      change 𝟙 y0 ≫ 𝟙 y0 ≫ 𝟙 y0 = 𝟙 y0
      rw [Category.id_comp, Category.id_comp]
    have : F.Faithful := ⟨fun {x y} {f₁ f₂} hf =>
      Limits.CategoricalPullback.hom_ext
        (congrArg (fun m => m.snd.fst) hf)
        (congrArg (fun m => m.fst) hf)⟩
    have : F.Full := ⟨fun {x y} k => by
      have hk1 : (inclW'.app a).toFunctor.map k.snd.fst = k.snd.snd.fst := by
        have h := k.snd.w
        erw [heM y, heM x, Category.comp_id, Category.id_comp] at h
        exact h
      have hk2 : (inclT'.app a).toFunctor.map k.fst = k.snd.snd.snd := by
        have h := k.w
        erw [heE y, heE x, Category.comp_id, Category.id_comp] at h
        exact h
      have hkw : (pp'.app a).toFunctor.map ((inclW'.app a).toFunctor.map k.snd.fst) ≫ y.iso.hom =
          x.iso.hom ≫ (gg'.app a).toFunctor.map ((inclT'.app a).toFunctor.map k.fst) := by
        have h := k.snd.snd.w
        erw [heL y, heL x] at h
        erw [hk1, hk2]
        exact h
      refine ⟨⟨k.snd.fst, k.fst, hkw⟩, ?_⟩
      apply Limits.CategoricalPullback.hom_ext
      · rfl
      · apply Limits.CategoricalPullback.hom_ext
        · rfl
        · apply Limits.CategoricalPullback.hom_ext
          · exact hk1
          · exact hk2⟩
    refine (Functor.isEquivalence_iff_essImage_of_full_of_faithful F).2 ?_
    ext z
    refine iff_of_true ?_ trivial
    let w := z.snd.fst
    let t := z.fst
    let δ : ((pp'.app a).toFunctor.obj ((inclW'.app a).toFunctor.obj w)) ≅
        ((gg'.app a).toFunctor.obj ((inclT'.app a).toFunctor.obj t)) :=
      (pp'.app a).toFunctor.mapIso z.snd.iso ≪≫ z.snd.snd.iso ≪≫
        ((gg'.app a).toFunctor.mapIso z.iso).symm
    let u : (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor.obj a :=
      ⟨w, t, δ⟩
    let isoInner : (F.obj u).snd.snd ≅ z.snd.snd :=
      Limits.CategoricalPullback.mkIso z.snd.iso z.iso (by
        erw [heL u]
        change (pp'.app a).toFunctor.map z.snd.iso.hom ≫ z.snd.snd.iso.hom =
          ((pp'.app a).toFunctor.map z.snd.iso.hom ≫ z.snd.snd.iso.hom ≫
            (gg'.app a).toFunctor.map z.iso.inv) ≫ (gg'.app a).toFunctor.map z.iso.hom
        erw [Category.assoc, Category.assoc,
          Iso.inv_hom_id ((gg'.app a).toFunctor.mapIso z.iso), Category.comp_id]
        rfl)
    let isoMid : (F.obj u).snd ≅ z.snd :=
      Limits.CategoricalPullback.mkIso (Iso.refl w) isoInner (by
        erw [heM u]
        change (inclW'.app a).toFunctor.map (𝟙 w) ≫ z.snd.iso.hom = 𝟙 _ ≫ z.snd.iso.hom
        exact (congrArg (· ≫ z.snd.iso.hom) ((inclW'.app a).toFunctor.map_id w)))
    let isoOuter : F.obj u ≅ z :=
      Limits.CategoricalPullback.mkIso (Iso.refl t) isoMid (by
        erw [heE u]
        change (inclT'.app a).toFunctor.map (𝟙 t) ≫ z.iso.hom = 𝟙 _ ≫ z.iso.hom
        exact (congrArg (· ≫ z.iso.hom) ((inclT'.app a).toFunctor.map_id t)))
    exact ⟨u, ⟨isoOuter⟩⟩
  let e : Bicategory.Equivalence
      (twoFibreProductStack (inclW'.vcomp pp') (inclT'.vcomp gg')).toSchPseudofunctor
      (twoFibreProductStack inclT' (sndB1.vcomp sndX')).toSchPseudofunctor :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ Ehom hEeq
  exact ⟨M, e,
    ⟨by
      have heh : e.hom = Ehom := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom Ehom
      exact (eqToIso (congrArg (fun t => t.vcomp piTB1) heh)) ≪≫
        TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ eE⟩,
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ eM⟩⟩

private theorem cartesianChartLift_map_isClosed {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : IntegralClosedSubstack X) (T : IntegralClosedSubstack Y') :
  let fstWT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left)
  let sndWT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left)
  let inclW' : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let inclT' : T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (T.W.inclusionOver Y').left
  let pp' : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gg' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let eL : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      ((fstWT.vcomp (W.W.inclusionOver X).left).vcomp p.left)
      ((sndWT.vcomp (T.W.inclusionOver Y').left).vcomp g.left) :=
    (α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
        gg').symm;
    @IsClosedImmersion
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X
      (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        (fstWT.vcomp (W.W.inclusionOver X).left)
        (sndWT.vcomp (T.W.inclusionOver Y').left) eL) := by
  classical
  set fstWT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hfstWT
  set sndWT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hsndWT
  let inclW' : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let inclT' : T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (T.W.inclusionOver Y').left
  let pp' : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gg' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let eL : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      ((fstWT.vcomp (W.W.inclusionOver X).left).vcomp p.left)
      ((sndWT.vcomp (T.W.inclusionOver Y').left).vcomp g.left) :=
    (α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
        gg').symm
  let L : StackInGroupoids.Hom
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
    (fstWT.vcomp (W.W.inclusionOver X).left)
    (sndWT.vcomp (T.W.inclusionOver Y').left) eL
  show @IsClosedImmersion
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X L
  have hinclWclosed : IsClosedImmersion (W.W.inclusionOver X).left :=
    W.W.isClosedImmersion
  have hinclTclosed : IsClosedImmersion (T.W.inclusionOver Y').left :=
    T.W.isClosedImmersion
  set B1 := twoFibreProductStack (W.W.inclusionOver X).left g'.left with hB1
  set fstB1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (W.W.inclusionOver X).left g'.left with hfstB1
  set sndB1 : StackInGroupoids.Hom
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left)
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (W.W.inclusionOver X).left g'.left with hsndB1
  have hsndB1closed : @IsClosedImmersion
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left)
      (StackOver.twoFibreProduct p g).X sndB1 := by
    change @IsClosedImmersion
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left)
      (StackOver.twoFibreProduct p g).X
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (W.W.inclusionOver X).left g'.left)
    exact twoFibreProductSnd_isClosedImmersion _ _ hinclWclosed
  have eM : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      (fstWT.vcomp (W.W.inclusionOver X).left) (L.vcomp g'.left) := by
    rw [hg'proj]
    exact (TauCeti.Stack.twoFiberProduct.liftCompFst p.left g.left _ _ eL).symm
  let M := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (W.W.inclusionOver X).left
    g'.left fstWT L eM
  set sndX' := (StackOver.twoFibreProductSnd p g).left with hsndX'
  set TB1 := twoFibreProductStack (T.W.inclusionOver Y').left
    (sndB1.vcomp sndX') with hTB1
  set piTB1 : StackInGroupoids.Hom
      (twoFibreProductStack (T.W.inclusionOver Y').left (sndB1.vcomp sndX'))
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (T.W.inclusionOver Y').left (sndB1.vcomp sndX') with hpiTB1
  set fstTB1 := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (T.W.inclusionOver Y').left (sndB1.vcomp sndX') with hfstTB1
  have hpiClosed : @IsClosedImmersion
      (twoFibreProductStack (T.W.inclusionOver Y').left (sndB1.vcomp sndX'))
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left) piTB1 := by
    change @IsClosedImmersion
      (twoFibreProductStack (T.W.inclusionOver Y').left (sndB1.vcomp sndX'))
      (twoFibreProductStack (W.W.inclusionOver X).left g'.left)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (T.W.inclusionOver Y').left (sndB1.vcomp sndX'))
    exact twoFibreProductSnd_isClosedImmersion _ _ hinclTclosed
  obtain ⟨M, e, ⟨e1⟩, ⟨e2⟩⟩ := cartesianChartLift_map_equiv p g g' hg'proj W T
  exact cartesianChartLift_map_isClosed_of_rep e1 e2
    (IsRepresentableWith.comp_equivalence e hpiClosed) hsndB1closed


/-- The comparison map `W ×_Y T ⟶ X ×_Y Y'` induced by the inclusions of
`W` and `T`: it is the lift of those inclusions to the fibre product, a
closed immersion and fibrewise fully faithful, compatible with the two
projections of `X ×_Y Y'`. Step of `cartesian_chart_lift_package`. -/
@[blueprint "cartesian_chart_lift_map"]
theorem cartesianChartLift_map {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (W : IntegralClosedSubstack X) (T : IntegralClosedSubstack Y') :
    ∃ (L : StackInGroupoids.Hom
        (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left))
        (StackOver.twoFibreProduct p g).X),
      L = TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
            (W.W.inclusionOver X).left)
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((W.W.inclusionOver X).left.vcomp p.left)
          ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
            (T.W.inclusionOver Y').left)
        ((α_
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left))
            (W.W.inclusionOver X).left
            p.left) ≪≫
          TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left) ≪≫
          (α_
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
              ((W.W.inclusionOver X).left.vcomp p.left)
              ((T.W.inclusionOver Y').left.vcomp g.left))
            (show T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor from
              (T.W.inclusionOver Y').left)
            g.left).symm) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
          (L.vcomp g'.left)
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
            (W.W.inclusionOver X).left)) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
          (L.vcomp (StackOver.twoFibreProductSnd p g).left)
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            ((W.W.inclusionOver X).left.vcomp p.left)
            ((T.W.inclusionOver Y').left.vcomp g.left)).vcomp
            (T.W.inclusionOver Y').left)) ∧
      IsClosedImmersion L ∧
      (∀ U : Scheme.{u}, Nonempty ((L.app ⟨op U⟩).toFunctor.FullyFaithful)) := by
  classical
  set fstWT := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hfstWT
  set sndWT := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
    ((W.W.inclusionOver X).left.vcomp p.left)
    ((T.W.inclusionOver Y').left.vcomp g.left) with hsndWT
  let inclW' : W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor :=
    (W.W.inclusionOver X).left
  let inclT' : T.W.toStack.toSchPseudofunctor ⟶ Y'.X.toSchPseudofunctor :=
    (T.W.inclusionOver Y').left
  let pp' : X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := p.left
  let gg' : Y'.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor := g.left
  let eL : @CategoryTheory.Iso _
      (CategoryTheory.Pseudofunctor.StrongTrans.homCategory)
      ((fstWT.vcomp (W.W.inclusionOver X).left).vcomp p.left)
      ((sndWT.vcomp (T.W.inclusionOver Y').left).vcomp g.left) :=
    (α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
        gg').symm
  let L : StackInGroupoids.Hom
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left g.left
    (fstWT.vcomp (W.W.inclusionOver X).left)
    (sndWT.vcomp (T.W.inclusionOver Y').left) eL
  have mod1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (L.vcomp g'.left)
      (fstWT.vcomp (W.W.inclusionOver X).left)) := by
    rw [hg'proj]
    exact ⟨(TauCeti.Stack.twoFiberProduct.liftCompFst p.left g.left _ _ eL).hom.as⟩
  have mod2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (L.vcomp (StackOver.twoFibreProductSnd p g).left)
      (sndWT.vcomp (T.W.inclusionOver Y').left)) :=
    ⟨(TauCeti.Stack.twoFiberProduct.liftCompSnd p.left g.left _ _ eL).hom.as⟩
  have hff : ∀ U : Scheme.{u}, ((L.app ⟨op U⟩).toFunctor).FullyFaithful := by
    intro U
    have hffW := closedSubstack_inclusionOver_fullyFaithful X W.W (op U)
    have hffT := closedSubstack_inclusionOver_fullyFaithful Y' T.W (op U)
    show (TauCeti.Stack.twoFiberProduct.liftApp p.left g.left
      (fstWT.vcomp (W.W.inclusionOver X).left)
      (sndWT.vcomp (T.W.inclusionOver Y').left) eL ⟨op U⟩).FullyFaithful
    refine ⟨fun {x y} φ => ⟨hffW.preimage φ.fst, hffT.preimage φ.snd, ?_⟩, ?_, ?_⟩
    · simp only [TauCeti.Stack.twoFiberProduct.liftIso_hom,
        Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        Pseudofunctor.StrongTrans.associator_hom_as_app,
        Pseudofunctor.StrongTrans.associator_inv_as_app,
        TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
        Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Category.comp_id, Category.id_comp]
      show (p.left.app ⟨op U⟩).toFunctor.map
            (((W.W.inclusionOver X).left.app ⟨op U⟩).toFunctor.map
              (hffW.preimage φ.fst)) ≫ y.iso.hom =
          x.iso.hom ≫ (g.left.app ⟨op U⟩).toFunctor.map
            (((T.W.inclusionOver Y').left.app ⟨op U⟩).toFunctor.map
              (hffT.preimage φ.snd))
      have h1 : ((W.W.inclusionOver X).left.app ⟨op U⟩).toFunctor.map
            (hffW.preimage φ.fst) = φ.fst := hffW.map_preimage φ.fst
      have h2 : ((T.W.inclusionOver Y').left.app ⟨op U⟩).toFunctor.map
            (hffT.preimage φ.snd) = φ.snd := hffT.map_preimage φ.snd
      rw [h1]
      erw [h2]
      have hw := φ.w
      have hy : ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} p.left g.left
            (fstWT.vcomp (W.W.inclusionOver X).left)
            (sndWT.vcomp (T.W.inclusionOver Y').left) eL ⟨op U⟩).obj y).iso.hom =
          y.iso.hom := by
        show (eL.hom.as.app ⟨op U⟩).toNatTrans.app y = y.iso.hom
        show (((α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
gg').symm).hom.as.app ⟨op U⟩).toNatTrans.app y = y.iso.hom
        erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        simp [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Category.comp_id, Category.id_comp]
        erw [Category.comp_id, Category.id_comp]
      have hx : ((TauCeti.Stack.twoFiberProduct.liftApp.{u + 1, u} p.left g.left
            (fstWT.vcomp (W.W.inclusionOver X).left)
            (sndWT.vcomp (T.W.inclusionOver Y').left) eL ⟨op U⟩).obj x).iso.hom =
          x.iso.hom := by
        show (eL.hom.as.app ⟨op U⟩).toNatTrans.app x = x.iso.hom
        show (((α_
        fstWT
        inclW'
        p.left) ≪≫
      (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u}
        ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left) :
        fstWT ≫ inclW' ≫ pp' ≅ sndWT ≫ inclT' ≫ gg') ≪≫
      (α_
        sndWT
        (T.W.inclusionOver Y').left
gg').symm).hom.as.app ⟨op U⟩).toNatTrans.app x = x.iso.hom
        erw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        simp [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app,
          Pseudofunctor.StrongTrans.associator_inv_as_app,
          TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
          Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
          Category.comp_id, Category.id_comp]
        erw [Category.comp_id, Category.id_comp]
      rw [hy, hx] at hw
      exact hw
    · intro x y φ
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact hffW.map_preimage φ.fst
      · exact hffT.map_preimage φ.snd
    · intro x y ψ
      apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact hffW.preimage_map ψ.fst
      · exact hffT.preimage_map ψ.snd
  have hclosed : @IsClosedImmersion
      (twoFibreProductStack ((W.W.inclusionOver X).left.vcomp p.left)
        ((T.W.inclusionOver Y').left.vcomp g.left))
      (StackOver.twoFibreProduct p g).X L :=
    cartesianChartLift_map_isClosed p g g' hg'proj W T
  exact ⟨L, rfl, mod1, mod2, hclosed, fun U => ⟨hff U⟩⟩

end HodgeAtoms.Stack
