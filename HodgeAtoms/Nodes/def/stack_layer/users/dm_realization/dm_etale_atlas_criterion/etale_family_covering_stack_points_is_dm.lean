module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.AlgebraicGeometry.Sites.Pretopology
import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleCover
import TauCeti.AlgebraicGeometry.Limits.Coproduct
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Sites.Descent.IsStack
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

attribute [local instance] CategoryTheory.uliftCategory

private lemma isEmpty_of_sigmaι_eq {J : Type u} {W : J → Scheme.{u}}
    {Y : Scheme.{u}} {j₁ j₂ : J} (hne : j₁ ≠ j₂)
    {f₁ : Y ⟶ W j₁} {f₂ : Y ⟶ W j₂} (h : f₁ ≫ Sigma.ι W j₁ = f₂ ≫ Sigma.ι W j₂) :
    IsEmpty Y := by
  refine ⟨fun y => hne ?_⟩
  have hy : Sigma.ι W j₁ (f₁ y) = Sigma.ι W j₂ (f₂ y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h]
  exact (sigmaι_apply_mem_range_sigmaι_iff (f₁ y)).mp ⟨f₂ y, hy.symm⟩

private noncomputable def schemeStackMap' {W U : Scheme.{u}} (ι : W ⟶ U) :
    (schemeStack W).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
  Pseudofunctor.ofPresheafMap (yoneda.map ι)

private lemma exists_stack_glue_sigma {X : StackInGroupoids.{u}} {J : Type u}
    (W : J → Scheme.{u})
    (q : ∀ j, (schemeStack (W j)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) :
    ∃ p : (schemeStack (∐ W)).toSchPseudofunctor ⟶ X.toSchPseudofunctor,
      Nonempty (∀ j : J, (schemeStackMap' (Sigma.ι W j) ≫ p) ≅ q j) := by
  classical
  let U : Scheme.{u} := ∐ W
  let ι : ∀ j, W j ⟶ U := Sigma.ι W
  let xW : ∀ j, X.toSchPseudofunctor.obj (.mk (op (W j))) :=
    fun j => (StackInGroupoids.yonedaEquiv (W j) X).functor.obj (q j)
  let D : X.toSchPseudofunctor.DescentData ι :=
    { obj := xW
      hom := fun Y qY j₁ j₂ f₁ f₂ hf₁ hf₂ =>
        if h : j₁ = j₂ then
          eqToHom (by
            subst h
            have hf : f₁ = f₂ := (cancel_mono (ι j₁)).mp (hf₁.trans hf₂.symm)
            subst hf; rfl)
        else
          (Classical.choice (empty_fiber_iso_and_subsingleton X
            (isEmpty_of_sigmaι_eq h (hf₁.trans hf₂.symm)) _ _).1).hom
      pullHom_hom := fun Y' Y g qY qY' hq j₁ j₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂ => by
        by_cases h : j₁ = j₂
        · subst h
          have hf : f₁ = f₂ := (cancel_mono (ι j₁)).mp (hf₁.trans hf₂.symm)
          subst hf
          have hgf : gf₁ = gf₂ := hgf₁.symm.trans hgf₂
          subst hgf
          simp only [dite_eq_left, eqToHom_refl, Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
            CategoryTheory.Functor.map_id]
          erw [Category.id_comp]
          exact (Cat.Hom.toNatIso (Pseudofunctor.mapComp' X.toSchPseudofunctor
            f₁.op.toLoc g.op.toLoc gf₁.op.toLoc
              (by rw [← hgf₁, op_comp, Quiver.Hom.comp_toLoc]))).hom_inv_id_app (xW j₁)
        · have hE' : IsEmpty Y' :=
            isEmpty_of_sigmaι_eq h ((by rw [← hgf₁, Category.assoc, hf₁, hq] : gf₁ ≫ ι j₁ = qY').trans
              (by rw [← hgf₂, Category.assoc, hf₂, hq] : gf₂ ≫ ι j₂ = qY').symm)
          exact (empty_fiber_iso_and_subsingleton X hE' _ _).2.elim _ _
      hom_self := fun Y qY j g hg => by simp
      hom_comp := fun Y qY j₁ j₂ j₃ f₁ f₂ f₃ hf₁ hf₂ hf₃ => by
        by_cases h12 : j₁ = j₂
        · by_cases h23 : j₂ = j₃
          · subst h12; subst h23
            have h12f : f₁ = f₂ := (cancel_mono (ι j₁)).mp (hf₁.trans hf₂.symm)
            have h23f : f₂ = f₃ := (cancel_mono (ι j₁)).mp (hf₂.trans hf₃.symm)
            subst h12f; subst h23f; simp
          · have hE : IsEmpty Y := isEmpty_of_sigmaι_eq h23 (hf₂.trans hf₃.symm)
            exact (empty_fiber_iso_and_subsingleton X hE _ _).2.elim _ _
        · have hE : IsEmpty Y := isEmpty_of_sigmaι_eq h12 (hf₁.trans hf₂.symm)
          exact (empty_fiber_iso_and_subsingleton X hE _ _).2.elim _ _ }
  have hcov : Sieve.ofArrows W ι ∈ Scheme.fppfTopology U :=
    Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage U
      (sigmaOpenCover W).mem_grothendieckTopology
  have hEq : (X.toSchPseudofunctor.toDescentData ι).IsEquivalence :=
    X.toSchPseudofunctor.isEquivalence_toDescentData ι hcov
  let xU : X.toSchPseudofunctor.obj (.mk (op U)) :=
    (X.toSchPseudofunctor.toDescentData ι).objPreimage D
  let eU : (X.toSchPseudofunctor.toDescentData ι).obj xU ≅ D :=
    (X.toSchPseudofunctor.toDescentData ι).objObjPreimageIso D
  let p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv U X).inverse.obj xU
  have hα : ∀ j : J, (schemeStackMap' (ι j) ≫ p) ≅ q j := by
    intro j
    let lhs : (schemeStack (W j)).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      schemeStackMap' (ι j) ≫ p
    let eUj : ((X.toSchPseudofunctor.toDescentData ι).obj xU).obj j ≅ D.obj j :=
      { hom := eU.hom.hom j
        inv := eU.inv.hom j
        hom_inv_id := congrArg (fun f => f.hom j) eU.hom_inv_id
        inv_hom_id := congrArg (fun f => f.hom j) eU.inv_hom_id }
    have hev : (StackInGroupoids.yonedaEquiv (W j) X).functor.obj lhs ≅ xW j := by
      refine eqToIso ?_ ≪≫ eUj
      change (X.toSchPseudofunctor.map (𝟙 (W j) ≫ ι j).op.toLoc).toFunctor.obj xU =
        (X.toSchPseudofunctor.map (ι j).op.toLoc).toFunctor.obj xU
      rw [Category.id_comp]
    exact ((StackInGroupoids.yonedaEquiv (W j) X).unitIso.app lhs) ≪≫
      ((StackInGroupoids.yonedaEquiv (W j) X).inverse.mapIso hev) ≪≫
      ((StackInGroupoids.yonedaEquiv (W j) X).unitIso.app (q j)).symm
  exact ⟨p, ⟨hα⟩⟩

private noncomputable def spaceRepOpenLift {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q) :
    TauCeti.Stack.twoFiberProduct.{u + 1, u} q t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p t :=
  TauCeti.Stack.twoFiberProduct.lift p t
    (TauCeti.Stack.twoFiberProduct.fst q t ≫ schemeStackMap' ι)
    (TauCeti.Stack.twoFiberProduct.snd q t)
    (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst q t) α ≪≫
      TauCeti.Stack.twoFiberProduct.iso q t)

private lemma spaceRepOpenLift_iso_hom {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (b : Scheme.{u}ᵒᵖ)
    (k : CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) :
    (((spaceRepOpenLift ι p q t α).app ⟨b⟩).toFunctor.obj k).iso.hom =
      (α.hom.as.app ⟨b⟩).toNatTrans.app k.fst ≫ k.iso.hom := by
  change (TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u} p t
    (TauCeti.Stack.twoFiberProduct.fst q t ≫ schemeStackMap' ι)
    (TauCeti.Stack.twoFiberProduct.snd q t)
    (Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso (TauCeti.Stack.twoFiberProduct.fst q t) α ≪≫
      TauCeti.Stack.twoFiberProduct.iso q t) ⟨b⟩ k).hom = _
  simp [TauCeti.Stack.twoFiberProduct.liftIso, TauCeti.Stack.twoFiberProduct.iso]
  rfl

private noncomputable def spaceRepOpenMap {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t) :
    Rq.space ⟶ R.space :=
  let L := spaceRepOpenLift ι p q t α
  { app := fun b => TypeCat.ofHom fun x =>
      letI := R.isEquivalence b
      pt R.space ((R.equiv b).asEquivalence.inverse.obj
        ((L.app ⟨b⟩).toFunctor.obj ((Rq.equiv b).obj (show ULift.{u + 1} (Discrete (Rq.space.obj b)) from ⟨⟨x⟩⟩))))
    naturality := fun b b' u => by
      ext x
      have := R.isEquivalence b
      have := R.isEquivalence b'
      let F_b := ((Rq.equiv b ⋙ (L.app ⟨b⟩).toFunctor) ⋙ (R.equiv b).asEquivalence.inverse)
      let F_b' := ((Rq.equiv b' ⋙ (L.app ⟨b'⟩).toFunctor) ⋙ (R.equiv b').asEquivalence.inverse)
      let X_u := ((Pseudofunctor.ofPresheaf.{u + 1} Rq.space).map u.toLoc).toFunctor
      let Y_u := ((Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor
      let Qq := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q t u
      let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p t u
      have comp_iso : (X_u ⋙ F_b') ≅ (F_b ⋙ Y_u) := by
        apply Functor.fullyFaithfulCancelRight (R.equiv b')
        let lhs : ((X_u ⋙ F_b') ⋙ R.equiv b') ≅ (X_u ⋙ Rq.equiv b' ⋙ (L.app ⟨b'⟩).toFunctor) :=
          Functor.isoWhiskerRight (Functor.associator X_u _ _).symm (R.equiv b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft _ (R.equiv b').asEquivalence.counitIso ≪≫
            Functor.rightUnitor _ ≪≫
            Functor.associator X_u (Rq.equiv b') ((L.app ⟨b'⟩).toFunctor)
        let mid1 : (X_u ⋙ Rq.equiv b' ⋙ (L.app ⟨b'⟩).toFunctor) ≅
            (Rq.equiv b ⋙ Qq ⋙ (L.app ⟨b'⟩).toFunctor) :=
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (Rq.naturality u) _ ≪≫
            Functor.associator _ _ _
        let mid2 : (Rq.equiv b ⋙ Qq ⋙ (L.app ⟨b'⟩).toFunctor) ≅
            (Rq.equiv b ⋙ (L.app ⟨b⟩).toFunctor ⋙ Q) :=
          Functor.isoWhiskerLeft (Rq.equiv b) (Cat.Hom.toNatIso (L.naturality u.toLoc))
        let rhs : ((F_b ⋙ Y_u) ⋙ R.equiv b') ≅ (Rq.equiv b ⋙ (L.app ⟨b⟩).toFunctor ⋙ Q) :=
          Functor.associator F_b Y_u (R.equiv b') ≪≫
            Functor.isoWhiskerLeft F_b (R.naturality u) ≪≫
            (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight
              (Functor.associator _ _ _ ≪≫
                Functor.isoWhiskerLeft _ (R.equiv b).asEquivalence.counitIso ≪≫
                Functor.rightUnitor _) Q ≪≫
            Functor.associator _ _ _
        exact lhs ≪≫ mid1 ≪≫ mid2 ≪≫ rhs.symm
      exact hom_eq R.space (comp_iso.app (show ULift.{u + 1} (Discrete (Rq.space.obj b)) from ⟨⟨x⟩⟩)).hom }

private lemma spaceRepOpenMap_injective {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U) [IsOpenImmersion ι]
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t)
    (b : Scheme.{u}ᵒᵖ) (x₁ x₂ : Rq.space.obj b)
    (h : (spaceRepOpenMap ι p q t α R Rq).app b x₁ = (spaceRepOpenMap ι p q t α R Rq).app b x₂) :
    x₁ = x₂ := by
  let L := spaceRepOpenLift ι p q t α
  let ιStack := schemeStackMap' ι
  let mkR : R.space.obj b → (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
    fun x => ⟨⟨x⟩⟩
  let mkRq : Rq.space.obj b → (Pseudofunctor.ofPresheaf.{u + 1} Rq.space).obj ⟨b⟩ :=
    fun x => ⟨⟨x⟩⟩
  have := R.isEquivalence b
  have := Rq.isEquivalence b
  have hL_iso : (L.app ⟨b⟩).toFunctor.obj ((Rq.equiv b).obj (mkRq x₁)) ≅
      (L.app ⟨b⟩).toFunctor.obj ((Rq.equiv b).obj (mkRq x₂)) :=
    ((R.equiv b).asEquivalence.counitIso.app _).symm ≪≫
      (R.equiv b).mapIso (eqToIso (congrArg mkR h)) ≪≫
      ((R.equiv b).asEquivalence.counitIso.app _)
  have hfst_ι : pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₁)).fst ≫ ι =
      pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₂)).fst ≫ ι :=
    hom_eq (yoneda.obj U) hL_iso.hom.fst
  have hfst : pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₁)).fst =
      pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₂)).fst :=
    (cancel_mono ι).mp hfst_ι
  have hfst_eq : ((Rq.equiv b).obj (mkRq x₁)).fst = ((Rq.equiv b).obj (mkRq x₂)).fst := by
    change (⟨⟨pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₁)).fst⟩⟩ :
      (schemeStack W).toSchPseudofunctor.obj ⟨b⟩) =
      ⟨⟨pt (yoneda.obj W) ((Rq.equiv b).obj (mkRq x₂)).fst⟩⟩
    rw [hfst]
  have hL_fst_eq : hL_iso.hom.fst = (ιStack.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) :=
    HodgeAtoms.Stack.hom_schemeFibre_eq _ _
  have hL_fst_inv_eq : hL_iso.inv.fst = (ιStack.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) :=
    HodgeAtoms.Stack.hom_schemeFibre_eq _ _
  have hα_iso : ∀ z : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩,
      IsIso ((α.hom.as.app ⟨b⟩).toNatTrans.app z) := fun z =>
    ⟨⟨(α.inv.as.app ⟨b⟩).toNatTrans.app z,
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) α.hom_inv_id,
      congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) α.inv_hom_id⟩⟩
  have hobj_iso : (Rq.equiv b).obj (mkRq x₁) ≅ (Rq.equiv b).obj (mkRq x₂) :=
    { hom :=
        { fst := eqToHom hfst_eq
          snd := hL_iso.hom.snd
          w := by
            have hc := hL_iso.hom.w
            rw [hL_fst_eq, spaceRepOpenLift_iso_hom ι p q t α b ((Rq.equiv b).obj (mkRq x₂)),
              spaceRepOpenLift_iso_hom ι p q t α b ((Rq.equiv b).obj (mkRq x₁))] at hc
            have hnat_α := (α.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom hfst_eq)
            have hc' : ((α.hom.as.app ⟨b⟩).toNatTrans.app ((Rq.equiv b).obj (mkRq x₁)).fst) ≫
                ((q.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫
                  ((Rq.equiv b).obj (mkRq x₂)).iso.hom) =
                ((α.hom.as.app ⟨b⟩).toNatTrans.app ((Rq.equiv b).obj (mkRq x₁)).fst) ≫
                (((Rq.equiv b).obj (mkRq x₁)).iso.hom ≫
                  (t.app ⟨b⟩).toFunctor.map hL_iso.hom.snd) := by
              rw [← Category.assoc, ← hnat_α, Category.assoc]
              exact hc.trans (Category.assoc _ _ _)
            have := hα_iso ((Rq.equiv b).obj (mkRq x₁)).fst
            exact (cancel_epi ((α.hom.as.app ⟨b⟩).toNatTrans.app _)).mp hc' }
      inv :=
        { fst := eqToHom hfst_eq.symm
          snd := hL_iso.inv.snd
          w := by
            have hc := hL_iso.inv.w
            rw [hL_fst_inv_eq, spaceRepOpenLift_iso_hom ι p q t α b ((Rq.equiv b).obj (mkRq x₁)),
              spaceRepOpenLift_iso_hom ι p q t α b ((Rq.equiv b).obj (mkRq x₂))] at hc
            have hnat_α := (α.hom.as.app ⟨b⟩).toNatTrans.naturality (eqToHom hfst_eq.symm)
            have hc' : ((α.hom.as.app ⟨b⟩).toNatTrans.app ((Rq.equiv b).obj (mkRq x₂)).fst) ≫
                ((q.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫
                  ((Rq.equiv b).obj (mkRq x₁)).iso.hom) =
                ((α.hom.as.app ⟨b⟩).toNatTrans.app ((Rq.equiv b).obj (mkRq x₂)).fst) ≫
                (((Rq.equiv b).obj (mkRq x₂)).iso.hom ≫
                  (t.app ⟨b⟩).toFunctor.map hL_iso.inv.snd) := by
              rw [← Category.assoc, ← hnat_α, Category.assoc]
              exact hc.trans (Category.assoc _ _ _)
            have := hα_iso ((Rq.equiv b).obj (mkRq x₂)).fst
            exact (cancel_epi ((α.hom.as.app ⟨b⟩).toNatTrans.app _)).mp hc' }
      hom_inv_id := by
        apply CategoricalPullback.Hom.ext
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
      inv_hom_id := by
        apply CategoricalPullback.Hom.ext
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _ }
  exact hom_eq Rq.space ((Rq.equiv b).asEquivalence.fullyFaithfulFunctor.preimage hobj_iso.hom)

private lemma spaceRepOpenMap_lift_point {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t)
    (b : Scheme.{u}ᵒᵖ) (rR : R.space.obj b) (fW : b.unop ⟶ W)
    (hs_eq : pt (yoneda.obj U) ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨rR⟩⟩)).fst =
      fW ≫ ι) :
    ∃ rW : Rq.space.obj b,
      (spaceRepOpenMap ι p q t α R Rq).app b rW = rR ∧
      (Rq.toSource).app b rW = fW := by
  let L := spaceRepOpenLift ι p q t α
  let mkS : ∀ {V : Scheme.{u}}, (b.unop ⟶ V) →
      (schemeStack V).toSchPseudofunctor.obj ⟨b⟩ := fun f => ⟨⟨f⟩⟩
  let mkP : ∀ {P : SchemePresheaf.{u}}, P.obj b →
      (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => ⟨⟨x⟩⟩
  have hα_hom_inv : ∀ (z : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      (α.hom.as.app ⟨b⟩).toNatTrans.app z ≫ (α.inv.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
    fun z => congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) α.hom_inv_id
  have hα_inv_hom : ∀ (z : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      (α.inv.as.app ⟨b⟩).toNatTrans.app z ≫ (α.hom.as.app ⟨b⟩).toNatTrans.app z = 𝟙 _ :=
    fun z => congrArg (fun η => (η.as.app ⟨b⟩).toNatTrans.app z) α.inv_hom_id
  let α_iso : ∀ (z : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩),
      ((schemeStackMap' ι ≫ p).app ⟨b⟩).toFunctor.obj z ≅ (q.app ⟨b⟩).toFunctor.obj z := fun z =>
    { hom := (α.hom.as.app ⟨b⟩).toNatTrans.app z
      inv := (α.inv.as.app ⟨b⟩).toNatTrans.app z
      hom_inv_id := hα_hom_inv z
      inv_hom_id := hα_inv_hom z }
  have hfst_eq : ((schemeStackMap' ι).app ⟨b⟩).toFunctor.obj (mkS fW) =
      ((R.equiv b).obj (mkP rR)).fst := by
    change (⟨⟨fW ≫ ι⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩) =
      ⟨⟨pt (yoneda.obj U) ((R.equiv b).obj (mkP rR)).fst⟩⟩
    rw [hs_eq]
  let mkObj : CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
    let objR := (R.equiv b).obj (mkP rR)
    { fst := mkS fW
      snd := objR.snd
      iso := (α_iso (mkS fW)).symm ≪≫
        (p.app ⟨b⟩).toFunctor.mapIso (eqToIso hfst_eq) ≪≫
        objR.iso }
  have hL_mkObj : (L.app ⟨b⟩).toFunctor.obj mkObj ≅ (R.equiv b).obj (mkP rR) :=
    { hom :=
        { fst := eqToHom hfst_eq
          snd := 𝟙 _
          w := by
            rw [spaceRepOpenLift_iso_hom ι p q t α b mkObj]
            simp only [mkObj, Iso.trans_hom, Iso.symm_hom, α_iso]
            erw [CategoryTheory.Functor.map_id, Category.comp_id]
            rw [← Category.assoc ((α.hom.as.app ⟨b⟩).toNatTrans.app (mkS fW)),
              hα_hom_inv (mkS fW), Category.id_comp]
            rfl }
      inv :=
        { fst := eqToHom hfst_eq.symm
          snd := 𝟙 _
          w := by
            rw [spaceRepOpenLift_iso_hom ι p q t α b mkObj]
            simp only [mkObj, Iso.trans_hom, Iso.symm_hom, α_iso]
            erw [CategoryTheory.Functor.map_id, Category.comp_id]
            rw [← Category.assoc ((α.hom.as.app ⟨b⟩).toNatTrans.app (mkS fW)),
              hα_hom_inv (mkS fW), Category.id_comp]
            change (p.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫
              ((p.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫
                ((R.equiv b).obj (mkP rR)).iso.hom) = _
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp,
              eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] }
      hom_inv_id := by
        apply CategoricalPullback.Hom.ext
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
      inv_hom_id := by
        apply CategoricalPullback.Hom.ext
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _
        · exact HodgeAtoms.Stack.hom_schemeFibre_eq _ _ }
  have := R.isEquivalence b
  have := Rq.isEquivalence b
  let rW : Rq.space.obj b := pt Rq.space ((Rq.equiv b).asEquivalence.inverse.obj mkObj)
  refine ⟨rW, ?_, ?_⟩
  · have hiso : (L.app ⟨b⟩).toFunctor.obj ((Rq.equiv b).obj (mkP rW)) ≅ (R.equiv b).obj (mkP rR) :=
      ((L.app ⟨b⟩).toFunctor.mapIso ((Rq.equiv b).asEquivalence.counitIso.app mkObj)) ≪≫ hL_mkObj
    exact hom_eq R.space (((R.equiv b).asEquivalence.inverse.mapIso hiso).hom ≫
      ((R.equiv b).asEquivalence.unitIso.app (mkP rR)).inv)
  · exact hom_eq (yoneda.obj W) ((Rq.equiv b).asEquivalence.counitIso.app mkObj).hom.fst

private lemma spaceRepOpenMap_toBase {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t) :
    spaceRepOpenMap ι p q t α R Rq ≫ R.toBase = Rq.toBase := by
  ext b x
  have := R.isEquivalence b
  exact hom_eq (yoneda.obj T) ((R.equiv b).asEquivalence.counitIso.app
    (((spaceRepOpenLift ι p q t α).app ⟨b⟩).toFunctor.obj
      ((Rq.equiv b).obj (show ULift.{u + 1} (Discrete (Rq.space.obj b)) from ⟨⟨x⟩⟩)))).hom.snd

private lemma spaceRepOpenMap_toFirst {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U)
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (schemeStackMap' ι ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t) :
    spaceRepOpenMap ι p q t α R Rq ≫ R.toSource = Rq.toSource ≫ yoneda.map ι := by
  ext b x
  have := R.isEquivalence b
  exact hom_eq (yoneda.obj U) ((R.equiv b).asEquivalence.counitIso.app
    (((spaceRepOpenLift ι p q t α).app ⟨b⟩).toFunctor.obj
      ((Rq.equiv b).obj (show ULift.{u + 1} (Discrete (Rq.space.obj b)) from ⟨⟨x⟩⟩)))).hom.fst

private lemma isPullback_of_pointwise_pullback {A B C D : SchemePresheaf.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (h : B ⟶ D) (k : C ⟶ D) (w : f ≫ h = g ≫ k)
    (hinj : ∀ (b : Scheme.{u}ᵒᵖ) (x₁ x₂ : A.obj b), f.app b x₁ = f.app b x₂ → x₁ = x₂)
    (hlift : ∀ (b : Scheme.{u}ᵒᵖ) (rB : B.obj b) (rC : C.obj b),
      h.app b rB = k.app b rC → ∃ rA : A.obj b, f.app b rA = rB ∧ g.app b rA = rC) :
    IsPullback f g h k := by
  classical
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk f g w) fun s => ?_)
  have hs_eq : ∀ (b : Scheme.{u}ᵒᵖ) (y : s.pt.obj b),
      h.app b (s.fst.app b y) = k.app b (s.snd.app b y) :=
    fun b y => congrArg (fun m : s.pt ⟶ D => m.app b y) s.condition
  let ℓ_app : ∀ (b : Scheme.{u}ᵒᵖ), s.pt.obj b → A.obj b :=
    fun b y => (hlift b (s.fst.app b y) (s.snd.app b y) (hs_eq b y)).choose
  have hℓ_fst : ∀ (b : Scheme.{u}ᵒᵖ) (y : s.pt.obj b), f.app b (ℓ_app b y) = s.fst.app b y :=
    fun b y => (hlift b (s.fst.app b y) (s.snd.app b y) (hs_eq b y)).choose_spec.1
  have hℓ_snd : ∀ (b : Scheme.{u}ᵒᵖ) (y : s.pt.obj b), g.app b (ℓ_app b y) = s.snd.app b y :=
    fun b y => (hlift b (s.fst.app b y) (s.snd.app b y) (hs_eq b y)).choose_spec.2
  let ℓ : s.pt ⟶ A :=
    { app := fun b => TypeCat.ofHom (ℓ_app b)
      naturality := fun b b' u => by
        ext y
        apply hinj b'
        change f.app b' (ℓ_app b' (s.pt.map u y)) = f.app b' (A.map u (ℓ_app b y))
        rw [hℓ_fst b' (s.pt.map u y),
          show f.app b' (A.map u (ℓ_app b y)) = B.map u (f.app b (ℓ_app b y)) from
            NatTrans.naturality_apply f u (ℓ_app b y),
          hℓ_fst b y]
        exact NatTrans.naturality_apply s.fst u y }
  refine ⟨ℓ, by ext b y; exact hℓ_fst b y, by ext b y; exact hℓ_snd b y, fun {m} hm1 _ => ?_⟩
  ext b y
  apply hinj b
  change f.app b (m.app b y) = f.app b (ℓ_app b y)
  rw [hℓ_fst b y]
  exact congrArg (fun m' : s.pt ⟶ B => m'.app b y) hm1

lemma exists_spaceRep_pullback_open {X : StackInGroupoids.{u}} {W U T : Scheme.{u}}
    (ι : W ⟶ U) [IsOpenImmersion ι]
    (p : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : (Pseudofunctor.ofPresheafMap (yoneda.map ι) ≫ p) ≅ q)
    (R : SpaceRep p t) (Rq : SpaceRep q t) :
    ∃ φ : Rq.space ⟶ R.space,
      φ ≫ R.toBase = Rq.toBase ∧
      IsPullback φ Rq.toSource R.toSource (yoneda.map ι) :=
  ⟨spaceRepOpenMap ι p q t α R Rq, spaceRepOpenMap_toBase ι p q t α R Rq,
    isPullback_of_pointwise_pullback _ _ _ _ (spaceRepOpenMap_toFirst ι p q t α R Rq)
      (spaceRepOpenMap_injective ι p q t α R Rq)
      (fun b rR fW h => spaceRepOpenMap_lift_point ι p q t α R Rq b rR fW h)⟩

/-- The coproduct atlas restricts to the prescribed chart on every summand. -/
@[blueprint "HodgeAtoms.Stack.etaleFamily_coproduct_atlas"]
theorem etaleFamily_coproduct_atlas {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) {I : Type u} (Z : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (Z i)) X)
    (hEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hcover : ∀ p : StackPoints X, ∃ (i : I) (z : Z i), StackPoints.ofScheme (q i) z = p) :
    ∃ p : StackInGroupoids.Hom (schemeStack (∐ Z)) X,
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      Nonempty (∀ i : I,
        (show (schemeStack (Z i)).toSchPseudofunctor ⟶ (schemeStack (∐ Z)).toSchPseudofunctor
          from Pseudofunctor.ofPresheafMap (yoneda.map (Sigma.ι Z i))) ≫
        (show (schemeStack (∐ Z)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from p) ≅
        (show (schemeStack (Z i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor from q i)) := by
  classical
  let J := I
  let W := Z
  let q' := q
  let U : Scheme.{u} := ∐ W
  let ι : ∀ j, W j ⟶ U := Sigma.ι W
  obtain ⟨p, ⟨α⟩⟩ := exists_stack_glue_sigma W q'
  -- Build an étale surjective presentation of `R : SpaceRep p t` for any `t : h_T ⟶ X`.
  have hRep : ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor),
      ∃ R : SpaceRep p t, HoldsViaSome @Etale R.toBase ∧ HoldsViaSome @Surjective R.toBase := by
    intro T t
    obtain ⟨R, -⟩ := (hX.diagonal U p).2.2 T t
    have hRj_ex : ∀ j : J, ∃ (Rj : SpaceRep (q' j) t) (πj : EtalePresentation Rj.space),
        Etale (yoneda.preimage (πj.a ≫ Rj.toBase)) := fun j => by
      obtain ⟨Rj, πj, hπj⟩ := (hEtale j).2.2 T t
      exact ⟨Rj, πj, hπj⟩
    let Rj : ∀ j : J, SpaceRep (q' j) t := fun j => (hRj_ex j).choose
    let πj : ∀ j : J, EtalePresentation (Rj j).space := fun j => (hRj_ex j).choose_spec.choose
    have hπj_et : ∀ j : J, Etale (yoneda.preimage ((πj j).a ≫ (Rj j).toBase)) :=
      fun j => (hRj_ex j).choose_spec.choose_spec
    let mkP : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
        (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ :=
      fun x => (⟨⟨x⟩⟩ : ULift.{u + 1} (Discrete _))
    let R_toFirst : R.space ⟶ yoneda.obj U := R.toSource
    have hφ_ex : ∀ j : J, ∃ φ : (Rj j).space ⟶ R.space,
        φ ≫ R.toBase = (Rj j).toBase ∧
        IsPullback φ (Rj j).toSource R_toFirst (yoneda.map (ι j)) := fun j =>
      have : IsOpenImmersion (ι j) := (sigmaOpenCover W).map_prop j
      exists_spaceRep_pullback_open (ι j) p (q' j) t (α j) R (Rj j)
    let φ : ∀ j : J, (Rj j).space ⟶ R.space := fun j => (hφ_ex j).choose
    have hφ_base : ∀ j : J, φ j ≫ R.toBase = (Rj j).toBase := fun j => (hφ_ex j).choose_spec.1
    have hφ_pb : ∀ j : J, IsPullback (φ j) (Rj j).toSource R_toFirst (yoneda.map (ι j)) :=
      fun j => (hφ_ex j).choose_spec.2
    -- Hence `φ j` is a representable open immersion (base change of `yoneda.map (ι j)`).
    have hφ_et : ∀ j : J, MorphismProperty.presheaf @Etale ((πj j).a ≫ φ j) := fun j => by
      have hφ_open : MorphismProperty.presheaf @IsOpenImmersion (φ j) := by
        have hι_open : MorphismProperty.presheaf @IsOpenImmersion (yoneda.map (ι j)) :=
          MorphismProperty.relative_map (F := yoneda) (P := @IsOpenImmersion.{u})
            ((sigmaOpenCover W).map_prop j)
        have : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderBaseChange :=
          MorphismProperty.relative_isStableUnderBaseChange (F := yoneda) (P := @IsOpenImmersion.{u})
        exact MorphismProperty.of_isPullback (P := MorphismProperty.presheaf @IsOpenImmersion.{u})
          (hφ_pb j).flip hι_open
      have hφ_etale : MorphismProperty.presheaf @Etale (φ j) :=
        ⟨hφ_open.rep, fun {a} {b} g f₁ f₂ sq => by
          have : IsOpenImmersion f₂ := hφ_open.property (a := a) (b := b) g f₁ f₂ sq
          infer_instance⟩
      have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
        MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
        MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
      exact MorphismProperty.comp_mem _ _ _ (πj j).isEtaleAtlas.etale hφ_etale
    -- Glue `a_j := (πj j).a ≫ φ j` to `aP : yoneda.obj (∐ fun j => (πj j).U) ⟶ R.space`.
    have hR_zar : Presieve.IsSheaf Scheme.zariskiTopology R.space :=
      Presieve.isSheaf_of_le _ (Precoverage.toGrothendieck_mono
        Scheme.zariskiPrecoverage_le_fppfPrecoverage)
        ((isSheaf_iff_isSheaf_of_type _ _).1 R.isAlgebraicSpace.isSheaf)
    let P : Scheme.{u} := ∐ fun j : J => (πj j).U
    obtain ⟨aP, haP⟩ := exists_yoneda_sigma_desc hR_zar (fun j => (πj j).a ≫ φ j)
    have haP_atlas : EtaleAtlas aP := by
      refine EtaleAtlas.of_sigma
        (R.isAlgebraicSpace.representableDiagonal.relativelyRepresentable aP) haP hφ_et ?_
      intro S g s
      let gU : S ⟶ U := yoneda.preimage (g ≫ R_toFirst)
      obtain ⟨j, wj, hwj⟩ := sigmaι_jointly_surjective W (gU s)
      -- Pull back `g` along `ι j : W j ⟶ U`: `Sj := pullback gU (ι j)`.
      let Sj := pullback gU (ι j)
      have hs_in : ∃ sj : Sj, pullback.fst gU (ι j) sj = s := by
        obtain ⟨sj, h1, _⟩ := Scheme.Pullback.exists_preimage_pullback (f := gU) (g := ι j) s wj hwj.symm
        exact ⟨sj, h1⟩
      obtain ⟨sj, hsj⟩ := hs_in
      -- Map `yoneda.obj Sj ⟶ (Rj j).space` from `hφ_pb j`.
      let g_j : yoneda.obj Sj ⟶ (Rj j).space :=
        (hφ_pb j).lift (yoneda.map (pullback.fst gU (ι j)) ≫ g)
          (yoneda.map (pullback.snd gU (ι j))) (by
            rw [Category.assoc, show g ≫ R_toFirst = yoneda.map gU from (yoneda.map_preimage _).symm,
              ← Functor.map_comp, ← Functor.map_comp, pullback.condition])
      -- Lift `sj` along `(πj j).isEtaleAtlas`!
      obtain ⟨q₀, hq₀⟩ := ((πj j).isEtaleAtlas.surjective_snd g_j).surj sj
      let r₀ : (πj j).isEtaleAtlas.relativelyRepresentable.pullback g_j ⟶ (πj j).U :=
        (πj j).isEtaleAtlas.relativelyRepresentable.fst' g_j
      let s₀ : (πj j).isEtaleAtlas.relativelyRepresentable.pullback g_j ⟶ S :=
        (πj j).isEtaleAtlas.relativelyRepresentable.snd g_j ≫ pullback.fst gU (ι j)
      have hcomm : yoneda.map r₀ ≫ ((πj j).a ≫ φ j) = yoneda.map s₀ ≫ g := by
        rw [← Category.assoc,
          show yoneda.map r₀ ≫ (πj j).a =
              yoneda.map ((πj j).isEtaleAtlas.relativelyRepresentable.snd g_j) ≫ g_j from by
            simpa [r₀, Functor.relativelyRepresentable.map_fst'] using
              (πj j).isEtaleAtlas.relativelyRepresentable.w g_j,
          Category.assoc, IsPullback.lift_fst, ← Category.assoc, ← Functor.map_comp]
      let k := (hφ_et j).rep.lift' r₀ s₀ hcomm
      refine ⟨j, k q₀, ?_⟩
      rw [← Scheme.Hom.comp_apply, (hφ_et j).rep.lift'_snd, Scheme.Hom.comp_apply, hq₀, hsj]
    let πP : EtalePresentation R.space := ⟨P, aP, haP_atlas⟩
    -- Check `Etale (yoneda.preimage (aP ≫ R.toBase))`.
    have hP_et : Etale (yoneda.preimage (aP ≫ R.toBase)) := by
      have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
      refine IsZariskiLocalAtSource.of_openCover (sigmaOpenCover (fun j : J => (πj j).U)) fun j => ?_
      change Etale (Sigma.ι (fun j : J => (πj j).U) j ≫ yoneda.preimage (aP ≫ R.toBase))
      have heq : Sigma.ι (fun j : J => (πj j).U) j ≫ yoneda.preimage (aP ≫ R.toBase) =
          yoneda.preimage ((πj j).a ≫ (Rj j).toBase) := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, ← Category.assoc,
          haP j, Category.assoc, hφ_base j]
      rw [heq]
      exact hπj_et j
    -- Check `Surjective (yoneda.preimage (aP ≫ R.toBase))`.
    have hP_surj : Surjective (yoneda.preimage (aP ≫ R.toBase)) := by
      refine ⟨fun t₀ => ?_⟩
      obtain ⟨j, w₀, hz'⟩ : ∃ (j : J) (w₀ : W j),
          StackPoints.ofScheme (q' j) w₀ = StackPoints.ofScheme t t₀ := by
        obtain ⟨i, z, hz⟩ := hcover (StackPoints.ofScheme t t₀)
        exact ⟨i, z, hz⟩
      have hRelEq : Equivalence (fun a b : StackFieldPoint X.toSchPseudofunctor =>
          ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
            Nonempty ((X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
              (X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj b.x)) :=
        { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
          symm := fun ⟨L, hL, i, k, ⟨iso⟩⟩ => ⟨L, hL, k, i, ⟨iso.symm⟩⟩
          trans := fun h₁ h₂ => StackPoints.rel_trans h₁ h₂ }
      obtain ⟨L_sch, hL_field, fW, fT, ⟨hIsoX⟩⟩ := hRelEq.eqvGen_iff.mp (Quot.eqvGen_exact hz')
      obtain ⟨K, hK, ⟨eL⟩⟩ := hL_field
      have : Nontrivial K := ⟨hK.exists_pair_ne⟩
      let ptL : L_sch := eL.inv.base (Classical.arbitrary (PrimeSpectrum K))
      -- Pull back `(q' j)(𝟙)` along `fW ≫ fromSpecResidueField w₀` and `t(𝟙)` along `fT ≫ fromSpecResidueField t₀`.
      let gW : L_sch ⟶ W j := fW ≫ (W j).fromSpecResidueField w₀
      let gT : L_sch ⟶ T := fT ≫ T.fromSpecResidueField t₀
      have ofObj_nat : ∀ {V S : Scheme.{u}} (ψ : StackInGroupoids.Hom (schemeStack V) X) (g : S ⟶ V),
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
            ((ψ.app ⟨op V⟩).toFunctor.obj (mkP (𝟙 V))) ≅
            (ψ.app ⟨op S⟩).toFunctor.obj (mkP g) := fun {V S} ψ g =>
        (Cat.Hom.toNatIso (ψ.naturality g.op.toLoc)).symm.app (mkP (𝟙 V)) ≪≫
          (ψ.app ⟨op S⟩).toFunctor.mapIso (eqToIso (by
            change (⟨⟨g ≫ 𝟙 V⟩⟩ : ULift.{u + 1} (Discrete (S ⟶ V))) = ⟨⟨g⟩⟩; simp))
      have mapCompObj : ∀ {S₁ S₂ S₃ : Scheme.{u}} (g₁ : S₁ ⟶ S₂) (g₂ : S₂ ⟶ S₃)
          (x : X.toSchPseudofunctor.obj ⟨op S₃⟩),
          (X.toSchPseudofunctor.map (g₁ ≫ g₂).op.toLoc).toFunctor.obj x ≅
            (X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
              ((X.toSchPseudofunctor.map g₂.op.toLoc).toFunctor.obj x) := fun g₁ g₂ x =>
        eqToIso (by rw [op_comp, Quiver.Hom.comp_toLoc]) ≪≫
          (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp g₂.op.toLoc g₁.op.toLoc)).app x
      have hIso_q't : ((q' j).app ⟨op L_sch⟩).toFunctor.obj (mkP gW) ≅
          (t.app ⟨op L_sch⟩).toFunctor.obj (mkP gT) :=
        (ofObj_nat (q' j) gW).symm ≪≫
          mapCompObj fW ((W j).fromSpecResidueField w₀) _ ≪≫
          hIsoX ≪≫
          (mapCompObj fT (T.fromSpecResidueField t₀) _).symm ≪≫
          ofObj_nat t gT
      have := (Rj j).isEquivalence (op L_sch)
      let rL : (Rj j).space.obj (op L_sch) :=
        pt (Rj j).space (((Rj j).equiv (op L_sch)).asEquivalence.inverse.obj ⟨mkP gW, mkP gT, hIso_q't⟩)
      let gL : yoneda.obj L_sch ⟶ (Rj j).space := yonedaEquiv.symm rL
      have hgL_base : gL ≫ (Rj j).toBase = yoneda.map gT := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply, yonedaEquiv_yoneda_map]
        exact hom_eq (yoneda.obj T)
          (((Rj j).equiv (op L_sch)).asEquivalence.counitIso.app ⟨mkP gW, mkP gT, hIso_q't⟩).hom.snd
      obtain ⟨y₀, hy₀⟩ := ((πj j).isEtaleAtlas.surjective_snd gL).surj ptL
      let xj : (πj j).U := ((πj j).isEtaleAtlas.relativelyRepresentable.fst' gL) y₀
      refine ⟨Sigma.ι (fun j : J => (πj j).U) j xj, ?_⟩
      have hcomp_j : Sigma.ι (fun j : J => (πj j).U) j ≫ yoneda.preimage (aP ≫ R.toBase) =
          yoneda.preimage ((πj j).a ≫ (Rj j).toBase) := by
        apply yoneda.map_injective
        rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, ← Category.assoc,
          haP j, Category.assoc, hφ_base j]
      rw [← Scheme.Hom.comp_apply, hcomp_j]
      have hcomp_pb : (πj j).isEtaleAtlas.relativelyRepresentable.fst' gL ≫
          yoneda.preimage ((πj j).a ≫ (Rj j).toBase) =
          (πj j).isEtaleAtlas.relativelyRepresentable.snd gL ≫ gT := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_comp,
          (πj j).isEtaleAtlas.relativelyRepresentable.map_fst' gL,
          yoneda.map_preimage ((πj j).a ≫ (Rj j).toBase),
          ← Category.assoc,
          (πj j).isEtaleAtlas.relativelyRepresentable.w gL,
          Category.assoc, hgL_base]
      change (yoneda.preimage ((πj j).a ≫ (Rj j).toBase))
        (((πj j).isEtaleAtlas.relativelyRepresentable.fst' gL) y₀) = t₀
      rw [← Scheme.Hom.comp_apply, hcomp_pb, Scheme.Hom.comp_apply, hy₀]
      exact T.fromSpecResidueField_apply t₀ (fT ptL)
    exact ⟨R, ⟨πP, hP_et⟩, ⟨πP, hP_surj⟩⟩
  refine ⟨p, ?_, ?_, ⟨α⟩⟩
  · refine ⟨(hX.diagonal U p).1, (hX.diagonal U p).2.1, fun T t => ?_⟩
    obtain ⟨R, hEt, -⟩ := hRep T t
    exact ⟨R, hEt⟩
  · refine ⟨(hX.diagonal U p).1, (hX.diagonal U p).2.1, fun T t => ?_⟩
    obtain ⟨R, -, hSurj⟩ := hRep T t
    exact ⟨R, hSurj⟩

/-- A small family of representable étale maps whose images cover the stack point space can be
assembled into one étale surjective atlas. -/
@[blueprint "etale_family_covering_stack_points_is_dm"]
theorem etaleFamily_covering_stackPoints_isDeligneMumford {X : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) {I : Type v} [Small.{u} I] (Z : I → Scheme.{u})
    (q : ∀ i, StackInGroupoids.Hom (schemeStack (Z i)) X)
    (hEtale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (q i))
    (hcover : ∀ p : StackPoints X, ∃ (i : I) (z : Z i), StackPoints.ofScheme (q i) z = p) :
    IsDeligneMumford X := by
  classical
  let J : Type u := Shrink.{u} I
  let e : I ≃ J := equivShrink.{u} I
  let W : J → Scheme.{u} := fun j => Z (e.symm j)
  let q' : ∀ j, StackInGroupoids.Hom (schemeStack (W j)) X := fun j => q (e.symm j)
  have hcov : ∀ p : StackPoints X, ∃ (j : J) (z : W j), StackPoints.ofScheme (q' j) z = p := by
    intro p
    obtain ⟨i, z, hz⟩ := hcover p
    refine ⟨e i, ?_⟩
    dsimp only [W, q']
    rw [e.symm_apply_apply]
    exact ⟨z, hz⟩
  obtain ⟨p, he, hs, -⟩ := etaleFamily_coproduct_atlas hX W q' (fun j => hEtale (e.symm j)) hcov
  exact ⟨hX, ∐ W, p, he, hs⟩

end HodgeAtoms.Stack
