module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

@[expose] public section

namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" => HodgeAtoms.Stack.ofPresheafHom

set_option backward.isDefEq.respectTransparency false
attribute [local instance] CategoryTheory.uliftCategory

/-- Refine the atlas of the source so that it also maps to the chosen atlas
of the target, with `p` coming from the chosen representation and étale
presentation, for every morphism property of schemes. -/
theorem relativeCotangentAtlasRefinement_forall {S S' : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom S' S)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor) :
    ∃ (c : SmoothAtlas S'.toSchPseudofunctor) (p : c.U ⟶ a.U) (q : c.U ⟶ a'.U),
      Nonempty (SchemeMap (yoneda.map p) ≫ a.map ≅ c.map ≫ h) ∧
      Nonempty (SchemeMap (yoneda.map q) ≫ a'.map ≅ c.map) ∧
      Smooth q ∧
      ∀ (P : MorphismProperty Scheme.{u}),
        (∀ (R : SpaceRep a.map (a'.map.vcomp h)) (π : EtalePresentation R.space),
          P (yoneda.preimage (π.a ≫ R.toSource))) → P p := by
  classical
  -- Step 1: Take SpaceRep for a.map and a'.map ≫ h with smooth and surjective étale presentations
  let t : (schemeStack a'.U).toSchPseudofunctor ⟶ S.toSchPseudofunctor := a'.map ≫ h
  obtain ⟨R, π, hqSmooth⟩ := a.isSmooth.2.2 a'.U t
  obtain ⟨R', π', hq'Surj⟩ := a.isSurjective.2.2 a'.U t
  let W : Scheme.{u} := π.U
  let q : W ⟶ a'.U := yoneda.preimage (π.a ≫ R.toBase)
  let p : W ⟶ a.U := yoneda.preimage (π.a ≫ R.toSource)
  have hqSmooth' : Smooth q := hqSmooth
  -- Step 1b: R' ≅ R over a'.U, hence q is also surjective
  have hspaceIso : ∃ e : R'.space ≅ R.space, e.hom ≫ R.toBase = R'.toBase := by
    let E (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ ≌
          CategoricalPullback (a.map.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := by
      letI := R.isEquivalence b
      exact (R.equiv b).asEquivalence
    let E' (b : Scheme.{u}ᵒᵖ) :
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ ≌
          CategoricalPullback (a.map.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor := by
      letI := R'.isEquivalence b
      exact (R'.equiv b).asEquivalence
    let homApp (b : Scheme.{u}ᵒᵖ) (x : R'.space.obj b) : R.space.obj b :=
      pt R.space ((E b).inverse.obj ((E' b).functor.obj
        (show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨x⟩⟩)))
    let invApp (b : Scheme.{u}ᵒᵖ) (z : R.space.obj b) : R'.space.obj b :=
      pt R'.space ((E' b).inverse.obj ((E b).functor.obj
        (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨z⟩⟩)))
    let eHom : R'.space ⟶ R.space :=
      { app := fun b => TypeCat.ofHom (homApp b)
        naturality := fun {b b'} u => by
          ext x
          let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ :=
            show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨x⟩⟩
          let z0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
            (E b).inverse.obj ((E' b).functor.obj x0)
          have h1 : (R.space.map u) (homApp b x) =
              pt R.space (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj z0) :=
            (pt_map R.space u.unop z0).symm
          have h2 : (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj z0) ≅
              (E b').inverse.obj ((E' b').functor.obj
                (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).map u.toLoc).toFunctor.obj x0)) :=
            ((E b').unitIso.app _ ) ≪≫
              (E b').inverse.mapIso
                (((R.naturality u).app z0) ≪≫
                  (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map t u).mapIso ((E b).counitIso.app ((E' b).functor.obj x0)) ≪≫
                  ((R'.naturality u).symm.app x0))
          exact (h1.trans (hom_eq R.space h2.hom)).symm }
    let eInv : R.space ⟶ R'.space :=
      { app := fun b => TypeCat.ofHom (invApp b)
        naturality := fun {b b'} u => by
          ext z
          let z0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
            show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨z⟩⟩
          let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ :=
            (E' b).inverse.obj ((E b).functor.obj z0)
          have h1 : (R'.space.map u) (invApp b z) =
              pt R'.space (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).map u.toLoc).toFunctor.obj x0) :=
            (pt_map R'.space u.unop x0).symm
          have h2 : (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).map u.toLoc).toFunctor.obj x0) ≅
              (E' b').inverse.obj ((E b').functor.obj
                (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor.obj z0)) :=
            ((E' b').unitIso.app _ ) ≪≫
              (E' b').inverse.mapIso
                (((R'.naturality u).app x0) ≪≫
                  (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a.map t u).mapIso ((E' b).counitIso.app ((E b).functor.obj z0)) ≪≫
                  ((R.naturality u).symm.app z0))
          exact (h1.trans (hom_eq R'.space h2.hom)).symm }
    refine ⟨{ hom := eHom, inv := eInv, hom_inv_id := ?_, inv_hom_id := ?_ }, ?_⟩
    · ext b x
      let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ :=
        show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨x⟩⟩
      let iso := (E' b).inverse.mapIso ((E b).counitIso.app ((E' b).functor.obj x0)) ≪≫
        ((E' b).unitIso.symm.app x0)
      exact hom_eq R'.space iso.hom
    · ext b z
      let z0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
        show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨z⟩⟩
      let iso := (E b).inverse.mapIso ((E' b).counitIso.app ((E b).functor.obj z0)) ≪≫
        ((E b).unitIso.symm.app z0)
      exact hom_eq R.space iso.hom
    · ext b x
      let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space).obj ⟨b⟩ :=
        show ULift.{u + 1} (Discrete (R'.space.obj b)) from ⟨⟨x⟩⟩
      exact hom_eq (yoneda.obj a'.U) (((E b).counitIso.hom.app ((E' b).functor.obj x0)).snd)
  have hqSurj : Surjective q := by
    obtain ⟨e, he⟩ := hspaceIso
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let g : yoneda.obj π'.U ⟶ R.space := π'.a ≫ e.hom
    have hf₂ : Surjective (hr.snd g) := π.isEtaleAtlas.surjective_snd g
    let f₁ : hr.pullback g ⟶ W := yoneda.preimage (hr.fst g)
    have hcomp : f₁ ≫ q = hr.snd g ≫ yoneda.preimage (π'.a ≫ R'.toBase) := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, f₁, q, yoneda.map_preimage]
      calc
        hr.fst g ≫ π.a ≫ R.toBase
            = (hr.fst g ≫ π.a) ≫ R.toBase := by rw [Category.assoc]
        _ = (yoneda.map (hr.snd g) ≫ g) ≫ R.toBase := by rw [(hr.isPullback g).w]
        _ = yoneda.map (hr.snd g) ≫ π'.a ≫ (e.hom ≫ R.toBase) := by
            simp only [g, Category.assoc]
        _ = yoneda.map (hr.snd g) ≫ π'.a ≫ R'.toBase := by rw [he]
    have hsurj_comp : Surjective (f₁ ≫ q) := by
      rw [hcomp]
      have := hf₂
      have := hq'Surj
      infer_instance
    exact ⟨Function.Surjective.of_comp (g := f₁.base) (by
      simpa [Scheme.Hom.comp_base] using hsurj_comp.surj)⟩
  -- Step 2: Construct the 2-cell SchemeMap (yoneda.map p) ≫ a.map ≅ (SchemeMap (yoneda.map q) ≫ a'.map) ≫ h
  have htriS : Nonempty (SchemeMap (yoneda.map p) ≫ a.map ≅
      (SchemeMap (yoneda.map q) ≫ a'.map) ≫ h) := by
    have thinU (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x y : (schemeStack a.U).toSchPseudofunctor.obj b) (k l : x ⟶ y) : k = l := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj a.U).obj b.as)) := x
      let y' : ULift.{u + 1} (Discrete ((yoneda.obj a.U).obj b.as)) := y
      exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
    have hToSource :
        R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t ≅
          SchemeMap R.toSource := by
      let v := R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t
      let w := SchemeMap R.toSource
      have component (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj b) :
          (v.app b).toFunctor.obj x = (w.app b).toFunctor.obj x := rfl
      exact Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (component b x))
          (by intros; exact thinU b _ _ _ _)))
        (by intros; ext x; exact thinU _ _ _ _ _)
    have hp_eq : yoneda.map p = π.a ≫ R.toSource := yoneda.map_preimage _
    have hq_eq : yoneda.map q = π.a ≫ R.toBase := yoneda.map_preimage _
    refine ⟨?_⟩
    calc
      SchemeMap (yoneda.map p) ≫ a.map
          ≅ SchemeMap (π.a ≫ R.toSource) ≫ a.map := eqToIso (by rw [hp_eq])
      _ ≅ (SchemeMap π.a ≫ SchemeMap R.toSource) ≫ a.map :=
          Bicategory.whiskerRightIso
            (show SchemeMap (π.a ≫ R.toSource) ≅ SchemeMap π.a ≫ SchemeMap R.toSource from
              CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} π.a R.toSource) a.map
      _ ≅ (SchemeMap π.a ≫ (R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t)) ≫ a.map :=
          Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso (SchemeMap π.a) hToSource.symm) a.map
      _ ≅ (SchemeMap π.a ≫ R.bicategoricalEquivalence.hom) ≫
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t ≫ a.map) :=
          Bicategory.whiskerRightIso
            (Bicategory.associator (SchemeMap π.a) R.bicategoricalEquivalence.hom
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t)).symm a.map ≪≫
          Bicategory.associator (SchemeMap π.a ≫ R.bicategoricalEquivalence.hom)
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a.map t) a.map
      _ ≅ (SchemeMap π.a ≫ R.bicategoricalEquivalence.hom) ≫
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map t ≫ t) :=
          Bicategory.whiskerLeftIso (SchemeMap π.a ≫ R.bicategoricalEquivalence.hom)
            (twoFibreProductComm.{u, u + 1} a.map t)
      _ ≅ (SchemeMap π.a ≫ (R.bicategoricalEquivalence.hom ≫
            TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map t)) ≫ t :=
          (Bicategory.associator (SchemeMap π.a ≫ R.bicategoricalEquivalence.hom)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map t) t).symm ≪≫
          Bicategory.whiskerRightIso
            (Bicategory.associator (SchemeMap π.a) R.bicategoricalEquivalence.hom
              (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a.map t)) t
      _ ≅ (SchemeMap π.a ≫ SchemeMap R.toBase) ≫ t :=
          Bicategory.whiskerRightIso
            (Bicategory.whiskerLeftIso (SchemeMap π.a) R.bicategoricalEquivalenceToBase) t
      _ ≅ SchemeMap (π.a ≫ R.toBase) ≫ t :=
          Bicategory.whiskerRightIso
            (show SchemeMap (π.a ≫ R.toBase) ≅ SchemeMap π.a ≫ SchemeMap R.toBase from
              CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} π.a R.toBase).symm t
      _ ≅ SchemeMap (yoneda.map q) ≫ (a'.map ≫ h) := eqToIso (by rw [hq_eq])
      _ ≅ (SchemeMap (yoneda.map q) ≫ a'.map) ≫ h :=
          (Bicategory.associator (SchemeMap (yoneda.map q)) a'.map h).symm
  -- Step 3: Show SchemeMap (yoneda.map q) ≫ a'.map is representable with smooth and surjective projections
  have hcompRep : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsStableUnderComposition],
      P q → IsRepresentableWith (HoldsViaSome P) a'.map →
      IsRepresentableWith (HoldsViaSome P) (SchemeMap (yoneda.map q) ≫ a'.map) := by
    intro P _ _ hPq ha'P
    let fq : (schemeStack W).toSchPseudofunctor ⟶ S'.toSchPseudofunctor :=
      SchemeMap (yoneda.map q) ≫ a'.map
    refine ⟨?_, ha'P.2.1, ?_⟩
    · intro T
      exact (schemeStack W).isGroupoid T
    · intro T fT
      obtain ⟨RT, πT, hPT⟩ := ha'P.2.2 T fT
      let Y : SchemePresheaf.{u} := pullback (yoneda.map q) RT.toSource
      let yfst : Y ⟶ yoneda.obj W := pullback.fst (yoneda.map q) RT.toSource
      let ysnd : Y ⟶ RT.space := pullback.snd (yoneda.map q) RT.toSource
      have hY_space : IsAlgebraicSpace Y :=
        isAlgebraicSpace_pullback (yoneda.map q) RT.toSource
          (IsAlgebraicSpace.yoneda_obj W) RT.isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj a'.U)
      have fq_eqToHom (b : Scheme.{u}ᵒᵖ) {w₁ w₂ : (schemeStack W).toSchPseudofunctor.obj ⟨b⟩}
          (hw : w₁ = w₂) :
          (fq.app ⟨b⟩).toFunctor.map (eqToHom hw) =
            eqToHom (congrArg (fq.app ⟨b⟩).toFunctor.obj hw) := by
        subst hw
        simp
      have eq_of_pt {F : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}
          {x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩} (hpt : pt F x = pt F y) : x = y := by
        cases x with | up a₁ =>
        cases a₁ with | mk v₁ =>
        cases y with | up a₂ =>
        cases a₂ with | mk v₂ =>
        dsimp [pt] at hpt
        subst hpt
        rfl
      have thinDisc (F : SchemePresheaf.{u}) (b : Scheme.{u}ᵒᵖ)
          (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨b⟩) (k l : x ⟶ y) : k = l := by
        let x' : ULift.{u + 1} (Discrete (F.obj b)) := x
        let y' : ULift.{u + 1} (Discrete (F.obj b)) := y
        exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
      have thinCP (b : Scheme.{u}ᵒᵖ)
          (c₁ c₂ : CategoricalPullback (fq.app ⟨b⟩).toFunctor (fT.app ⟨b⟩).toFunctor)
          (k l : c₁ ⟶ c₂) : k = l := by
        ext
        · exact thinDisc (yoneda.obj W) b _ _ _ _
        · exact thinDisc (yoneda.obj T) b _ _ _ _
      have heq_y (b : Scheme.{u}ᵒᵖ) (y : Y.obj b) :
          ((SchemeMap (yoneda.map q)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((yoneda.obj W).obj b)) from ⟨⟨yfst.app b y⟩⟩) =
            ((RT.equiv b).obj
              (show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩)).fst := by
        apply eq_of_pt (F := yoneda.obj a'.U)
        have hcond : (yfst ≫ yoneda.map q).app b y = (ysnd ≫ RT.toSource).app b y := by
          rw [pullback.condition]
        exact hcond
      have hobj_y (b : Scheme.{u}ᵒᵖ) (y : Y.obj b) :
          (fq.app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((yoneda.obj W).obj b)) from ⟨⟨yfst.app b y⟩⟩) =
            (a'.map.app ⟨b⟩).toFunctor.obj
              ((RT.equiv b).obj
                (show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩)).fst :=
        congrArg (a'.map.app ⟨b⟩).toFunctor.obj (heq_y b y)
      let equivObj (b : Scheme.{u}ᵒᵖ) (y0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj ⟨b⟩) :
          CategoricalPullback (fq.app ⟨b⟩).toFunctor (fT.app ⟨b⟩).toFunctor :=
        let y := pt Y y0
        { fst := show ULift.{u + 1} (Discrete ((yoneda.obj W).obj b)) from ⟨⟨yfst.app b y⟩⟩
          snd := ((RT.equiv b).obj
            (show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩)).snd
          iso := eqToIso (hobj_y b y) ≪≫
            ((RT.equiv b).obj
              (show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩)).iso }
      let equivF (b : Scheme.{u}ᵒᵖ) :
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj ⟨b⟩ ⥤
            CategoricalPullback (fq.app ⟨b⟩).toFunctor (fT.app ⟨b⟩).toFunctor :=
        { obj := equivObj b
          map := fun {y₁ y₂} k =>
            eqToHom (congrArg (equivObj b) (eq_of_pt (hom_eq Y k)))
          map_id := fun _ => thinCP b _ _ _ _
          map_comp := fun _ _ => thinCP b _ _ _ _ }
      have hIsEquiv (b : Scheme.{u}ᵒᵖ) : (equivF b).IsEquivalence := by
        have : (equivF b).Faithful := ⟨fun {_ _ _ _} _ => thinDisc Y b _ _ _ _⟩
        have : (equivF b).Full :=
          { map_surjective := fun {y₁ y₂} k => by
              have hfst : yfst.app b (pt Y y₁) = yfst.app b (pt Y y₂) :=
                hom_eq (yoneda.obj W) k.fst
              let x₁ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).obj ⟨b⟩ :=
                show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b (pt Y y₁)⟩⟩
              let x₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).obj ⟨b⟩ :=
                show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b (pt Y y₂)⟩⟩
              have hfst_RT : ((RT.equiv b).obj x₁).fst = ((RT.equiv b).obj x₂).fst := by
                rw [← heq_y b (pt Y y₁), ← heq_y b (pt Y y₂), hfst]
              let kRT : (RT.equiv b).obj x₁ ⟶ (RT.equiv b).obj x₂ :=
                { fst := eqToHom hfst_RT
                  snd := k.snd
                  w := by
                    have hkw := k.w
                    dsimp [equivF, equivObj] at hkw
                    have hkf : k.fst = eqToHom (eq_of_pt (F := yoneda.obj W)
                        (x := ((equivF b).obj y₁).fst) (y := ((equivF b).obj y₂).fst) hfst) :=
                      thinDisc (yoneda.obj W) b _ _ _ _
                    have h1 : (fq.app ⟨b⟩).toFunctor.map k.fst ≫ eqToHom (hobj_y b (pt Y y₂)) =
                        eqToHom (hobj_y b (pt Y y₁)) ≫
                          (a'.map.app ⟨b⟩).toFunctor.map (eqToHom hfst_RT) := by
                      rw [hkf]
                      erw [fq_eqToHom]
                      rw [CategoryTheory.eqToHom_map, eqToHom_trans, eqToHom_trans]
                    have h2 : eqToHom (hobj_y b (pt Y y₁)) ≫
                        ((a'.map.app ⟨b⟩).toFunctor.map (eqToHom hfst_RT) ≫ ((RT.equiv b).obj x₂).iso.hom) =
                        eqToHom (hobj_y b (pt Y y₁)) ≫
                          (((RT.equiv b).obj x₁).iso.hom ≫ (fT.app ⟨b⟩).toFunctor.map k.snd) := by
                      dsimp only [eqToIso] at hkw
                      rw [Category.assoc] at hkw
                      calc
                        eqToHom (hobj_y b (pt Y y₁)) ≫
                            ((a'.map.app ⟨b⟩).toFunctor.map (eqToHom hfst_RT) ≫ ((RT.equiv b).obj x₂).iso.hom)
                            = (eqToHom (hobj_y b (pt Y y₁)) ≫
                                (a'.map.app ⟨b⟩).toFunctor.map (eqToHom hfst_RT)) ≫
                                ((RT.equiv b).obj x₂).iso.hom := (Category.assoc _ _ _).symm
                        _ = ((fq.app ⟨b⟩).toFunctor.map k.fst ≫ eqToHom (hobj_y b (pt Y y₂))) ≫
                                ((RT.equiv b).obj x₂).iso.hom := by rw [← h1]
                        _ = (fq.app ⟨b⟩).toFunctor.map k.fst ≫
                                (eqToHom (hobj_y b (pt Y y₂)) ≫ ((RT.equiv b).obj x₂).iso.hom) :=
                              Category.assoc _ _ _
                        _ = eqToHom (hobj_y b (pt Y y₁)) ≫
                                (((RT.equiv b).obj x₁).iso.hom ≫ (fT.app ⟨b⟩).toFunctor.map k.snd) := hkw
                    exact (cancel_epi (eqToHom _)).1 h2 }
              let _ := RT.isEquivalence b
              have hxsnd : ysnd.app b (pt Y y₁) = ysnd.app b (pt Y y₂) :=
                hom_eq RT.space ((RT.equiv b).preimage kRT)
              have hy_eq : pt Y y₁ = pt Y y₂ := by
                apply yonedaEquiv.symm.injective
                apply pullback.hom_ext
                · apply yonedaEquiv.injective
                  change yfst.app b (yonedaEquiv (yonedaEquiv.symm (pt Y y₁))) =
                    yfst.app b (yonedaEquiv (yonedaEquiv.symm (pt Y y₂)))
                  simpa using hfst
                · apply yonedaEquiv.injective
                  change ysnd.app b (yonedaEquiv (yonedaEquiv.symm (pt Y y₁))) =
                    ysnd.app b (yonedaEquiv (yonedaEquiv.symm (pt Y y₂)))
                  simpa using hxsnd
              exact ⟨eqToHom (eq_of_pt hy_eq), thinCP b _ _ _ _⟩ }
        have : (equivF b).EssSurj :=
          { mem_essImage := fun c => by
              let w : b.unop ⟶ W := pt (yoneda.obj W) c.fst
              let c' : CategoricalPullback (a'.map.app ⟨b⟩).toFunctor (fT.app ⟨b⟩).toFunctor :=
                { fst := ((SchemeMap (yoneda.map q)).app ⟨b⟩).toFunctor.obj c.fst
                  snd := c.snd
                  iso := c.iso }
              let _ := RT.isEquivalence b
              let x0 := (RT.equiv b).objPreimage c'
              let e : (RT.equiv b).obj x0 ≅ c' := (RT.equiv b).objObjPreimageIso c'
              have hcond : yoneda.map w ≫ yoneda.map q =
                  yonedaEquiv.symm (pt RT.space x0) ≫ RT.toSource := by
                apply yonedaEquiv.injective
                have hpt := hom_eq (yoneda.obj a'.U) e.hom.fst
                change 𝟙 b.unop ≫ w ≫ q = RT.toSource.app b (yonedaEquiv (yonedaEquiv.symm (pt RT.space x0)))
                rw [Category.id_comp, yonedaEquiv.apply_symm_apply]
                exact hpt.symm
              let y : Y.obj b := yonedaEquiv (pullback.lift (yoneda.map w)
                (yonedaEquiv.symm (pt RT.space x0)) hcond)
              have hyfst : yfst.app b y = w := by
                change yonedaEquiv (pullback.lift (yoneda.map w)
                  (yonedaEquiv.symm (pt RT.space x0)) hcond ≫ yfst) = w
                rw [pullback.lift_fst]
                exact Category.id_comp w
              have hysnd : ysnd.app b y = pt RT.space x0 := by
                change yonedaEquiv (pullback.lift (yoneda.map w)
                  (yonedaEquiv.symm (pt RT.space x0)) hcond ≫ ysnd) = pt RT.space x0
                rw [pullback.lift_snd]
                exact yonedaEquiv.apply_symm_apply _
              let y0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).obj ⟨b⟩ :=
                show ULift.{u + 1} (Discrete (Y.obj b)) from ⟨⟨y⟩⟩
              have h_eq_x : (show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩) = x0 :=
                eq_of_pt (F := RT.space) hysnd
              have h_eq_fst : ((equivF b).obj y0).fst = c.fst :=
                eq_of_pt (F := yoneda.obj W) hyfst
              refine ⟨y0, ⟨CategoricalPullback.mkIso (eqToIso h_eq_fst)
                (eqToIso (congrArg (fun z => ((RT.equiv b).obj z).snd) h_eq_x) ≪≫
                  (CategoricalPullback.π₂ _ _).mapIso e) ?_⟩⟩
              have h_eq_fst' : ((RT.equiv b).obj x0).fst = c'.fst :=
                eq_of_pt (F := yoneda.obj a'.U) (hom_eq (yoneda.obj a'.U) e.hom.fst)
              have hef : e.hom.fst = eqToHom h_eq_fst' :=
                thinDisc (yoneda.obj a'.U) b _ _ _ _
              have hw := e.hom.w
              dsimp [equivF, equivObj, y0, c'] at hw ⊢
              rw [hef] at hw
              have h_iso_eq :
                  ∀ z (hz : z = x0),
                    ((RT.equiv b).obj z).iso.hom ≫
                      (fT.app ⟨b⟩).toFunctor.map
                        (eqToHom (congrArg (fun z => ((RT.equiv b).obj z).snd) hz)) =
                      (a'.map.app ⟨b⟩).toFunctor.map
                        (eqToHom (congrArg (fun z => ((RT.equiv b).obj z).fst) hz)) ≫
                        ((RT.equiv b).obj x0).iso.hom := by
                rintro _ rfl
                simp
              have h_iso_eq' := h_iso_eq _ h_eq_x
              have h_lhs :
                  (fq.app ⟨b⟩).toFunctor.map (eqToHom h_eq_fst) =
                    eqToHom (hobj_y b y) ≫
                      (a'.map.app ⟨b⟩).toFunctor.map
                        (eqToHom (congrArg (fun z => ((RT.equiv b).obj z).fst) h_eq_x)) ≫
                      (a'.map.app ⟨b⟩).toFunctor.map (eqToHom h_eq_fst') := by
                erw [fq_eqToHom]
                rw [CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
                  eqToHom_trans, eqToHom_trans]
              have h_alg_ess :
                  ∀ {x0 x1 x2 x3 x4 x5 x6 : S'.toSchPseudofunctor.obj ⟨b⟩}
                    (A : x0 ⟶ x3) (P : x0 ⟶ x1) (Q : x1 ⟶ x2) (R : x2 ⟶ x3)
                    (C : x3 ⟶ x5) (M : x2 ⟶ x4) (N : x4 ⟶ x5)
                    (K : x1 ⟶ x6) (L : x6 ⟶ x4),
                    A = P ≫ Q ≫ R →
                    R ≫ C = M ≫ N →
                    K ≫ L = Q ≫ M →
                    A ≫ C = (P ≫ K) ≫ L ≫ N := by
                intro x0 x1 x2 x3 x4 x5 x6 A P Q R C M N K L h1 h2 h3
                rw [h1, Category.assoc, Category.assoc, h2,
                  ← Category.assoc Q M, ← h3, Category.assoc, Category.assoc]
              rw [Functor.map_comp]
              exact h_alg_ess _ _ _ _ _ _ _ _ _ h_lhs hw h_iso_eq' }
        exact {}
      have hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).map u.toLoc).toFunctor ⋙ equivF b' ≅
            equivF b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fq fT u := by
        intro b b' u
        refine NatIso.ofComponents (fun y0 => ?_) (fun _ => thinCP b' _ _ _ _)
        let y := pt Y y0
        let y0' := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Y).map u.toLoc).toFunctor.obj y0
        let y' := pt Y y0'
        let x0 : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).obj ⟨b⟩ :=
          show ULift.{u + 1} (Discrete (RT.space.obj b)) from ⟨⟨ysnd.app b y⟩⟩
        let x0' : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).obj ⟨b'⟩ :=
          show ULift.{u + 1} (Discrete (RT.space.obj b')) from ⟨⟨ysnd.app b' y'⟩⟩
        have hx0' : x0' = ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).map u.toLoc).toFunctor.obj x0 := by
          apply eq_of_pt (F := RT.space)
          have hy' : y' = Y.map u y := pt_map Y u.unop y0
          have hx' : pt RT.space (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).map u.toLoc).toFunctor.obj x0) =
              RT.space.map u (ysnd.app b y) := pt_map RT.space u.unop x0
          rw [hx']
          change ysnd.app b' y' = RT.space.map u (ysnd.app b y)
          rw [hy']
          exact NatTrans.naturality_apply ysnd u y
        let eRT := (RT.naturality u).app x0
        have hfst_nat : ((equivF b').obj y0').fst =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fq fT u).obj ((equivF b).obj y0)).fst := by
          apply eq_of_pt (F := yoneda.obj W)
          have hy' : y' = Y.map u y := pt_map Y u.unop y0
          have hw' : pt (yoneda.obj W) (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fq fT u).obj ((equivF b).obj y0)).fst) =
              (yoneda.obj W).map u (yfst.app b y) :=
            pt_map (yoneda.obj W) u.unop ((equivF b).obj y0).fst
          rw [hw']
          change yfst.app b' y' = (yoneda.obj W).map u (yfst.app b y)
          rw [hy']
          exact NatTrans.naturality_apply yfst u y
        refine CategoricalPullback.mkIso (eqToIso hfst_nat)
          (eqToIso (congrArg (fun z => ((RT.equiv b').obj z).snd) hx0') ≪≫
            (CategoricalPullback.π₂ _ _).mapIso eRT) ?_
        have h_iso_fq :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} fq fT u).obj ((equivF b).obj y0)).iso.hom =
              (fq.naturality u.toLoc).hom.toNatTrans.app ((equivF b).obj y0).fst ≫
                (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map ((equivF b).obj y0).iso.hom ≫
                (fT.naturality u.toLoc).inv.toNatTrans.app ((equivF b).obj y0).snd :=
          twoFibreProduct_map_obj_iso_hom.{u, u + 1} fq fT u ((equivF b).obj y0)
        have h_iso_RT :
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a'.map fT u).obj ((RT.equiv b).obj x0)).iso.hom =
              (a'.map.naturality u.toLoc).hom.toNatTrans.app ((RT.equiv b).obj x0).fst ≫
                (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map ((RT.equiv b).obj x0).iso.hom ≫
                (fT.naturality u.toLoc).inv.toNatTrans.app ((RT.equiv b).obj x0).snd :=
          twoFibreProduct_map_obj_iso_hom.{u, u + 1} a'.map fT u ((RT.equiv b).obj x0)
        have h_fq_nat :
            (fq.naturality u.toLoc).hom.toNatTrans.app ((equivF b).obj y0).fst =
              (a'.map.app ⟨b'⟩).toFunctor.map
                (((SchemeMap (yoneda.map q)).naturality u.toLoc).hom.toNatTrans.app
                  ((equivF b).obj y0).fst) ≫
                (a'.map.naturality u.toLoc).hom.toNatTrans.app
                  (((SchemeMap (yoneda.map q)).app ⟨b⟩).toFunctor.obj ((equivF b).obj y0).fst) :=
          Pseudofunctor.StrongTrans.comp_naturality_hom_app
            (SchemeMap (yoneda.map q)) a'.map u.toLoc ((equivF b).obj y0).fst
        have h_nat_eqToHom :
            ∀ z₁ z₂ (hz : z₁ = z₂),
              (a'.map.naturality u.toLoc).hom.toNatTrans.app z₁ ≫
                (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map
                  (eqToHom (congrArg (a'.map.app ⟨b⟩).toFunctor.obj hz)) =
                (a'.map.app ⟨b'⟩).toFunctor.map
                  (eqToHom (congrArg ((schemeStack a'.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj hz)) ≫
                  (a'.map.naturality u.toLoc).hom.toNatTrans.app z₂ := by
          rintro _ _ rfl
          simp
        have h_iso_x0' :
            ∀ z (hz : z = ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).map u.toLoc).toFunctor.obj x0),
              ((RT.equiv b').obj z).iso.hom ≫
                (fT.app ⟨b'⟩).toFunctor.map
                  (eqToHom (congrArg (fun z => ((RT.equiv b').obj z).snd) hz)) =
                (a'.map.app ⟨b'⟩).toFunctor.map
                  (eqToHom (congrArg (fun z => ((RT.equiv b').obj z).fst) hz)) ≫
                  ((RT.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).map u.toLoc).toFunctor.obj x0)).iso.hom := by
          rintro _ rfl
          simp
        have h_eRT_fst_eq :
            ((RT.equiv b').obj (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} RT.space).map u.toLoc).toFunctor.obj x0)).fst =
              ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a'.map fT u).obj ((RT.equiv b).obj x0)).fst :=
          eq_of_pt (F := yoneda.obj a'.U) (hom_eq (yoneda.obj a'.U) eRT.hom.fst)
        have h_eRT_fst : eRT.hom.fst = eqToHom h_eRT_fst_eq :=
          thinDisc (yoneda.obj a'.U) b' _ _ _ _
        have h_q_nat_eq :
            ((SchemeMap (yoneda.map q)).app ⟨b'⟩).toFunctor.obj
                (((schemeStack W).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  ((equivF b).obj y0).fst) =
              ((schemeStack a'.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                (((SchemeMap (yoneda.map q)).app ⟨b⟩).toFunctor.obj ((equivF b).obj y0).fst) :=
          eq_of_pt (F := yoneda.obj a'.U)
            (hom_eq (yoneda.obj a'.U)
              (((SchemeMap (yoneda.map q)).naturality u.toLoc).hom.toNatTrans.app
                ((equivF b).obj y0).fst))
        have h_q_nat :
            ((SchemeMap (yoneda.map q)).naturality u.toLoc).hom.toNatTrans.app
                ((equivF b).obj y0).fst = eqToHom h_q_nat_eq :=
          thinDisc (yoneda.obj a'.U) b' _ _ _ _
        have h_eqs :
            (fq.app ⟨b'⟩).toFunctor.map (eqToHom hfst_nat) ≫
              (a'.map.app ⟨b'⟩).toFunctor.map (eqToHom h_q_nat_eq) ≫
              (a'.map.app ⟨b'⟩).toFunctor.map
                (eqToHom (congrArg ((schemeStack a'.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  (heq_y b y))) =
            eqToHom (hobj_y b' y') ≫
              (a'.map.app ⟨b'⟩).toFunctor.map
                (eqToHom (congrArg (fun z => ((RT.equiv b').obj z).fst) hx0')) ≫
              (a'.map.app ⟨b'⟩).toFunctor.map (eqToHom h_eRT_fst_eq) := by
          erw [fq_eqToHom, CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
            CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
            eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]
        have h_eRT_w := eRT.hom.w
        dsimp only [Functor.comp_obj] at h_eRT_w
        rw [h_eRT_fst, h_iso_RT] at h_eRT_w
        dsimp only [Functor.comp_obj]
        rw [h_iso_fq, h_fq_nat, h_q_nat]
        dsimp only [equivF, equivObj, eqToIso, Iso.trans]
        rw [Functor.map_comp, Functor.map_comp]
        have h_nat_y :
            (a'.map.naturality u.toLoc).hom.toNatTrans.app
                (((SchemeMap (yoneda.map q)).app ⟨b⟩).toFunctor.obj ((equivF b).obj y0).fst) ≫
              (S'.toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hobj_y b y)) =
              (a'.map.app ⟨b'⟩).toFunctor.map
                (eqToHom (congrArg ((schemeStack a'.U).toSchPseudofunctor.map u.toLoc).toFunctor.obj
                  (heq_y b y))) ≫
                (a'.map.naturality u.toLoc).hom.toNatTrans.app ((RT.equiv b).obj x0).fst :=
          h_nat_eqToHom _ _ (heq_y b y)
        have h_alg :
            ∀ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : S'.toSchPseudofunctor.obj ⟨b'⟩}
              (A : x0 ⟶ x1) (B : x1 ⟶ x2) (C : x2 ⟶ x3) (D : x3 ⟶ x4)
              (E : x4 ⟶ x5) (F : x5 ⟶ x6)
              (B' : x2 ⟶ x7) (C' : x7 ⟶ x4)
              (P : x0 ⟶ x8) (Q : x8 ⟶ x9) (R : x9 ⟶ x7)
              (M : x9 ⟶ x10) (N : x10 ⟶ x6)
              (K : x8 ⟶ x11) (L : x11 ⟶ x10),
              C ≫ D = B' ≫ C' →
              A ≫ B ≫ B' = P ≫ Q ≫ R →
              R ≫ C' ≫ E ≫ F = M ≫ N →
              K ≫ L = Q ≫ M →
              A ≫ (B ≫ C) ≫ (D ≫ E) ≫ F = (P ≫ K) ≫ L ≫ N := by
          intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 A B C D E F B' C' P Q R M N K L
            h1 h2 h3 h4
          simp only [Category.assoc]
          rw [← Category.assoc C D, h1, Category.assoc,
            ← Category.assoc B B', ← Category.assoc A, h2,
            Category.assoc, Category.assoc, h3,
            ← Category.assoc Q M, ← h4, Category.assoc]
        exact h_alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_nat_y h_eqs h_eRT_w (h_iso_x0' _ hx0')
      let Rnew : SpaceRep fq fT :=
        { space := Y
          isAlgebraicSpace := hY_space
          equiv := equivF
          isEquivalence := hIsEquiv
          naturality := hNat }
      have hRnew_toBase : Rnew.toBase = ysnd ≫ RT.toBase := by
        ext b y
        rfl
      refine ⟨Rnew, ?_⟩
      let gT : πT.U ⟶ a'.U := yoneda.preimage (πT.a ≫ RT.toSource)
      let Z : Scheme.{u} := pullback q gT
      let isoZ : yoneda.obj Z ≅ pullback (yoneda.map q) (yoneda.map gT) :=
        PreservesPullback.iso yoneda q gT
      let m : pullback (yoneda.map q) (yoneda.map gT) ⟶ Y :=
        pullback.map (yoneda.map q) (yoneda.map gT) (yoneda.map q) RT.toSource
          (𝟙 (yoneda.obj W)) πT.a (𝟙 (yoneda.obj a'.U)) (by simp) (by simp [gT])
      let cY : yoneda.obj Z ⟶ Y := isoZ.hom ≫ m
      have hcY_atlas : EtaleAtlas cY := by
        have hId : EtaleAtlas (𝟙 (yoneda.obj W)) := EtaleAtlas.of_isIso (𝟙 (yoneda.obj W))
        have key : ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderComposition]
            [Q.IsStableUnderBaseChange],
            MorphismProperty.presheaf Q (𝟙 (yoneda.obj W)) →
            MorphismProperty.presheaf Q πT.a →
            MorphismProperty.presheaf Q cY := by
          intro Q _ _ hQ1 hQ2
          have : (MorphismProperty.presheaf Q).IsStableUnderBaseChange :=
            MorphismProperty.relative_isStableUnderBaseChange Q
          rw [(MorphismProperty.presheaf Q).cancel_left_of_respectsIso]
          exact (MorphismProperty.presheaf Q).pullbackMap hQ1 hQ2 (by simp) (by simp [gT])
        have : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
          MorphismProperty.IsMultiplicative.toIsStableUnderComposition
        have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
          MorphismProperty.IsMultiplicative.toIsStableUnderComposition
        exact ⟨key @Etale hId.etale πT.isEtaleAtlas.etale,
          key @Surjective hId.surjective πT.isEtaleAtlas.surjective⟩
      refine ⟨⟨Z, cY, hcY_atlas⟩, ?_⟩
      have hpre : yoneda.preimage (cY ≫ Rnew.toBase) =
          pullback.snd q gT ≫ yoneda.preimage (πT.a ≫ RT.toBase) := by
        apply yoneda.map_injective
        rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage, hRnew_toBase]
        calc
          cY ≫ ysnd ≫ RT.toBase
              = (isoZ.hom ≫ m ≫ ysnd) ≫ RT.toBase := by simp [cY, Category.assoc]
          _ = (isoZ.hom ≫ pullback.snd (yoneda.map q) (yoneda.map gT) ≫ πT.a) ≫ RT.toBase := by
                simp [m, ysnd]
          _ = (yoneda.map (pullback.snd q gT) ≫ πT.a) ≫ RT.toBase := by
                rw [← Category.assoc, PreservesPullback.iso_hom_snd]
          _ = yoneda.map (pullback.snd q gT) ≫ πT.a ≫ RT.toBase := by rw [Category.assoc]
      change P (yoneda.preimage (cY ≫ Rnew.toBase))
      rw [hpre]
      exact P.comp_mem _ _ (P.pullback_snd q gT hPq) hPT
  have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  refine ⟨⟨W, SchemeMap (yoneda.map q) ≫ a'.map,
    hcompRep @Smooth hqSmooth' a'.isSmooth,
    hcompRep @Surjective hqSurj a'.isSurjective⟩, p, q, htriS, ⟨Iso.refl _⟩, hqSmooth',
    fun P hP => hP R π⟩

/-- Refine the atlas of the source so that it also maps to the chosen atlas
of the target. -/
@[blueprint "relative_cotangent_atlas_refinement"]
theorem relativeCotangentAtlasRefinement {S S' : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom S' S)
    (a : SmoothAtlas S.toSchPseudofunctor) (a' : SmoothAtlas S'.toSchPseudofunctor) :
    ∃ (c : SmoothAtlas S'.toSchPseudofunctor) (p : c.U ⟶ a.U) (q : c.U ⟶ a'.U),
      Nonempty (SchemeMap (yoneda.map p) ≫ a.map ≅ c.map ≫ h) ∧
      Nonempty (SchemeMap (yoneda.map q) ≫ a'.map ≅ c.map) ∧
      Smooth q := by
  obtain ⟨c, p, q, h1, h2, h3, -⟩ := relativeCotangentAtlasRefinement_forall h a a'
  exact ⟨c, p, q, h1, h2, h3⟩

end HodgeAtoms.Stack
