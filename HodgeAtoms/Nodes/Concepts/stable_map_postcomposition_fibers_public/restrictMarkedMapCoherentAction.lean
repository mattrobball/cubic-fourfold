module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_group_presheaf_action
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act_api2.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapComp_hom
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.functorToPseudofunctor_comp_mapId_hom
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.markedMapActPullComp_hom_comp_map
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.objectProperty_lift_eq_of_functor_eq
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r



namespace TargetPresheafAction

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}






end TargetPresheafAction



section ActionConstructions

variable {S Y : Scheme.{u}} {sY : Y ⟶ S} {𝒢 : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

















/-- Composition comparison for `markedMapActPull`, using the same curve isomorphism as
`markedMapPullComp`. -/
def markedMapActPullComp (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    {a b c : Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)}
    (f : a ⟶ b) (g : b ⟶ c) :
    markedMapActPull A n (f ≫ g) ≅ markedMapActPull A n f ⋙ markedMapActPull A n g :=
  NatIso.ofComponents
    (fun X => Core.isoMk (ObjectProperty.isoMk _ (PrestableMap.isoMk
      (F := ((markedMapActPull A n (f ≫ g)).obj X).of.obj)
      (G := ((markedMapActPull A n f ⋙ markedMapActPull A n g).obj X).of.obj)
      (X.of.obj.curve.pullbackCompIso f.base.unop.left g.base.unop.left).symm
      (markedMapActPullComp_hom_comp_map A n f g X))))
    (by
      intro X X' φ
      apply Core.hom_ext
      apply ObjectProperty.hom_ext
      apply PrestableMap.hom_ext
      simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom, Core.isoMk_hom_iso,
        ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve, Functor.comp_map]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
        ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve, PrestableMap.isoMk_hom_curve]
      change ((markedMapActPull A n (f ≫ g)).map φ).iso.hom.hom.curve ≫
          (X'.of.obj.curve.pullbackCompIso f.base.unop.left g.base.unop.left).inv =
        (X.of.obj.curve.pullbackCompIso f.base.unop.left g.base.unop.left).inv ≫
          ((markedMapActPull A n g).map ((markedMapActPull A n f).map φ)).iso.hom.hom.curve
      rw [markedMapActPull_map_curve, markedMapActPull_map_curve, markedMapActPull_map_curve]
      exact PointedPrestableFamily.pullbackCompIso_inv_naturality
        f.base.unop.left g.base.unop.left φ.iso.hom.hom.curve)

/-- The action pseudofunctor on the locally discrete category associated to the Grothendieck
construction of `𝒢`, viewed as a presheaf of one-object groupoids. The identity comparison is
`markedMapActPullId`, from pullback along an identity to the identity functor; the composition
comparison is `markedMapActPullComp`, from pullback along a composite to the successive pullbacks. -/
def markedMapActionPseudofunctor (A : TargetPresheafAction sY 𝒢) (n : ℕ) :
    LocallyDiscrete (Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1} := by
  let GCat := Grothendieck (𝒢 ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
  have hc : ∀ {a b c : GCat} (f : a ⟶ b) (g : b ⟶ c)
      (X : MarkedMapObject sY a.base.unop.hom n),
      ((markedMapActPullComp A n f g).hom.app X).iso.hom.hom.curve.hom =
        (pullbackLeftPullbackSndIso X.of.obj.curve.toBase f.base.unop.left g.base.unop.left).inv := by
    intro a b c f g X
    simp only [markedMapActPullComp, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    simp
    rfl
  have hc' : ∀ {a b c : GCat} (f : a ⟶ b) (g : b ⟶ c)
      (X : MarkedMapObject sY a.base.unop.hom n),
      ((markedMapActPullComp A n f g).inv.app X).iso.hom.hom.curve.hom =
        (pullbackLeftPullbackSndIso X.of.obj.curve.toBase f.base.unop.left g.base.unop.left).hom := by
    intro a b c f g X
    simp only [markedMapActPullComp, NatIso.ofComponents_inv_app, Core.isoMk_inv_iso, Iso.symm_hom]
    erw [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom, PrestableMap.isoMk_inv_curve]
    simp
    rfl
  have hi : ∀ {a : GCat} (X : MarkedMapObject sY a.base.unop.hom n),
      ((markedMapActPullId A n a).hom.app X).iso.hom.hom.curve.hom =
        pullback.fst X.of.obj.curve.toBase (𝟙 a.base.unop.left) := by
    intro a X
    simp only [markedMapActPullId, NatIso.ofComponents_hom_app, Core.isoMk_hom_iso]
    erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    simp
    rfl
  have hm : ∀ {a b : GCat} (f : a ⟶ b) {X X' : MarkedMapObject sY a.base.unop.hom n} (φ : X ⟶ X'),
      ((markedMapActPull A n f).map φ).iso.hom.hom.curve.hom =
        pullback.map _ _ _ _ φ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) := by
    intro a b f X X' φ
    rw [markedMapActPull_map_curve]
    exact PointedPrestableFamily.pullbackMap_hom _ _
  have hE : ∀ {a b : GCat} (k₁ k₂ : a ⟶ b) (e : k₁ = k₂)
      (X : MarkedMapObject sY a.base.unop.hom n)
      (h' : (markedMapActPull A n k₁).obj X = (markedMapActPull A n k₂).obj X),
      (eqToHom h').iso.hom.hom.curve.hom = pullback.map X.of.obj.curve.toBase k₁.base.unop.left
        X.of.obj.curve.toBase k₂.base.unop.left (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
        (by rw [e]; simp) := by
    intro a b k₁ k₂ e X h'
    subst e
    simp only [eqToHom_refl]
    refine (pullback.hom_ext ?_ ?_).symm <;> simp <;> rfl
  have assoc : ∀ {b₀ b₁ b₂ b₃ : GCat} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃)
      (X : MarkedMapObject sY b₀.base.unop.hom n) (e : _),
      ((markedMapActPullComp A n (f ≫ g) h).hom.app X ≫
        (markedMapActPull A n h).map ((markedMapActPullComp A n f g).hom.app X) ≫
          (markedMapActPullComp A n g h).inv.app ((markedMapActPull A n f).obj X) ≫
            (markedMapActPullComp A n f (g ≫ h)).inv.app X) = eqToHom e := by
    intro b₀ b₁ b₂ b₃ f g h X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hc', hm]
    have hk : (f ≫ g) ≫ h = f ≫ (g ≫ h) := Category.assoc f g h
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ A₂ A₃ : Scheme.{u}} (p : C ⟶ A₀) (k₁ : A₁ ⟶ A₀) (k₂ : A₂ ⟶ A₁)
        (k₃ : A₃ ⟶ A₂),
        (pullbackLeftPullbackSndIso p (k₂ ≫ k₁) k₃).inv ≫
          pullback.map (pullback.snd p (k₂ ≫ k₁)) k₃ (pullback.snd (pullback.snd p k₁) k₂) k₃
            (pullbackLeftPullbackSndIso p k₁ k₂).inv (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
          (pullbackLeftPullbackSndIso (pullback.snd p k₁) k₂ k₃).hom ≫
            (pullbackLeftPullbackSndIso p k₁ (k₃ ≫ k₂)).hom =
          pullback.map p (k₃ ≫ k₂ ≫ k₁) p ((k₃ ≫ k₂) ≫ k₁) (𝟙 _) (𝟙 _) (𝟙 _) (by simp)
            (by simp) := by
      intro C A₀ A₁ A₂ A₃ p k₁ k₂ k₃
      ext <;> simp
    exact key _ _ _ _
  have leftU : ∀ {b₀ b₁ : GCat} (f : b₀ ⟶ b₁) (X : MarkedMapObject sY b₀.base.unop.hom n)
      (e : _),
      ((markedMapActPullComp A n (𝟙 b₀) f).hom.app X ≫
        (markedMapActPull A n f).map ((markedMapActPullId A n b₀).hom.app X)) =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hm, hi]
    have hk : 𝟙 b₀ ≫ f = f := Category.id_comp f
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ : Scheme.{u}} (p : C ⟶ A₀) (k : A₁ ⟶ A₀),
        (pullbackLeftPullbackSndIso p (𝟙 A₀) k).inv ≫
          pullback.map (pullback.snd p (𝟙 A₀)) k p k (pullback.fst p (𝟙 A₀)) (𝟙 _) (𝟙 _)
            (by simp [pullback.condition]) (by simp) =
          pullback.map p (k ≫ 𝟙 A₀) p k (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      intro C A₀ A₁ p k
      ext <;> simp
    exact key _ _
  have rightU : ∀ {b₀ b₁ : GCat} (f : b₀ ⟶ b₁) (X : MarkedMapObject sY b₀.base.unop.hom n)
      (e : _),
      ((markedMapActPullComp A n f (𝟙 b₁)).hom.app X ≫
        (markedMapActPullId A n b₁).hom.app ((markedMapActPull A n f).obj X)) =
        eqToHom e := by
    intro b₀ b₁ f X e
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    apply PointedPrestableFamily.hom_ext
    simp only [CategoryTheory.coreCategory_comp_iso, Iso.trans_hom,
      ObjectProperty.FullSubcategory.comp_hom, PrestableMap.comp_curve,
      PointedPrestableFamily.comp_hom, hc, hi]
    have hk : f ≫ 𝟙 b₁ = f := Category.comp_id f
    rw [hE _ _ hk X e]
    have key : ∀ {C A₀ A₁ : Scheme.{u}} (p : C ⟶ A₀) (k : A₁ ⟶ A₀),
        (pullbackLeftPullbackSndIso p k (𝟙 A₁)).inv ≫ pullback.fst (pullback.snd p k) (𝟙 A₁) =
          pullback.map p (𝟙 A₁ ≫ k) p k (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) := by
      intro C A₀ A₁ p k
      ext <;> simp [pullback.condition]
    exact key _ _
  exact LocallyDiscrete.mkPseudofunctor
    (fun a => Cat.of (MarkedMapObject sY a.base.unop.hom n))
    (fun f => (markedMapActPull A n f).toCatHom)
    (fun a => Cat.Hom.isoMk (markedMapActPullId A n a))
    (fun f g => Cat.Hom.isoMk (markedMapActPullComp A n f g))
    (by
      intro _ _ _ _ f g h
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.associator_hom_app, Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv,
        NatTrans.toCatHom₂_toNatTrans, Functor.toCatHom_toFunctor, eqToHom_refl,
        Category.id_comp]
      exact assoc f g h X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.eqToHom_app,
        Cat.leftUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      exact leftU f X _)
    (by
      intro _ _ f
      apply Cat.Hom₂.ext
      ext X
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.eqToHom_app,
        Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans,
        Functor.toCatHom_toFunctor, eqToHom_refl, Category.comp_id]
      exact rightU f X _)







/-- Restriction of the coherent postcomposition action on `markedMapSlicePseudofunctor sY n`
to any pullback-closed and postcomposition-closed full sub-pseudofunctor `P.fullsubcategory`. -/
def restrictMarkedMapCoherentAction (A : TargetPresheafAction sY 𝒢) (n : ℕ)
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : ∀ (U : Over S) (g : 𝒢.obj (op U)) (X : MarkedMapObject sY U.hom n),
      P.prop ⟨op U⟩ X → P.prop ⟨op U⟩ ((markedMapPostcompAct A n U g).obj X)) :
    CoherentGroupPresheafAction 𝒢 P.fullsubcategory := by
  let P_act : (markedMapActionPseudofunctor A n).ObjectProperty :=
    ⟨fun a => P.prop ⟨a.as.base⟩⟩
  haveI hClosed : P_act.IsClosedUnderMapObj :=
    { map_obj := fun {a b} X hX f => by
        have h1 : P.prop ⟨b.as.base⟩ ((markedMapPull sY n f.as.base.unop).obj X) :=
          Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj P hX f.as.base.toLoc
        exact hP b.as.base.unop (𝒢.singleObjFiber f.as) _ h1 }
  refine ⟨P_act.fullsubcategory, ?_⟩
  have hobj : (𝒢.singleObjSection.toFunctor.toPseudofunctor.comp P_act.fullsubcategory).obj =
      P.fullsubcategory.obj := by
    funext a
    rfl
  have hmap : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (P_act.fullsubcategory.map ⟨𝒢.singleObjSection.toFunctor.map f.as⟩) =
        P.fullsubcategory.map f := by
    intro a b f
    apply Cat.Hom.ext
    have hF : markedMapActPull A n (𝒢.singleObjSection.toFunctor.map f.as) =
        markedMapPull sY n f.as.unop := by
      dsimp only [markedMapActPull]
      have hf : 𝒢.singleObjFiber (𝒢.singleObjSection.toFunctor.map f.as) = 1 :=
        𝒢.singleObjFiber_def _
      rw [hf, markedMapPostcompAct_one, Functor.comp_id]
    exact objectProperty_lift_eq_of_functor_eq hF _ _
  have hHom2 : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ}
      {F₁ F₂ G₁ G₂ : P.fullsubcategory.obj a ⟶ P.fullsubcategory.obj b}
      (hF : F₁ = F₂) (hG : G₁ = G₂) (α : F₁ ⟶ G₁) (β : F₂ ⟶ G₂),
      (∀ X : P.fullsubcategory.obj a,
        HEq (α.toNatTrans.app X).hom.iso.hom.hom.curve
          (β.toNatTrans.app X).hom.iso.hom.hom.curve) → HEq α β := by
    intro a b F₁ F₂ G₁ G₂ hF hG α β h
    subst hF; subst hG
    refine heq_of_eq ?_
    apply Cat.Hom₂.ext
    ext X
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    apply PrestableMap.hom_ext
    exact eq_of_heq (h X)
  have hEqComp : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ}
      {F G H : P.fullsubcategory.obj a ⟶ P.fullsubcategory.obj b}
      (e : F = G) (α : G ⟶ H) (X : P.fullsubcategory.obj a),
      HEq (((eqToHom e ≫ α).toNatTrans.app X).hom.iso.hom.hom.curve)
        ((α.toNatTrans.app X).hom.iso.hom.hom.curve) := by
    intro a b F G H e α X
    subst e; simp
  refine locallyDiscrete_pseudofunctor_ext hobj (fun f => heq_of_eq (hmap f))
    (fun a => ?_) (fun f g => ?_)
  · refine hHom2 (hmap (𝟙 a)) rfl _ _ (fun X => ?_)
    have hL :
        HEq ((((𝒢.singleObjSection.toFunctor.toPseudofunctor.comp
            P_act.fullsubcategory).mapId a).hom.toNatTrans.app X).hom.iso.hom.hom.curve)
          (((P_act.fullsubcategory.mapId
            ⟨𝒢.singleObjSection.toFunctor.obj a.as⟩).hom.toNatTrans.app X).hom.iso.hom.hom.curve) := by
      rw [functorToPseudofunctor_comp_mapId_hom]
      exact hEqComp _ _ X
    have hL' :
        ((P_act.fullsubcategory.mapId
            ⟨𝒢.singleObjSection.toFunctor.obj a.as⟩).hom.toNatTrans.app X).hom.iso.hom.hom.curve =
          X.obj.of.obj.curve.pullbackIdIso.hom := by
      change ((markedMapActPullId A n (𝒢.singleObjSection.toFunctor.obj a.as)).hom.app
        X.obj).iso.hom.hom.curve = _
      simp only [markedMapActPullId]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    have hR :
        ((P.fullsubcategory.mapId a).hom.toNatTrans.app X).hom.iso.hom.hom.curve =
          X.obj.of.obj.curve.pullbackIdIso.hom := by
      change ((markedMapPullId sY n a.as.unop).hom.app X.obj).iso.hom.hom.curve = _
      simp only [markedMapPullId]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
    exact hL.trans (heq_of_eq (hL'.trans hR.symm))
  · refine hHom2 (hmap (f ≫ g)) (congrArg₂ (· ≫ ·) (hmap f) (hmap g)) _ _ (fun X => ?_)
    have hL :
        HEq ((((𝒢.singleObjSection.toFunctor.toPseudofunctor.comp
            P_act.fullsubcategory).mapComp f g).hom.toNatTrans.app X).hom.iso.hom.hom.curve)
          (((P_act.fullsubcategory.mapComp
            ⟨𝒢.singleObjSection.toFunctor.map f.as⟩
            ⟨𝒢.singleObjSection.toFunctor.map g.as⟩).hom.toNatTrans.app X).hom.iso.hom.hom.curve) := by
      rw [functorToPseudofunctor_comp_mapComp_hom]
      exact hEqComp _ _ X
    have hL' :
        ((P_act.fullsubcategory.mapComp
            ⟨𝒢.singleObjSection.toFunctor.map f.as⟩
            ⟨𝒢.singleObjSection.toFunctor.map g.as⟩).hom.toNatTrans.app X).hom.iso.hom.hom.curve =
          (X.obj.of.obj.curve.pullbackCompIso f.as.unop.left g.as.unop.left).inv := by
      change ((markedMapActPullComp A n (𝒢.singleObjSection.toFunctor.map f.as)
        (𝒢.singleObjSection.toFunctor.map g.as)).hom.app X.obj).iso.hom.hom.curve = _
      simp only [markedMapActPullComp]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
      rfl
    have hR :
        ((P.fullsubcategory.mapComp f g).hom.toNatTrans.app X).hom.iso.hom.hom.curve =
          (X.obj.of.obj.curve.pullbackCompIso f.as.unop.left g.as.unop.left).inv := by
      change ((markedMapPullComp sY n f.as.unop g.as.unop).hom.app X.obj).iso.hom.hom.curve = _
      simp only [markedMapPullComp]
      erw [ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, PrestableMap.isoMk_hom_curve]
      rfl
    exact hL.trans (heq_of_eq (hL'.trans hR.symm))





end ActionConstructions

end HodgeAtoms
