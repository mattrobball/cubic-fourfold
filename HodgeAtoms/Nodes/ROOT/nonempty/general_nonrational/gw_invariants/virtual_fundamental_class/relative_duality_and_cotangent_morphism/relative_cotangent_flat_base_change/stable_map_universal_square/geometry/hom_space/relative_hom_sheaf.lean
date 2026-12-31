module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.CategoryTheory.Sites.SheafHom
import TauCeti.CategoryTheory.Sites.Over.Yoneda

public section

open CategoryTheory Limits Opposite CategoryTheory.OverPresheafAux

namespace HodgeAtoms.Stack

universe v u

variable {C : Type u} [Category.{v} C] {T : C} {Z X : Cᵒᵖ ⥤ Type v}

set_option quotPrecheck false in
/-- The presheaf `V ↦ Hom_T(V ×_T Z, X)` on the category over `T`. -/
local notation "RelHom(" d ", " x ")" =>
  (Over.post (X := T) yoneda ⋙ Over.pullback d ⋙ Over.map d).op ⋙ yoneda.obj (Over.mk x)

/-- An element over `s` gives a morphism from the representable presheaf over `s`. -/
private theorem overArrows_symm_val_comp {A F : Cᵒᵖ ⥤ Type v} {η : F ⟶ A} {U : C}
    {s : yoneda.obj U ⟶ A} (ζ : OverArrows η s) : yonedaEquiv.symm ζ.val ≫ η = s := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ζ.app_val

/-- Two morphisms of presheaves agree when they agree after every map from a representable one. -/
private theorem presheaf_hom_ext_of_yoneda {P Q : Cᵒᵖ ⥤ Type v} {f g : P ⟶ Q}
    (h : ∀ (W : C) (m : yoneda.obj W ⟶ P), m ≫ f = m ≫ g) : f = g := by
  ext W p
  have h1 := congrArg yonedaEquiv (h W.unop (yonedaEquiv.symm p))
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
  exact h1

/-- The restriction to the category over `V` of a morphism `V ×_T Z ⟶ X` over `T`. -/
private noncomputable def relHomToPresheafHom (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (V : Over T) (φ : (RelHom(d, x)).obj (op V)) :
    (presheafHom ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk d))
      ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk x))).obj (op V) where
  app U := ↾fun (ζ : OverArrows d (yoneda.map U.unop.left.hom)) =>
    (⟨yonedaEquiv (pullback.lift (f := yoneda.map V.hom) (g := d) (yoneda.map U.unop.hom.left)
        (yonedaEquiv.symm ζ.val) (by
          rw [overArrows_symm_val_comp]
          exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (Over.w U.unop.hom))) ≫
          φ.left), ⟨by
      rw [← yonedaEquiv_comp, Category.assoc]
      have h : φ.left ≫ x = pullback.snd (yoneda.map V.hom) d ≫ d := Over.w φ
      rw [h, pullback.lift_snd_assoc, overArrows_symm_val_comp]⟩⟩ :
      OverArrows x (yoneda.map U.unop.left.hom))
  naturality U U' f := by
    ext ζ
    apply OverArrows.ext
    change yonedaEquiv (_ ≫ φ.left) = X.map f.unop.left.left.op (yonedaEquiv (_ ≫ φ.left))
    rw [yonedaEquiv_naturality, ← Category.assoc]
    congr 2
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, pullback.lift_fst, ← yoneda.map_comp]
      exact congrArg yoneda.map (congrArg CommaMorphism.left (Over.w f.unop)).symm
    · rw [pullback.lift_snd, Category.assoc, pullback.lift_snd]
      exact (yonedaEquiv_symm_naturality_left _ _ _).symm

/-- The value of a restricted morphism `V ×_T Z ⟶ X`. -/
private theorem relHomToPresheafHom_app_val (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (V : Over T) (φ : (RelHom(d, x)).obj (op V)) {W : C}
    (m : yoneda.obj W ⟶ pullback (yoneda.map V.hom) d) (u : W ⟶ V.left)
    (hu : yoneda.map u = m ≫ pullback.fst _ _)
    (ζ : OverArrows d (yoneda.map (u ≫ V.hom)))
    (hζ : ζ.val = yonedaEquiv (m ≫ pullback.snd _ _)) :
    (((relHomToPresheafHom d x V φ).app
      (op (Over.mk (Over.homMk u rfl : Over.mk (u ≫ V.hom) ⟶ V))) ζ : OverArrows x _)).val =
      yonedaEquiv (m ≫ φ.left) := by
  change yonedaEquiv (_ ≫ φ.left) = _
  congr 2
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact hu
  · exact (pullback.lift_snd _ _ _).trans (by rw [hζ, Equiv.symm_apply_apply])

/-- The value of a morphism of restricted presheaves is natural. -/
private theorem presheafHom_app_val_map (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (V : Over T)
    (α : (presheafHom ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk d))
      ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk x))).obj (op V))
    (U : Over V) {W : C} (f : W ⟶ U.left.left) (u : W ⟶ V.left) (hu : u = f ≫ U.hom.left)
    (ζ : OverArrows d (yoneda.map U.left.hom)) (ζ' : OverArrows d (yoneda.map (u ≫ V.hom)))
    (hζ : ζ'.val = Z.map f.op ζ.val) :
    ((α.app (op (Over.mk (Over.homMk u rfl : Over.mk (u ≫ V.hom) ⟶ V))) ζ' :
      OverArrows x _)).val =
      X.map f.op ((α.app (op U) ζ : OverArrows x _)).val := by
  subst hu
  let k : Over.mk (Over.homMk (f ≫ U.hom.left) rfl :
      Over.mk ((f ≫ U.hom.left) ≫ V.hom) ⟶ V) ⟶ U :=
    Over.homMk (Over.homMk f (by
      change f ≫ U.left.hom = (f ≫ U.hom.left) ≫ V.hom
      rw [Category.assoc, Over.w])) (by
      apply Over.OverMorphism.ext
      rfl)
  have h := NatTrans.naturality_apply α k.op ζ
  have h2 : (((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk d)).map
      ((Over.forget V).map k).op ζ : OverArrows d _) = ζ' := OverArrows.ext hζ.symm
  have h3 : α.app (op (Over.mk (Over.homMk (f ≫ U.hom.left) rfl :
      Over.mk ((f ≫ U.hom.left) ≫ V.hom) ⟶ V))) ζ' =
      ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk x)).map
        ((Over.forget V).map k).op (α.app (op U) ζ) :=
    (congrArg (fun z => α.app (op (Over.mk (Over.homMk (f ≫ U.hom.left) rfl :
      Over.mk ((f ≫ U.hom.left) ≫ V.hom) ⟶ V))) z) h2.symm).trans h
  exact congrArg OverArrows.val h3

/-- Every morphism of restricted presheaves comes from exactly one morphism `V ×_T Z ⟶ X`. -/
private theorem relHomToPresheafHom_bijective (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T)
    (V : Over T) : Function.Bijective (relHomToPresheafHom d x V) := by
  have hmem : ∀ {W : Cᵒᵖ} (p : (pullback (yoneda.map V.hom) d).obj W),
      d.app W ((pullback.snd (yoneda.map V.hom) d).app W p) =
        yonedaEquiv (yoneda.map ((pullback.fst (yoneda.map V.hom) d).app W p ≫ V.hom)) := by
    intro W p
    rw [yonedaEquiv_yoneda_map]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := yoneda.map V.hom) (g := d)) W) p).symm
  constructor
  · intro φ φ' h
    apply Over.OverMorphism.ext
    refine presheaf_hom_ext_of_yoneda fun W m => yonedaEquiv.injective ?_
    let u : W ⟶ V.left := yoneda.preimage (m ≫ pullback.fst (yoneda.map V.hom) d)
    have hu : yoneda.map u = m ≫ pullback.fst (yoneda.map V.hom) d := yoneda.map_preimage _
    let ζ : OverArrows d (yoneda.map (u ≫ V.hom)) :=
      ⟨yonedaEquiv (m ≫ pullback.snd (yoneda.map V.hom) d), ⟨by
        rw [← yonedaEquiv_comp, Category.assoc, ← pullback.condition, yoneda.map_comp, hu,
          Category.assoc]⟩⟩
    rw [← relHomToPresheafHom_app_val d x V φ m u hu ζ rfl,
      ← relHomToPresheafHom_app_val d x V φ' m u hu ζ rfl, h]
  · intro α
    let f : pullback (yoneda.map V.hom) d ⟶ X :=
      { app := fun W => ↾fun p =>
          ((α.app (op (Over.mk (Over.homMk ((pullback.fst (yoneda.map V.hom) d).app W p) rfl :
            Over.mk ((pullback.fst (yoneda.map V.hom) d).app W p ≫ V.hom) ⟶ V)))
            (⟨(pullback.snd (yoneda.map V.hom) d).app W p, ⟨hmem p⟩⟩ : OverArrows d _) :
              OverArrows x _)).val
        naturality := fun W W' g => by
          ext p
          exact presheafHom_app_val_map d x V α
            (Over.mk (Over.homMk ((pullback.fst (yoneda.map V.hom) d).app W p) rfl :
              Over.mk ((pullback.fst (yoneda.map V.hom) d).app W p ≫ V.hom) ⟶ V)) g.unop _
            (NatTrans.naturality_apply (pullback.fst (yoneda.map V.hom) d) g p)
            ⟨(pullback.snd (yoneda.map V.hom) d).app W p, ⟨hmem p⟩⟩ _
            (NatTrans.naturality_apply (pullback.snd (yoneda.map V.hom) d) g p) }
    have hf : f ≫ x = pullback.snd (yoneda.map V.hom) d ≫ d := by
      ext W p
      refine (OverArrows.app_val (α.app (op (Over.mk (Over.homMk
        ((pullback.fst (yoneda.map V.hom) d).app W p) rfl :
          Over.mk ((pullback.fst (yoneda.map V.hom) d).app W p ≫ V.hom) ⟶ V)))
          (⟨(pullback.snd (yoneda.map V.hom) d).app W p, ⟨hmem p⟩⟩ : OverArrows d _))).trans ?_
      exact (hmem p).symm
    refine ⟨Over.homMk f hf, ?_⟩
    refine NatTrans.ext (funext fun U => ?_)
    ext ζ
    apply OverArrows.ext
    have hc : yoneda.map U.unop.hom.left ≫ yoneda.map V.hom =
        yonedaEquiv.symm (OverArrows.val (η := d) (s := yoneda.map U.unop.left.hom) ζ) ≫ d :=
      ((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map (Over.w U.unop.hom))).trans
        (overArrows_symm_val_comp (η := d) (s := yoneda.map U.unop.left.hom) ζ).symm
    change yonedaEquiv (_ ≫ f) = _
    rw [yonedaEquiv_comp]
    refine (presheafHom_app_val_map d x V α U.unop (𝟙 _) _ ?_ ζ _ ?_).trans ?_
    · rw [Category.id_comp]
      have h := congrArg yonedaEquiv (pullback.lift_fst _ _ hc)
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
      exact h
    · rw [op_id, CategoryTheory.Functor.map_id]
      have h := congrArg yonedaEquiv (pullback.lift_snd _ _ hc)
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at h
      exact h
    · rw [op_id, CategoryTheory.Functor.map_id]
      rfl

/-- If `X` is a sheaf, so is the presheaf `V ↦ Hom_T(V ×_T Z, X)` on the category over `T`. -/
theorem isSheaf_relativeHom (J : GrothendieckTopology C) (hT : Presieve.IsSheaf J (yoneda.obj T))
    (d : Z ⟶ yoneda.obj T) (x : X ⟶ yoneda.obj T) (hX : Presieve.IsSheaf J X) :
    Presieve.IsSheaf (J.over T) (RelHom(d, x)) := by
  have h1 : Presheaf.IsSheaf (J.over T)
      ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk x)) :=
    (isSheaf_iff_isSheaf_of_type _ _).2
      ((GrothendieckTopology.isSheaf_overYonedaEquivPresheafOver_iff J hT (Over.mk x)).2 hX)
  have h2 := (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.IsSheaf.hom
    ((TauCeti.overYonedaEquivPresheafOver T).functor.obj (Over.mk d)) _ h1)
  refine Presieve.isSheaf_iso (J.over T) (NatIso.ofComponents (fun V =>
    (Equiv.ofBijective _ (relHomToPresheafHom_bijective d x V.unop)).toIso) ?_).symm h2
  intro V V' g
  ext φ
  refine NatTrans.ext (funext fun U => ?_)
  ext ζ
  apply OverArrows.ext
  change yonedaEquiv (_ ≫ (pullback.lift _ _ _ ≫ φ.left)) = yonedaEquiv (_ ≫ φ.left)
  rw [← Category.assoc]
  congr 2
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ yoneda.map g.unop.left)
      (pullback.lift_fst _ _ _)).trans
        ((yoneda.map_comp _ _).symm.trans (pullback.lift_fst _ _ _).symm))
  · rw [Category.assoc, pullback.lift_snd]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

end HodgeAtoms.Stack
