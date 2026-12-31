module

public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit_exists.common_stage_category
public import HodgeAtoms.Nodes.«def».stack_layer.pointwise_stack_bicolimit
import HodgeAtoms.Nodes.«def».stack_layer.filtered_bicolimit_of_stacks.objectwise_common_stage_bicolimit.api
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import StacksFrontier.CategoryTheory.CompositeCancellation

/-!
# The objectwise filtered bicolimit as a pseudofunctor, and its cocones

For a filtered diagram `D` of stacks in groupoids on `(C, J)` whose common-stage morphism classes
are small, the categories `CommonStage.Obj J D U` form a pseudofunctor `CommonStage.Q J D` on
`Cᵒᵖ`, by restriction of representatives along maps of the site. The stage inclusions
`x ↦ (i, x)` form a pseudococone `CommonStage.qCocone J D` on the underlying diagram of `D`,
whose comparison cells are the classes of the comparison representatives; evaluated at each
object `U`, they form a pseudococone `CommonStage.evalCocone J D U` of categories. Both are
bicolimits (`evalCocone_isBicolimit`, `qCocone_isBicolimit`), which gives the pointwise
presentation `CommonStage.exists_pointwise_presentation`.
-/

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z

namespace HodgeAtoms.CommonStage

open ObjectwiseBicolimitHomRep

variable {C : Type u} [Category.{v} C] {I : Type z} [Category.{w} I]
variable (J : GrothendieckTopology C)
variable (D : LocallyDiscrete I ⥤ᵖ StackInGroupoidsOn.{u, v, w, z} (C := C) J)
variable [IsFiltered I] [SmallHoms J D]

/-- The stage inclusion at `U`: `x ↦ (i, x)`, with a morphism sent to the class of its
identity-stage representative. -/
private noncomputable def legFunctor (U : C) (i : I) :
    (D.obj ⟨i⟩).val.obj ⟨op U⟩ ⥤ Obj J D U where
  obj x := ⟨i, x⟩
  map φ := homMk J D (ofHom i φ)
  map_id x := (id_eq J D i x).symm
  map_comp φ ψ := by
    rw [homMk_comp, homMk_eq_iff]
    exact ofHom_comp i φ ψ

/-- The stage inclusion sends a morphism to the class of its identity-stage representative. -/
private theorem legFunctor_map (U : C) (i : I) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    (legFunctor J D U i).map φ = homMk J D (ofHom i φ) := by rfl

/-- Restriction of a morphism along `f : V ⟶ U`, by restricting a representative. -/
private noncomputable def resHom {V U : C} (f : V ⟶ U) {a b : Obj J D U} (φ : a ⟶ b) :
    (⟨a.stage, ((D.obj ⟨a.stage⟩).val.map ⟨f.op⟩).toFunctor.obj a.pt⟩ : Obj J D V) ⟶
      ⟨b.stage, ((D.obj ⟨b.stage⟩).val.map ⟨f.op⟩).toFunctor.obj b.pt⟩ :=
  equivShrink.{w} _ (Quotient.lift
    (fun r => (⟦r.restrict f⟧ : HomQuot J D
      (⟨a.stage, ((D.obj ⟨a.stage⟩).val.map ⟨f.op⟩).toFunctor.obj a.pt⟩ : Obj J D V)
      ⟨b.stage, ((D.obj ⟨b.stage⟩).val.map ⟨f.op⟩).toFunctor.obj b.pt⟩))
    (fun _ _ (h : Agree _ _) => Quotient.sound (restrict_agree f h)) ((equivShrink.{w} _).symm φ))

/-- Restriction of a class is the class of the restricted representative. -/
private theorem resHom_homMk {V U : C} (f : V ⟶ U) {i j : I}
    {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩} {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    resHom J D f (homMk J D r) = homMk J D (r.restrict f) := by
  simp only [homMk_def]
  unfold resHom
  rw [Equiv.symm_apply_apply]
  rfl

/-- Restriction along `f : V ⟶ U` as a functor between the objectwise bicolimit categories. -/
private noncomputable def resFunctor {V U : C} (f : V ⟶ U) : Obj J D U ⥤ Obj J D V where
  obj a := ⟨a.stage, ((D.obj ⟨a.stage⟩).val.map ⟨f.op⟩).toFunctor.obj a.pt⟩
  map φ := resHom J D f φ
  map_id a := by
    show resHom J D f (𝟙 (⟨a.stage, a.pt⟩ : Obj J D U)) =
      𝟙 (⟨a.stage, ((D.obj ⟨a.stage⟩).val.map ⟨f.op⟩).toFunctor.obj a.pt⟩ : Obj J D V)
    rw [id_eq, id_eq, resHom_homMk, homMk_eq_iff]
    have h := restrict_ofHom (J := J) (D := D) f a.stage (𝟙 a.pt)
    rwa [CategoryTheory.Functor.map_id] at h
  map_comp {a b c} φ ψ := by
    obtain ⟨r, rfl⟩ := homMk_surjective J D φ
    obtain ⟨s, rfl⟩ := homMk_surjective J D ψ
    rw [homMk_comp, resHom_homMk, resHom_homMk, resHom_homMk, homMk_comp, homMk_eq_iff,
      compRep_eq, compRep_eq]
    refine agree_trans (restrict_compAt f r s _ _ _ _)
      (compAt_agree ?_ ?_ _ _ _ _ _ _ _ _)
    · rw [restrict_eq]
      exact agree_refl _
    · rw [restrict_eq]
      exact agree_refl _

/-- The restriction functor acts on morphisms by restriction of classes. -/
private theorem resFunctor_map {V U : C} (f : V ⟶ U) {a b : Obj J D U} (φ : a ⟶ b) :
    (resFunctor J D f).map φ = resHom J D f φ := by rfl

/-- The unit comparison of the restriction functors. -/
private noncomputable def mapIdIso (b : Cᵒᵖ) :
    (resFunctor J D (𝟙 b).unop).toCatHom ≅ 𝟙 (Cat.of (Obj J D b.unop)) :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun c => (legFunctor J D b.unop c.stage).mapIso
      ((Cat.Hom.toNatIso ((D.obj ⟨c.stage⟩).val.mapId ⟨b⟩)).app c.pt))
    (fun {c c'} φ => by
      obtain ⟨r, rfl⟩ := homMk_surjective J D φ
      simp only [Functor.mapIso_hom, Functor.id_map, legFunctor_map, resFunctor_map,
        resHom_homMk]
      erw [homMk_comp, homMk_comp]
      exact (homMk_eq_iff J D _ _).2 (restrict_id_natural r)))

/-- The composition comparison of the restriction functors. -/
private noncomputable def mapCompIso {b₀ b₁ b₂ : Cᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (resFunctor J D (f ≫ g).unop).toCatHom ≅
      (resFunctor J D f.unop).toCatHom ≫ (resFunctor J D g.unop).toCatHom :=
  Cat.Hom.isoMk (NatIso.ofComponents
    (fun c => (legFunctor J D b₂.unop c.stage).mapIso
      ((Cat.Hom.toNatIso ((D.obj ⟨c.stage⟩).val.mapComp ⟨f⟩ ⟨g⟩)).app c.pt))
    (fun {c c'} φ => by
      obtain ⟨r, rfl⟩ := homMk_surjective J D φ
      simp only [Functor.mapIso_hom, Functor.comp_map, legFunctor_map]
      erw [resFunctor_map, resFunctor_map, resHom_homMk, resFunctor_map, resHom_homMk,
        resHom_homMk, homMk_comp, homMk_comp]
      exact (homMk_eq_iff J D _ _).2 (restrict_comp_natural g.unop f.unop r)))

/-- Restriction of the image of a morphism under a stage inclusion. -/
private theorem res_map_leg (i : I) {b b' : Cᵒᵖ} (a : b ⟶ b')
    {x y : (D.obj ⟨i⟩).val.obj ⟨b⟩} (φ : x ⟶ y) :
    (resFunctor J D a.unop).toCatHom.toFunctor.map ((legFunctor J D b.unop i).map φ) =
      (legFunctor J D b'.unop i).map (((D.obj ⟨i⟩).val.map ⟨a⟩).toFunctor.map φ) := by
  erw [resFunctor_map, legFunctor_map, resHom_homMk, legFunctor_map]
  exact (homMk_eq_iff J D _ _).2 (restrict_ofHom a.unop i φ)

/-- Components of the composition comparison of the restriction functors. -/
private theorem mapCompIso_hom_app {b₀ b₁ b₂ : Cᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (c : Obj J D b₀.unop) :
    (mapCompIso J D f g).hom.toNatTrans.app c =
      (legFunctor J D b₂.unop c.stage).map
        (((D.obj ⟨c.stage⟩).val.mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans.app c.pt) := by rfl

/-- Components of the inverse composition comparison of the restriction functors. -/
private theorem mapCompIso_inv_app {b₀ b₁ b₂ : Cᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
    (c : Obj J D b₀.unop) :
    (mapCompIso J D f g).inv.toNatTrans.app c =
      (legFunctor J D b₂.unop c.stage).map
        (((D.obj ⟨c.stage⟩).val.mapComp ⟨f⟩ ⟨g⟩).inv.toNatTrans.app c.pt) := by rfl

/-- Components of the unit comparison of the restriction functors. -/
private theorem mapIdIso_hom_app (b : Cᵒᵖ) (c : Obj J D b.unop) :
    (mapIdIso J D b).hom.toNatTrans.app c =
      (legFunctor J D b.unop c.stage).map
        (((D.obj ⟨c.stage⟩).val.mapId ⟨b⟩).hom.toNatTrans.app c.pt) := by rfl

/-- Cancellation of an inserted unit cell, up to canonical identifications. -/
private theorem unit_aux {B : Type*} [Category B] {A A' A'' Q R S : B} (a : A = A') (b : A' = A'')
    (ivL : A'' ⟶ Q) (hvL hvL' : Q ⟶ R) (c : R = S) (d : A = S) (h : A'' = R)
    (hh : hvL = hvL') (hc : ivL ≫ hvL' = eqToHom h) :
    (eqToHom a ≫ eqToHom b ≫ ivL) ≫ hvL ≫ eqToHom c = eqToHom d := by
  subst a b c hh
  subst h
  simp [hc]

/-- Reassociation with a rewritten factor. -/
private theorem assocRewrite_aux {B : Type*} [Category B] {X1 X2 X3 X4 X5 X6 : B} (A : X1 ⟶ X2)
    (r s : X2 ⟶ X3) (hrs : r = s) (e1 : X3 ⟶ X4) (C : X4 ⟶ X5) (E : X5 ⟶ X6) (e2 : X1 ⟶ X6)
    (key : e2 = A ≫ s ≫ e1 ≫ C ≫ E) : A ≫ r ≫ e1 ≫ C ≫ E = e2 := by
  subst hrs
  exact key.symm

/-- A composite with identities and a functor applied to an identity. -/
private theorem comp_aux {B : Type*} [Category B] {X Y : B} (A : X ⟶ Y) (r : Y ⟶ Y)
    (hr : r = 𝟙 Y) : 𝟙 X ≫ A = A ≫ 𝟙 Y ≫ 𝟙 Y ≫ 𝟙 Y ≫ r ≫ 𝟙 Y := by
  subst hr
  simp

/-- Associativity coherence of the restriction comparisons. -/
private theorem mapComp_associator {b₀ b₁ b₂ b₃ : Cᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) (h : b₂ ⟶ b₃) :
    (mapCompIso J D (f ≫ g) h).hom ≫
        (mapCompIso J D f g).hom ▷ (resFunctor J D h.unop).toCatHom ≫
          (α_ (resFunctor J D f.unop).toCatHom (resFunctor J D g.unop).toCatHom
            (resFunctor J D h.unop).toCatHom).hom ≫
            (resFunctor J D f.unop).toCatHom ◁ (mapCompIso J D g h).inv ≫
              (mapCompIso J D f (g ≫ h)).inv = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  ext c
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, mapCompIso_hom_app,
    mapCompIso_inv_app]
  have hα : (Bicategory.associator (a := (⟨b₀⟩ : LocallyDiscrete Cᵒᵖ)) (b := ⟨b₁⟩) (c := ⟨b₂⟩)
      (d := ⟨b₃⟩) (Discrete.mk f) (Discrete.mk g) (Discrete.mk h)).hom =
      eqToHom (Category.assoc _ _ _) := Subsingleton.elim _ _
  have key := congrArg (fun t => t.toNatTrans.app c.pt)
    ((D.obj ⟨c.stage⟩).val.map₂_associator ⟨f⟩ ⟨g⟩ ⟨h⟩)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
    Cat.associator_hom_app] at key
  rw [hα] at key
  rw [PrelaxFunctor.map₂_eqToHom] at key
  simp only [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app] at key
  have key' := congrArg (legFunctor J D b₃.unop c.stage).map key
  simp only [Functor.map_comp, eqToHom_map] at key'
  exact assocRewrite_aux _ _ _ (res_map_leg J D c.stage h _) _ _ _ _ key'

/-- Left unit coherence of the restriction comparisons. -/
private theorem mapComp_leftUnitor {b₀ b₁ : Cᵒᵖ} (f : b₀ ⟶ b₁) :
    (mapCompIso J D (𝟙 b₀) f).hom ≫ (mapIdIso J D b₀).hom ▷ (resFunctor J D f.unop).toCatHom ≫
      (λ_ (resFunctor J D f.unop).toCatHom).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  ext c
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app,
    Cat.leftUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, mapCompIso_hom_app,
    mapIdIso_hom_app]
  have hρ : (Bicategory.leftUnitor (a := (⟨b₀⟩ : LocallyDiscrete Cᵒᵖ)) (b := ⟨b₁⟩)
      (Discrete.mk f)).hom = eqToHom (Category.id_comp _) := Subsingleton.elim _ _
  have key := congrArg (fun t => t.toNatTrans.app c.pt)
    ((D.obj ⟨c.stage⟩).val.mapComp_id_left_hom (Discrete.mk f))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_inv_app] at key
  rw [hρ, PrelaxFunctor.map₂_eqToHom] at key
  simp only [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app] at key
  have key' := congrArg (legFunctor J D b₁.unop c.stage).map key
  simp only [Functor.map_comp, eqToHom_map] at key'
  have hinv : ((D.obj ⟨c.stage⟩).val.mapId ⟨b₀⟩).inv.toNatTrans.app c.pt ≫
      ((D.obj ⟨c.stage⟩).val.mapId ⟨b₀⟩).hom.toNatTrans.app c.pt = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app c.pt)
      ((D.obj ⟨c.stage⟩).val.mapId ⟨b₀⟩).inv_hom_id
  have hcan := Stacks.CategoryTheory.map_comp_cancel (legFunctor J D b₁.unop c.stage)
    (Stacks.CategoryTheory.map_comp_cancel ((D.obj ⟨c.stage⟩).val.map ⟨f⟩).toFunctor hinv)
  refine (congrArg (fun t => t ≫ _) key').trans ?_
  exact unit_aux _ _ _ _ _ _ _ _ (res_map_leg J D c.stage f _)
    (hcan.trans (eqToHom_refl _ rfl).symm)

/-- Right unit coherence of the restriction comparisons. -/
private theorem mapComp_rightUnitor {b₀ b₁ : Cᵒᵖ} (f : b₀ ⟶ b₁) :
    (mapCompIso J D f (𝟙 b₁)).hom ≫ (resFunctor J D f.unop).toCatHom ◁ (mapIdIso J D b₁).hom ≫
      (ρ_ (resFunctor J D f.unop).toCatHom).hom = eqToHom (by simp) := by
  apply Cat.Hom₂.ext
  ext c
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app,
    Cat.rightUnitor_hom_app, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app, mapCompIso_hom_app,
    mapIdIso_hom_app]
  have hρ : (Bicategory.rightUnitor (a := (⟨b₀⟩ : LocallyDiscrete Cᵒᵖ)) (b := ⟨b₁⟩)
      (Discrete.mk f)).hom = eqToHom (Category.comp_id _) := Subsingleton.elim _ _
  have key := congrArg (fun t => t.toNatTrans.app c.pt)
    ((D.obj ⟨c.stage⟩).val.mapComp_id_right_hom (Discrete.mk f))
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_inv_app] at key
  rw [hρ, PrelaxFunctor.map₂_eqToHom] at key
  simp only [Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app] at key
  have key' := congrArg (legFunctor J D b₁.unop c.stage).map key
  simp only [Functor.map_comp, eqToHom_map] at key'
  have hinv : ((D.obj ⟨c.stage⟩).val.mapId ⟨b₁⟩).inv.toNatTrans.app
      (((D.obj ⟨c.stage⟩).val.map ⟨f⟩).toFunctor.obj c.pt) ≫
      ((D.obj ⟨c.stage⟩).val.mapId ⟨b₁⟩).hom.toNatTrans.app
      (((D.obj ⟨c.stage⟩).val.map ⟨f⟩).toFunctor.obj c.pt) = 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app (((D.obj ⟨c.stage⟩).val.map ⟨f⟩).toFunctor.obj c.pt))
      ((D.obj ⟨c.stage⟩).val.mapId ⟨b₁⟩).inv_hom_id
  have hcan := Stacks.CategoryTheory.map_comp_cancel (legFunctor J D b₁.unop c.stage) hinv
  refine (congrArg (fun t => t ≫ _) key').trans ?_
  exact unit_aux _ _ _ _ _ _ _ _ rfl (hcan.trans (eqToHom_refl _ rfl).symm)

/-- The objectwise filtered bicolimit pseudofunctor. -/
private noncomputable def Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z} :=
  LocallyDiscrete.mkPseudofunctor (fun b => Cat.of (Obj J D b.unop))
    (fun f => (resFunctor J D f.unop).toCatHom) (mapIdIso J D) (fun f g => mapCompIso J D f g)
    (mapComp_associator J D) (mapComp_leftUnitor J D) (mapComp_rightUnitor J D)

/-- The category of the objectwise bicolimit pseudofunctor at `b` is `Obj J D b.unop`. -/
private theorem Q_obj (b : Cᵒᵖ) : (Q J D).obj ⟨b⟩ = Cat.of (Obj J D b.unop) := by rfl

/-- Every value of the objectwise filtered bicolimit pseudofunctor is a groupoid. -/
private theorem Q_isGroupoid (b : Cᵒᵖ) : IsGroupoid ((Q J D).obj ⟨b⟩) :=
  isGroupoid J D b.unop

/-- The naturality cell of a stage inclusion: the identity on objects. -/
private noncomputable def legNat (i : I) {b b' : Cᵒᵖ} (a : b ⟶ b') :
    (D.obj ⟨i⟩).val.map ⟨a⟩ ≫ (legFunctor J D b'.unop i).toCatHom ≅
      (legFunctor J D b.unop i).toCatHom ≫ (resFunctor J D a.unop).toCatHom :=
  Cat.Hom.isoMk (F := ((D.obj ⟨i⟩).val.map ⟨a⟩).toFunctor ⋙ legFunctor J D b'.unop i)
    (G := legFunctor J D b.unop i ⋙ resFunctor J D a.unop)
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x x'} φ => by
      simp only [Functor.comp_map, legFunctor_map, Iso.refl_hom]
      erw [Category.comp_id, Category.id_comp, resFunctor_map, resHom_homMk]
      exact (homMk_eq_iff J D _ _).2 (agree_symm (restrict_ofHom a.unop i φ))))

/-- The unit axiom of the stage inclusion at `i`. -/
private theorem legNat_id (i : I) (b : LocallyDiscrete Cᵒᵖ) :
    (legNat J D i (𝟙 b.as)).hom ≫
        (legFunctor J D b.as.unop i).toCatHom ◁ ((Q J D).mapId b).hom =
      ((D.obj ⟨i⟩).val.mapId b).hom ▷ (legFunctor J D b.as.unop i).toCatHom ≫
        (λ_ (legFunctor J D b.as.unop i).toCatHom).hom ≫
          (ρ_ (legFunctor J D b.as.unop i).toCatHom).inv := by
  apply Cat.Hom₂.ext
  ext x
  show 𝟙 _ ≫ (legFunctor J D b.as.unop i).map (((D.obj ⟨i⟩).val.mapId b).hom.toNatTrans.app x) =
    (legFunctor J D b.as.unop i).map (((D.obj ⟨i⟩).val.mapId b).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]

/-- The composition axiom of the stage inclusion at `i`. -/
private theorem legNat_comp (i : I) {b₀ b₁ b₂ : LocallyDiscrete Cᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂) :
    (legNat J D i (f ≫ g).as).hom ≫
        (legFunctor J D b₀.as.unop i).toCatHom ◁ ((Q J D).mapComp f g).hom =
      ((D.obj ⟨i⟩).val.mapComp f g).hom ▷ (legFunctor J D b₂.as.unop i).toCatHom ≫
        (α_ _ _ _).hom ≫ (D.obj ⟨i⟩).val.map f ◁ (legNat J D i g.as).hom ≫
          (α_ _ _ _).inv ≫ (legNat J D i f.as).hom ▷ (Q J D).map g ≫ (α_ _ _ _).hom := by
  apply Cat.Hom₂.ext
  ext x
  show 𝟙 _ ≫ (legFunctor J D b₂.as.unop i).map (((D.obj ⟨i⟩).val.mapComp f g).hom.toNatTrans.app x) =
    (legFunctor J D b₂.as.unop i).map (((D.obj ⟨i⟩).val.mapComp f g).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (resFunctor J D g.as.unop).map
        (𝟙 ((legFunctor J D b₁.as.unop i).obj (((D.obj ⟨i⟩).val.map f).toFunctor.obj x))) ≫ 𝟙 _
  exact comp_aux _ _ ((resFunctor J D g.as.unop).map_id _)

/-- The stage inclusion at `i` as a strong transformation. -/
private noncomputable def leg (i : I) : (D.obj ⟨i⟩).val ⟶ Q J D :=
  Stacks.CategoryTheory.Pseudofunctor.strongTransOfIsLocallyDiscrete _ _
    (fun b => (legFunctor J D b.as.unop i).toCatHom) (fun a => legNat J D i a.as)
    (fun b => legNat_id J D i b) (fun f g => legNat_comp J D i f g)

/-- The comparison isomorphism at `U` along `a : i ⟶ j`, with components the classes of the
comparison representatives. -/
private noncomputable def compareIso (U : C) {i j : I} (a : i ⟶ j) :
    (D.map ⟨a⟩).hom.app ⟨op U⟩ ≫ (legFunctor J D U j).toCatHom ≅
      (legFunctor J D U i).toCatHom :=
  Cat.Hom.isoMk (F := ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor ⋙ legFunctor J D U j)
    (G := legFunctor J D U i)
    (NatIso.ofComponents
      (fun x =>
        { hom := homMk J D (compareHomRep a x)
          inv := homMk J D (compareInvRep a x)
          hom_inv_id := by
            erw [homMk_comp]
            exact ((homMk_eq_iff J D _ _).2 (compareHom_compareInv a x)).trans (id_eq J D j _).symm
          inv_hom_id := by
            erw [homMk_comp]
            exact ((homMk_eq_iff J D _ _).2 (compareInv_compareHom a x)).trans (id_eq J D i x).symm })
      (fun {x x'} φ => by
        simp only [Functor.comp_map, legFunctor_map]
        erw [homMk_comp, homMk_comp]
        exact (homMk_eq_iff J D _ _).2 (compareHom_natural a φ)))

/-- The evaluated diagram at `U`. -/
private abbrev evalDiagram (U : C) : LocallyDiscrete I ⥤ᵖ Cat.{w, z} :=
  (D.comp (stackUnderlying J)).comp (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} ⟨op U⟩)

/-- Evaluation of the unit cell of the evaluated diagram. -/
private theorem evalMapId_hom_app (U : C) (i : I) (y : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((evalDiagram J D U).mapId ⟨i⟩).hom.toNatTrans.app y =
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y := by
  exact (Category.comp_id _).trans (Category.comp_id _)

/-- Evaluation of the composition cell of the evaluated diagram. -/
private theorem evalMapComp_hom_app (U : C) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((evalDiagram J D U).mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans.app x =
      ((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x := by
  first
  | exact (Category.comp_id _).trans (Category.comp_id _)
  | (show (((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ 𝟙 _) ≫ 𝟙 _ = _
     rw [Category.comp_id, Category.comp_id])

/-- Reassociating a triple composite with an inserted identity. -/
private theorem assoc_aux {E : Type*} [Category E] {a b c d : E} {P P' : a ⟶ b} {Q : b ⟶ c}
    {R : c ⟶ d} {PQ : a ⟶ c} {T PQR : a ⟶ d} (h : T = PQR) (h1 : PQ ≫ R = PQR)
    (h2 : P ≫ Q = PQ) (hP : P = P') : T = P' ≫ 𝟙 b ≫ Q ≫ R := by
  subst hP
  rw [h, ← h1, ← h2, Category.id_comp, Category.assoc]

/-- Unit coherence of the comparison cells at `U`. -/
private theorem compareIso_id (U : C) (i : I) :
    (compareIso J D U (𝟙 i)).hom =
      ((evalDiagram J D U).mapId ⟨i⟩).hom ▷ (legFunctor J D U i).toCatHom ≫
        (λ_ (legFunctor J D U i).toCatHom).hom := by
  ext x
  show homMk J D (compareHomRep (𝟙 i) x) =
    (legFunctor J D U i).map (((evalDiagram J D U).mapId ⟨i⟩).hom.toNatTrans.app x) ≫ 𝟙 _
  exact ((homMk_eq_iff J D _ _).2 (compareHom_id i x)).trans
    (((legFunctor_map J D U i _).symm.trans
      (congrArg (legFunctor J D U i).map (evalMapId_hom_app J D U i x).symm)).trans
        (Category.comp_id _).symm)

/-- Composition coherence of the comparison cells at `U`. -/
private theorem compareIso_comp (U : C) {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (compareIso J D U (f ≫ g)).hom =
      ((evalDiagram J D U).mapComp ⟨f⟩ ⟨g⟩).hom ▷ (legFunctor J D U k).toCatHom ≫
        (α_ _ _ _).hom ≫ (evalDiagram J D U).map ⟨f⟩ ◁ (compareIso J D U g).hom ≫
          (compareIso J D U f).hom := by
  ext x
  show homMk J D (compareHomRep (f ≫ g) x) =
    (legFunctor J D U k).map (((evalDiagram J D U).mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ homMk J D (compareHomRep g (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x)) ≫
        homMk J D (compareHomRep f x)
  exact assoc_aux ((homMk_eq_iff J D _ _).2 (compareHom_comp f g x)) (homMk_comp J D _ _)
    (homMk_comp J D _ _) ((legFunctor_map J D U k _).symm.trans
      (congrArg (legFunctor J D U k).map (evalMapComp_hom_app J D U f g x).symm))

/-- The pseudococone of stage inclusions at `U`, in categories. -/
private noncomputable def evalCocone (U : C) :
    BicategoricalCocone (evalDiagram J D U) ((Q J D).obj ⟨op U⟩) where
  leg i := (legFunctor J D U i).toCatHom
  compare a := compareIso J D U a
  compare_id i := compareIso_id J D U i
  compare_comp f g := compareIso_comp J D U f g

section EvalLift

/-- The image of a common-stage representative under a pseudococone of categories at `U`:
the inverse comparison along the first arrow, the image of the morphism at the common stage,
and the comparison along the second arrow. -/
private noncomputable def mapRep (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    (c.leg i).toFunctor.obj x ⟶ (c.leg j).toFunctor.obj y :=
  (c.compare r.fi).inv.toNatTrans.app x ≫ (c.leg r.k).toFunctor.map r.mor ≫
    (c.compare r.fj).hom.toNatTrans.app y

/-- The unit cell of `D` at `U` and its inverse cancel. -/
private theorem mapId_inv_hom_app (U : C) (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).inv_hom_id

/-- The unit cell of `D` at `U` and its inverse cancel. -/
private theorem mapId_hom_inv_app (U : C) (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapId ⟨i⟩).hom_inv_id

/-- The composition cell of `D` at `U` and its inverse cancel. -/
private theorem mapComp_hom_inv_app (U : C) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapComp ⟨f⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapComp ⟨f⟩ ⟨g⟩).hom_inv_id

/-- The composition cell of `D` at `U` and its inverse cancel. -/
private theorem mapComp_inv_hom_app (U : C) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    ((D.mapComp ⟨f⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
      ((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x = 𝟙 _ :=
  congrArg (fun t => (t.hom.as.app ⟨op U⟩).toNatTrans.app x) (D.mapComp ⟨f⟩ ⟨g⟩).inv_hom_id

/-- A left inverse and a right inverse of the same arrow are equal. -/
private theorem inv_eq_aux {E : Type*} [Category E] {a b : E} {h : a ⟶ b} {k k' : b ⟶ a}
    (hk : k ≫ h = 𝟙 b) (hk' : h ≫ k' = 𝟙 a) : k = k' := by
  calc k = k ≫ h ≫ k' := by rw [hk', Category.comp_id]
    _ = k' := by rw [← Category.assoc, hk, Category.id_comp]

/-- A functor keeps a cancelling pair cancelling, in front of a further arrow. -/
private theorem map_cancel_comp_aux {E F : Type*} [Category E] [Category F] (G : E ⥤ F)
    {a b : E} {d : F} {u : a ⟶ b} {v : b ⟶ a} (h : u ≫ v = 𝟙 a) (w : G.obj a ⟶ d) :
    G.map u ≫ G.map v ≫ w = w := by
  rw [← Category.assoc, Stacks.CategoryTheory.map_comp_cancel G h, Category.id_comp]

/-- Conjugating the image of an arrow by images of inverse pairs. -/
private theorem map_conj_aux {E F : Type*} [Category E] [Category F] (G : E ⥤ F)
    {a b c d : E} {v : a ⟶ b} {u : b ⟶ a} {φ : a ⟶ c} {ψ : b ⟶ d} {v' : c ⟶ d} {u' : d ⟶ c}
    (hvu : v ≫ u = 𝟙 a) (hψ : u ≫ φ ≫ v' = ψ) (hvu' : v' ≫ u' = 𝟙 c) :
    G.map v ≫ G.map ψ ≫ G.map u' = G.map φ := by
  rw [← hψ, ← G.map_comp, ← G.map_comp]
  congr 1
  simp only [Category.assoc]
  rw [reassoc_of% hvu, hvu', Category.comp_id]

/-- Three cancelling pairs, composed. -/
private theorem comp3_cancel_aux {E : Type*} [Category E] {a b c d : E} {h1 : a ⟶ b}
    {h2 : b ⟶ c} {h3 : c ⟶ d} {k1 : b ⟶ a} {k2 : c ⟶ b} {k3 : d ⟶ c}
    (e1 : h1 ≫ k1 = 𝟙 a) (e2 : h2 ≫ k2 = 𝟙 b) (e3 : h3 ≫ k3 = 𝟙 c) :
    (h1 ≫ h2 ≫ h3) ≫ k3 ≫ k2 ≫ k1 = 𝟙 a := by
  simp only [Category.assoc]
  rw [reassoc_of% e3, reassoc_of% e2, e1]

/-- Passing a representative to a later stage, computed through a pseudococone. -/
private theorem pastRep_aux {E F : Type*} [Category E] [Category F] (G : E ⥤ F)
    {X Z Z' W : F} {a a' b b' : E}
    (A : X ⟶ Z) (B : Z ⟶ G.obj a') (H : G.obj a' ⟶ Z) (hBH : B ≫ H = 𝟙 Z)
    (v : a' ⟶ a) (u : a ⟶ a') (hvu : v ≫ u = 𝟙 a')
    (e1 : a' ⟶ a') (he1 : e1 = 𝟙 a') (φ : a' ⟶ b') (e2 : b' ⟶ b') (he2 : e2 = 𝟙 b')
    (v' : b' ⟶ b) (u' : b ⟶ b') (hvu' : v' ≫ u' = 𝟙 b')
    (Ch : G.obj b' ⟶ Z') (K : Z ⟶ Z') (hN : G.map φ ≫ Ch = H ≫ K) (Fin : Z' ⟶ W) :
    (A ≫ B ≫ G.map v) ≫ G.map (u ≫ e1 ≫ φ ≫ e2 ≫ v') ≫ G.map u' ≫ Ch ≫ Fin =
      A ≫ K ≫ Fin := by
  subst he1
  subst he2
  have h1 : G.map v ≫ G.map (u ≫ 𝟙 a' ≫ φ ≫ 𝟙 b' ≫ v') ≫ G.map u' = G.map φ :=
    map_conj_aux G hvu (by simp) hvu'
  calc (A ≫ B ≫ G.map v) ≫ G.map (u ≫ 𝟙 a' ≫ φ ≫ 𝟙 b' ≫ v') ≫ G.map u' ≫ Ch ≫ Fin
      = A ≫ B ≫ (G.map v ≫ G.map (u ≫ 𝟙 a' ≫ φ ≫ 𝟙 b' ≫ v') ≫ G.map u') ≫ Ch ≫ Fin := by
        simp only [Category.assoc]
    _ = A ≫ K ≫ Fin := by
        rw [h1, ← Category.assoc (G.map φ), hN]
        simp only [Category.assoc, reassoc_of% hBH]

/-- Composing at a common stage, computed through a pseudococone. -/
private theorem compAt_aux {E F : Type*} [Category E] [Category F] (G : E ⥤ F)
    {X Z W : F} {a b b' c : E} (A : X ⟶ G.obj a) (P : a ⟶ b) (e : b ⟶ b') (Q : b' ⟶ c)
    (Ch : G.obj c ⟶ W) (h1 : G.obj b ⟶ Z) (h2 : Z ⟶ G.obj b') (he : h1 ≫ h2 = G.map e) :
    A ≫ G.map (P ≫ e ≫ Q) ≫ Ch = (A ≫ G.map P ≫ h1) ≫ h2 ≫ G.map Q ≫ Ch := by
  rw [G.map_comp, G.map_comp, ← he]
  simp only [Category.assoc]

/-- The unit comparison cell of a pseudococone at `U`, at an object. -/
private theorem cmp_id_hom_app (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) (i : I) (y : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (c.compare (𝟙 i)).hom.toNatTrans.app y =
      (c.leg i).toFunctor.map (((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app y) := by
  have h : (c.compare (𝟙 i)).hom.toNatTrans.app y =
      (c.leg i).toFunctor.map (((evalDiagram J D U).mapId ⟨i⟩).hom.toNatTrans.app y) ≫ 𝟙 _ :=
    congrArg (fun t => t.toNatTrans.app y) (c.compare_id i)
  exact h.trans ((Category.comp_id _).trans
    (congrArg (c.leg i).toFunctor.map (evalMapId_hom_app J D U i y)))

/-- The inverse unit comparison cell of a pseudococone at `U`, at an object. -/
private theorem cmp_id_inv_app (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) (i : I) (y : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (c.compare (𝟙 i)).inv.toNatTrans.app y =
      (c.leg i).toFunctor.map (((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app y) := by
  refine inv_eq_aux (h := (c.compare (𝟙 i)).hom.toNatTrans.app y)
    (congrArg (fun t => t.toNatTrans.app y) (c.compare (𝟙 i)).inv_hom_id) ?_
  rw [cmp_id_hom_app J D U c i y]
  exact Stacks.CategoryTheory.map_comp_cancel (c.leg i).toFunctor (mapId_hom_inv_app J D U i y)

/-- The composite comparison cell of a pseudococone at `U`, at an object. -/
private theorem cmp_comp_hom_app (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (c.compare (f ≫ g)).hom.toNatTrans.app x =
      (c.leg k).toFunctor.map (((D.mapComp ⟨f⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x) ≫
        (c.compare g).hom.toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
          (c.compare f).hom.toNatTrans.app x := by
  have h : (c.compare (f ≫ g)).hom.toNatTrans.app x =
      (c.leg k).toFunctor.map (((evalDiagram J D U).mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (c.compare g).hom.toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
          (c.compare f).hom.toNatTrans.app x :=
    congrArg (fun t => t.toNatTrans.app x) (c.compare_comp f g)
  rw [h, Category.id_comp, evalMapComp_hom_app J D U f g x]
  try rfl

/-- The inverse composite comparison cell of a pseudococone at `U`, at an object. -/
private theorem cmp_comp_inv_app (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j k : I} (f : i ⟶ j) (g : j ⟶ k)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    (c.compare (f ≫ g)).inv.toNatTrans.app x =
      (c.compare f).inv.toNatTrans.app x ≫
        (c.compare g).inv.toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x) ≫
          (c.leg k).toFunctor.map (((D.mapComp ⟨f⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x) := by
  refine inv_eq_aux (h := (c.compare (f ≫ g)).hom.toNatTrans.app x)
    (congrArg (fun t => t.toNatTrans.app x) (c.compare (f ≫ g)).inv_hom_id) ?_
  rw [cmp_comp_hom_app J D U c f g x]
  exact comp3_cancel_aux (Stacks.CategoryTheory.map_comp_cancel (c.leg k).toFunctor (mapComp_hom_inv_app J D U f g x))
    (congrArg (fun t => t.toNatTrans.app (((D.map ⟨f⟩).hom.app ⟨op U⟩).toFunctor.obj x))
      (c.compare g).hom_inv_id)
    (congrArg (fun t => t.toNatTrans.app x) (c.compare f).hom_inv_id)

/-- Comparison cells along equal arrows cancel up to the transport between their sources. -/
private theorem cmp_hom_inv_eq (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {j m : I} (a b : j ⟶ m) (h : a = b)
    (y : (D.obj ⟨j⟩).val.obj ⟨op U⟩) :
    (c.compare a).hom.toNatTrans.app y ≫ (c.compare b).inv.toNatTrans.app y =
      (c.leg m).toFunctor.map (eqToHom (congrArg
        (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h)) := by
  subst h
  exact (congrArg (fun t => t.toNatTrans.app y) (c.compare a).hom_inv_id).trans
    ((c.leg m).toFunctor.map_id _).symm

/-- The image of a representative does not change when it is passed to a later stage. -/
private theorem mapRep_pastRep (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} (r : ObjectwiseBicolimitHomRep J D U i j x y)
    {m : I} (p : r.k ⟶ m) :
    mapRep J D U c (r.pastRep p) = mapRep J D U c r := by
  rw [pastRep_eq]
  unfold mapRep
  dsimp only
  rw [cmp_comp_inv_app J D U c r.fi p x, cmp_comp_hom_app J D U c r.fj p y, past_def]
  exact pastRep_aux (c.leg m).toFunctor _ _ _
    (congrArg (fun t => t.toNatTrans.app (((D.map ⟨r.fi⟩).hom.app ⟨op U⟩).toFunctor.obj x))
      (c.compare p).inv_hom_id)
    _ _ (mapComp_inv_hom_app J D U r.fi p x) _ (eqToHom_refl _ _) _ _ (eqToHom_refl _ _) _ _
    (mapComp_inv_hom_app J D U r.fj p y) _ _ ((c.compare p).hom.toNatTrans.naturality r.mor) _

/-- The image of a composite at a common later stage is the composite of the images. -/
private theorem mapRep_compAt (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j l : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} {z' : (D.obj ⟨l⟩).val.obj ⟨op U⟩}
    (r : ObjectwiseBicolimitHomRep J D U i j x y)
    (s : ObjectwiseBicolimitHomRep J D U j l y z')
    (m : I) (p : r.k ⟶ m) (q : s.k ⟶ m) (h : r.fj ≫ p = s.fi ≫ q) :
    mapRep J D U c (compAt r s m p q h) = mapRep J D U c r ≫ mapRep J D U c s := by
  rw [← mapRep_pastRep J D U c r p, ← mapRep_pastRep J D U c s q, compAt_eq, pastRep_eq,
    pastRep_eq]
  unfold mapRep
  dsimp only
  exact compAt_aux (c.leg m).toFunctor _ _ _ _ _ _ _ (cmp_hom_inv_eq J D U c (r.fj ≫ p) (s.fi ≫ q) h y)

/-- The image of an identity-stage representative is the image of its morphism under the leg. -/
private theorem mapRep_ofHom (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) (i : I) {x y : (D.obj ⟨i⟩).val.obj ⟨op U⟩} (φ : x ⟶ y) :
    mapRep J D U c (ofHom i φ) = (c.leg i).toFunctor.map φ := by
  rw [ofHom_eq]
  unfold mapRep
  dsimp only
  rw [cmp_id_inv_app J D U c i x, cmp_id_hom_app J D U c i y]
  exact map_conj_aux (c.leg i).toFunctor (mapId_inv_hom_app J D U i x) rfl
    (mapId_inv_hom_app J D U i y)

/-- The image of the comparison representative along `a` is the comparison cell of the
pseudococone along `a`. -/
private theorem mapRep_compareHomRep (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j : I} (a : i ⟶ j) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    mapRep J D U c (compareHomRep a x) = (c.compare a).hom.toNatTrans.app x := by
  rw [compareHomRep_eq]
  unfold mapRep
  dsimp only
  rw [cmp_id_inv_app J D U c j]
  exact map_cancel_comp_aux (c.leg j).toFunctor (mapId_inv_hom_app J D U j _) _

/-- Agreeing representatives have the same image. -/
private theorem mapRep_agree (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} {r s : ObjectwiseBicolimitHomRep J D U i j x y}
    (h : r.Agree s) : mapRep J D U c r = mapRep J D U c s := by
  obtain ⟨m, p, q, h1, h2, h3⟩ := (agree_iff r s).1 h
  have key : r.pastRep p = s.pastRep q := by
    rw [pastRep_eq, pastRep_eq]
    congr 1
  rw [← mapRep_pastRep J D U c r p, key, mapRep_pastRep J D U c s q]

/-- The image of a morphism of the objectwise bicolimit under a pseudococone of categories. -/
private noncomputable def liftMap (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {a b : Obj J D U} (φ : a ⟶ b) :
    (c.leg a.stage).toFunctor.obj a.pt ⟶ (c.leg b.stage).toFunctor.obj b.pt :=
  Quotient.lift (fun r => mapRep J D U c r)
    (fun _ _ (h : Agree _ _) => mapRep_agree J D U c h)
    ((equivShrink.{w} (HomQuot J D a b)).symm φ)

/-- The image of the class of a representative is the image of the representative. -/
private theorem liftMap_homMk (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    liftMap J D U c (homMk J D r) = mapRep J D U c r := by
  rw [homMk_def]
  unfold liftMap
  rw [Equiv.symm_apply_apply]
  rfl

/-- The image of an identity is an identity. -/
private theorem liftMap_id (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) (p : Obj J D U) :
    liftMap J D U c (𝟙 p) = 𝟙 ((c.leg p.stage).toFunctor.obj p.pt) := by
  have h := liftMap_homMk J D U c (ofHom (J := J) (D := D) p.stage (𝟙 p.pt))
  rw [mapRep_ofHom J D U c p.stage (𝟙 p.pt)] at h
  exact (congrArg (liftMap J D U c) (id_eq J D p.stage p.pt)).trans
    (h.trans ((c.leg p.stage).toFunctor.map_id p.pt))

/-- The image of a composite is the composite of the images. -/
private theorem liftMap_comp (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) {p p' p'' : Obj J D U} (φ : p ⟶ p') (ψ : p' ⟶ p'') :
    liftMap J D U c (φ ≫ ψ) = liftMap J D U c φ ≫ liftMap J D U c ψ := by
  obtain ⟨r, rfl⟩ := homMk_surjective J D φ
  obtain ⟨s, rfl⟩ := homMk_surjective J D ψ
  erw [homMk_comp, liftMap_homMk J D U c, liftMap_homMk J D U c r, liftMap_homMk J D U c s,
    compRep_eq, mapRep_compAt J D U c]

/-- The functor out of the objectwise bicolimit induced by a pseudococone of categories. -/
private noncomputable def liftFunctor (U : C) {Y : Cat.{w, z}} (c : BicategoricalCocone (evalDiagram J D U) Y) : Obj J D U ⥤ Y where
  obj p := (c.leg p.stage).toFunctor.obj p.pt
  map φ := liftMap J D U c φ
  map_id p := liftMap_id J D U c p
  map_comp φ ψ := liftMap_comp J D U c φ ψ

/-- Every morphism of the objectwise bicolimit factors through the stage of a representative:
the inverse comparison along its first arrow, its morphism at its stage, and the comparison
along its second arrow. -/
private theorem homMk_factor (U : C) {i j : I} {x : (D.obj ⟨i⟩).val.obj ⟨op U⟩}
    {y : (D.obj ⟨j⟩).val.obj ⟨op U⟩} (r : ObjectwiseBicolimitHomRep J D U i j x y) :
    homMk J D r = (compareIso J D U r.fi).inv.toNatTrans.app x ≫
      (legFunctor J D U r.k).map r.mor ≫ (compareIso J D U r.fj).hom.toNatTrans.app y :=
  ((homMk_eq_iff J D _ _).2 (agree_symm (compare_factor_agree r))).trans
    ((homMk_comp J D _ _).symm.trans
      (congrArg (fun t => homMk J D (compareInvRep r.fi x) ≫ t) (homMk_comp J D _ _).symm))

/-- The component at an object of the objectwise bicolimit of a family of cells between two
functors out of it, one cell for each stage. -/
private noncomputable def uniqApp (U : C) {Y : Cat.{w, z}} (f g : (Q J D).obj ⟨op U⟩ ⟶ Y)
    (η : ∀ i : I, (evalCocone J D U).leg i ≫ f ⟶ (evalCocone J D U).leg i ≫ g)
    (p : Obj J D U) : f.toFunctor.obj p ⟶ g.toFunctor.obj p :=
  (η p.stage).toNatTrans.app p.pt

/-- The family of cells commutes with the comparison morphisms. -/
private theorem uniq_compareHom (U : C) {Y : Cat.{w, z}} (f g : (Q J D).obj ⟨op U⟩ ⟶ Y)
    (η : ∀ i : I, (evalCocone J D U).leg i ≫ f ⟶ (evalCocone J D U).leg i ≫ g)
    {i j : I} (a : i ⟶ j)
    (h : ((evalCocone J D U).compare a).hom ▷ f ≫ η i =
      (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) f).hom ≫
        (evalDiagram J D U).map ⟨a⟩ ◁ η j ≫
          (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) g).inv ≫
            ((evalCocone J D U).compare a).hom ▷ g)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    f.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) ≫ uniqApp J D U f g η ⟨i, x⟩ =
      uniqApp J D U f g η ⟨j, ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x⟩ ≫
        g.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) := by
  have h' : f.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) ≫
        uniqApp J D U f g η ⟨i, x⟩ =
      𝟙 _ ≫ uniqApp J D U f g η ⟨j, ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x⟩ ≫ 𝟙 _ ≫
        g.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) :=
    congrArg (fun t => t.toNatTrans.app x) h
  rw [h', Category.id_comp, Category.id_comp]

/-- Conjugating a commuting square by inverse arrows. -/
private theorem conj_aux {E : Type*} [Category E] {a b a' b' : E} {fH : a ⟶ b} {fIv : b ⟶ a}
    {θa : a ⟶ a'} {θb : b ⟶ b'} {gH : a' ⟶ b'} {gIv : b' ⟶ a'} (hh : fH ≫ θb = θa ≫ gH)
    (fp : fIv ≫ fH = 𝟙 b) (gp : gH ≫ gIv = 𝟙 a') : fIv ≫ θa = θb ≫ gIv := by
  calc fIv ≫ θa = fIv ≫ θa ≫ gH ≫ gIv := by rw [gp, Category.comp_id]
    _ = fIv ≫ fH ≫ θb ≫ gIv := by rw [← Category.assoc θa, ← hh, Category.assoc]
    _ = θb ≫ gIv := by rw [← Category.assoc, fp, Category.id_comp]

/-- The family of cells commutes with the inverse comparison morphisms. -/
private theorem uniq_compareInv (U : C) {Y : Cat.{w, z}} (f g : (Q J D).obj ⟨op U⟩ ⟶ Y)
    (η : ∀ i : I, (evalCocone J D U).leg i ≫ f ⟶ (evalCocone J D U).leg i ≫ g)
    {i j : I} (a : i ⟶ j)
    (h : ((evalCocone J D U).compare a).hom ▷ f ≫ η i =
      (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) f).hom ≫
        (evalDiagram J D U).map ⟨a⟩ ◁ η j ≫
          (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) g).inv ≫
            ((evalCocone J D U).compare a).hom ▷ g)
    (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩) :
    f.toFunctor.map ((compareIso J D U a).inv.toNatTrans.app x) ≫
        uniqApp J D U f g η ⟨j, ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x⟩ =
      uniqApp J D U f g η ⟨i, x⟩ ≫ g.toFunctor.map ((compareIso J D U a).inv.toNatTrans.app x) := by
  have hh := uniq_compareHom J D U f g η a h x
  have p1 : (compareIso J D U a).hom.toNatTrans.app x ≫ (compareIso J D U a).inv.toNatTrans.app x =
      𝟙 _ := congrArg (fun t => t.toNatTrans.app x) (compareIso J D U a).hom_inv_id
  have p2 : (compareIso J D U a).inv.toNatTrans.app x ≫ (compareIso J D U a).hom.toNatTrans.app x =
      𝟙 _ := congrArg (fun t => t.toNatTrans.app x) (compareIso J D U a).inv_hom_id
  have gp : g.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) ≫
      g.toFunctor.map ((compareIso J D U a).inv.toNatTrans.app x) = 𝟙 _ :=
    (g.toFunctor.map_comp _ _).symm.trans ((congrArg g.toFunctor.map p1).trans (g.toFunctor.map_id _))
  have fp : f.toFunctor.map ((compareIso J D U a).inv.toNatTrans.app x) ≫
      f.toFunctor.map ((compareIso J D U a).hom.toNatTrans.app x) = 𝟙 _ :=
    (f.toFunctor.map_comp _ _).symm.trans ((congrArg f.toFunctor.map p2).trans (f.toFunctor.map_id _))
  exact conj_aux hh fp gp

/-- The family of cells commutes with the images of morphisms at one stage. -/
private theorem uniq_leg (U : C) {Y : Cat.{w, z}} (f g : (Q J D).obj ⟨op U⟩ ⟶ Y)
    (η : ∀ i : I, (evalCocone J D U).leg i ≫ f ⟶ (evalCocone J D U).leg i ≫ g)
    (k : I) {x y : (D.obj ⟨k⟩).val.obj ⟨op U⟩} (m : x ⟶ y) :
    f.toFunctor.map ((legFunctor J D U k).map m) ≫ uniqApp J D U f g η ⟨k, y⟩ =
      uniqApp J D U f g η ⟨k, x⟩ ≫ g.toFunctor.map ((legFunctor J D U k).map m) :=
  (η k).toNatTrans.naturality m

/-- The natural transformation assembled from a compatible family of cells. -/
private noncomputable def uniqNat (U : C) {Y : Cat.{w, z}} (f g : (Q J D).obj ⟨op U⟩ ⟶ Y)
    (η : ∀ i : I, (evalCocone J D U).leg i ≫ f ⟶ (evalCocone J D U).leg i ≫ g)
    (hη : ∀ (i j : I) (a : i ⟶ j), ((evalCocone J D U).compare a).hom ▷ f ≫ η i =
      (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) f).hom ≫
        (evalDiagram J D U).map ⟨a⟩ ◁ η j ≫
          (α_ ((evalDiagram J D U).map ⟨a⟩) ((evalCocone J D U).leg j) g).inv ≫
            ((evalCocone J D U).compare a).hom ▷ g) :
    f.toFunctor ⟶ g.toFunctor where
  app p := uniqApp J D U f g η p
  naturality p p' φ := by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := p'
    obtain ⟨r, rfl⟩ := homMk_surjective J D (a := ⟨i, x⟩) (b := ⟨j, y⟩) φ
    erw [homMk_factor J D U r, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    simp only [Category.assoc]
    erw [uniq_compareHom J D U f g η r.fj (hη _ _ r.fj) y]
    erw [← Category.assoc (f.toFunctor.map ((legFunctor J D U r.k).map r.mor)),
      uniq_leg J D U f g η r.k r.mor, Category.assoc]
    erw [← Category.assoc, uniq_compareInv J D U f g η r.fi (hη _ _ r.fi) x, Category.assoc]
    rfl

end EvalLift

/-- At each object of the site, the pseudococone of stage inclusions is a bicolimit of
categories. -/
private theorem evalCocone_isBicolimit (U : C) : (evalCocone J D U).IsBicolimit := by
  refine ⟨fun Y c => ?_, fun Y f g η hη => ?_⟩
  · refine ⟨(liftFunctor J D U c).toCatHom, fun i => Cat.Hom.isoMk
        (F := legFunctor J D U i ⋙ liftFunctor J D U c) (G := (c.leg i).toFunctor)
        (NatIso.ofComponents (fun x => Iso.refl ((c.leg i).toFunctor.obj x))
          (fun {x x'} φ => ?_)), fun i j a => ?_⟩
    · simp only [Iso.refl_hom, Functor.comp_map]
      erw [Category.comp_id, Category.id_comp, legFunctor_map]
      exact (liftMap_homMk J D U c (ofHom i φ)).trans (mapRep_ofHom J D U c i φ)
    · ext x
      show liftMap J D U c (homMk J D (compareHomRep a x)) ≫ 𝟙 _ =
        𝟙 _ ≫ 𝟙 _ ≫ (c.compare a).hom.toNatTrans.app x
      exact (Category.comp_id _).trans ((liftMap_homMk J D U c _).trans
        ((mapRep_compareHomRep J D U c a x).trans
          ((Category.id_comp _).symm.trans (Category.id_comp _).symm)))
  · refine ⟨(uniqNat J D U f g η hη).toCatHom₂, fun i => ?_, fun θ hθ => ?_⟩
    · ext x
      rfl
    · ext p
      obtain ⟨i, x⟩ := p
      exact congrArg (fun t => t.toNatTrans.app x) (hθ i)

/-- A factorization stays a factorization after composing with identities. -/
private theorem natSq_aux {E : Type*} [Category E] {a b c : E} {m : a ⟶ c} {n : a ⟶ b}
    {k : b ⟶ c} (h : m = n ≫ k) : m ≫ 𝟙 c = (n ≫ 𝟙 b) ≫ k := by
  rw [Category.comp_id, Category.comp_id, h]

/-- The comparison cells are natural for restriction along maps of the site. -/
private theorem compareIso_naturality {i j : I} (a : i ⟶ j) {b b' : LocallyDiscrete Cᵒᵖ}
    (f : b ⟶ b') :
    ((D.comp (stackUnderlying J)).obj ⟨i⟩).map f ◁ (compareIso J D b'.as.unop a).hom ≫
        ((leg J D i).naturality f).hom =
      (((D.comp (stackUnderlying J)).map ⟨a⟩ ≫ leg J D j).naturality f).hom ≫
        (compareIso J D b.as.unop a).hom ▷ (Q J D).map f := by
  ext x
  have key : homMk J D (compareHomRep a
        (((D.obj ⟨i⟩).val.map ⟨f.as.unop.op⟩).toFunctor.obj x)) =
      homMk J D (ofHom j (((D.map ⟨a⟩).hom.naturality ⟨f.as.unop.op⟩).hom.toNatTrans.app x)) ≫
        resHom J D f.as.unop (homMk J D (compareHomRep a x)) :=
    ((homMk_eq_iff J D _ _).2 (agree_symm (restrict_compareHom f.as.unop a x))).trans
      ((homMk_comp J D _ _).symm.trans
        (congrArg (fun t => homMk J D (ofHom j
          (((D.map ⟨a⟩).hom.naturality ⟨f.as.unop.op⟩).hom.toNatTrans.app x)) ≫ t)
          (resHom_homMk J D f.as.unop (compareHomRep a x)).symm))
  have e := Pseudofunctor.StrongTrans.comp_naturality_hom_app
    ((D.comp (stackUnderlying J)).map ⟨a⟩) (leg J D j) f x
  refine (Cat.Hom₂.comp_app _ _ x).trans (Eq.trans ?_ (Cat.Hom₂.comp_app _ _ x).symm)
  refine Eq.trans ?_ (congrArg (· ≫ _) e).symm
  exact natSq_aux key

/-- The comparison cell along `a : i ⟶ j` of the pseudococone of stage inclusions. -/
private noncomputable def qCompare {i j : I} (a : i ⟶ j) :
    (D.comp (stackUnderlying J)).map ⟨a⟩ ≫ leg J D j ≅ leg J D i :=
  Pseudofunctor.StrongTrans.isoMk (fun b => compareIso J D b.as.unop a)
    (fun f => compareIso_naturality J D a f)

/-- Unit coherence of the comparison cells of the pseudococone of stage inclusions. -/
private theorem qCompare_id (i : I) :
    (qCompare J D (𝟙 i)).hom =
      ((D.comp (stackUnderlying J)).mapId ⟨i⟩).hom ▷ leg J D i ≫ (λ_ (leg J D i)).hom := by
  refine Pseudofunctor.StrongTrans.homCategory.ext (fun b => ?_)
  ext x
  have h := congrArg (fun t => t.toNatTrans.app x) (compareIso_id J D b.as.unop i)
  exact h.trans (congrArg (fun t => (legFunctor J D b.as.unop i).map t ≫ 𝟙 _)
    ((evalMapId_hom_app J D b.as.unop i x).trans (Category.comp_id _).symm))

/-- Composition coherence of the comparison cells of the pseudococone of stage inclusions. -/
private theorem qCompare_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (qCompare J D (f ≫ g)).hom =
      ((D.comp (stackUnderlying J)).mapComp ⟨f⟩ ⟨g⟩).hom ▷ leg J D k ≫ (α_ _ _ _).hom ≫
        (D.comp (stackUnderlying J)).map ⟨f⟩ ◁ (qCompare J D g).hom ≫
          (qCompare J D f).hom := by
  refine Pseudofunctor.StrongTrans.homCategory.ext (fun b => ?_)
  ext x
  have h := congrArg (fun t => t.toNatTrans.app x) (compareIso_comp J D b.as.unop f g)
  exact h.trans (congrArg (fun t => (legFunctor J D b.as.unop k).map t ≫ 𝟙 _ ≫
      homMk J D (compareHomRep g (((D.map ⟨f⟩).hom.app ⟨op b.as.unop⟩).toFunctor.obj x)) ≫
        homMk J D (compareHomRep f x))
    ((evalMapComp_hom_app J D b.as.unop f g x).trans (Category.comp_id _).symm))

/-- The pseudococone of stage inclusions, in groupoid-valued pseudofunctors. -/
private noncomputable def qCocone : BicategoricalCocone (D.comp (stackUnderlying J)) (Q J D) where
  leg i := leg J D i
  compare a := qCompare J D a
  compare_id i := qCompare_id J D i
  compare_comp f g := qCompare_comp J D f g

/-- The pseudococone of stage inclusions is a bicolimit of category-valued pseudofunctors. -/
private theorem qCocone_isBicolimit : (qCocone J D).IsBicolimit := by
  let e : ∀ U : C, ((Q J D).obj ⟨op U⟩ : Type z) ≃ Σ i : I, ((D.obj ⟨i⟩).val.obj ⟨op U⟩ : Type z) :=
    fun U =>
      { toFun := fun a => ⟨(a : Obj J D U).stage, (a : Obj J D U).pt⟩
        invFun := fun p => (⟨p.1, p.2⟩ : Obj J D U)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  refine objectwiseCommonStageBicolimit J D (Q J D) (Q_isGroupoid J D) (qCocone J D) e
    (fun i U x => rfl) (fun U i j x y r φ => φ = homMk J D r) ?_ ?_ ?_ ?_ ?_ ?_
    (fun _ _ _ => rfl) ?_
  · intro i j f U x
    try dsimp only
    repeat erw [eqToHom_refl]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rw [← compareInvRep_eq]
    rfl
  · intro U i j x y φ
    exact (homMk_surjective J D φ).imp fun r hr => hr.symm
  · intro U i j x y r s φ hr
    subst hr
    exact homMk_eq_iff J D r s
  · intro U i j x y r
    exact ⟨homMk J D r, rfl, fun _ h => h⟩
  · intro i U x y φ
    try dsimp only
    repeat erw [eqToHom_refl]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  · intro U i j l x y z r s φ ψ hr hs m p q h
    subst hr
    subst hs
    refine ⟨⟨m, r.fi ≫ p, s.fj ≫ q, past r.fi r.fj p r.mor ≫
      eqToHom (congrArg (fun e : j ⟶ m => ((D.map ⟨e⟩).hom.app ⟨op U⟩).toFunctor.obj y) h) ≫
      past s.fi s.fj q s.mor⟩, rfl, HEq.rfl, HEq.rfl, HEq.rfl, ?_⟩
    exact (homMk_comp_compAt J D r s m p q h).trans (by rw [compAt_eq])
  · intro V U f i j x y r φ hr
    subst hr
    try dsimp only
    repeat erw [eqToHom_refl]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    exact resHom_homMk J D f r

/-- A filtered diagram of stacks in groupoids with small common-stage morphism classes has a
pointwise presentation of its bicolimit: a groupoid-valued pseudofunctor with a bicolimit
pseudococone which is a bicolimit of categories at every object of the site. -/
theorem exists_pointwise_presentation :
    ∃ (Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}) (hQ : ∀ U : Cᵒᵖ, IsGroupoid (Q.obj ⟨U⟩))
      (q : BicategoricalCocone (D.comp (stackUnderlying J)) Q),
      (∀ U : Cᵒᵖ, ∃ p : BicategoricalCocone
          ((D.comp (stackUnderlying J)).comp
            (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} ⟨U⟩)) (Q.obj ⟨U⟩),
        (∀ i, p.leg i = (q.leg i).app ⟨U⟩) ∧
        (∀ (i j : I) (a : i ⟶ j),
          HEq (p.compare a).hom ((q.compare a).hom.as.app ⟨U⟩)) ∧
        p.IsBicolimit) ∧
      q.IsBicolimit :=
  ⟨Q J D, Q_isGroupoid J D, qCocone J D,
    fun U => ⟨evalCocone J D U.unop, fun _ => rfl, fun _ _ _ => HEq.rfl,
      evalCocone_isBicolimit J D U.unop⟩,
    qCocone_isBicolimit J D⟩

/-- If all transition functors at `U` are fully faithful, then the evaluated diagram has a
bicolimit in categories whose legs are fully faithful and jointly surjective on objects. -/
theorem exists_eval_isBicolimit_fullyFaithful (U : C)
    (hfull : ∀ (i j : I) (a : i ⟶ j), ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.Full)
    (hfaith : ∀ (i j : I) (a : i ⟶ j), ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.Faithful) :
    ∃ (X : Cat.{w, z}) (q : BicategoricalCocone ((D.comp (stackUnderlying J)).comp
        (TauCeti.CategoryTheory.Pseudofunctor.eval Cat.{w, z} ⟨op U⟩)) X),
      q.IsBicolimit ∧
      (∀ i, (q.leg i).toFunctor.Full ∧ (q.leg i).toFunctor.Faithful) ∧
      ∀ y : X, ∃ (i : I) (x : (D.obj ⟨i⟩).val.obj ⟨op U⟩), (q.leg i).toFunctor.obj x = y := by
  refine ⟨(Q J D).obj ⟨op U⟩, evalCocone J D U, evalCocone_isBicolimit J D U,
    fun i => ?_, fun y => ⟨y.stage, y.pt, rfl⟩⟩
  have hgrp (m : I) : IsGroupoid ((D.obj ⟨m⟩).val.obj ⟨op U⟩) := (D.obj ⟨m⟩).property.1 (op U)
  change (legFunctor J D U i).Full ∧ (legFunctor J D U i).Faithful
  have hmap (x x' : (D.obj ⟨i⟩).val.obj ⟨op U⟩) (φ : x ⟶ x') :
      (legFunctor J D U i).map φ = homMk J D (⟨i, 𝟙 i, 𝟙 i,
        ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫ φ ≫
          ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'⟩ :
        ObjectwiseBicolimitHomRep J D U i i x x') := by
    change homMk J D (ofHom i φ) = _
    rw [ObjectwiseBicolimitHomRep.ofHom_eq]
  refine ⟨⟨fun {x x'} φ => ?_⟩, ⟨fun {x x'} φ ψ h => ?_⟩⟩
  · obtain ⟨r, hr⟩ := homMk_surjective J D φ
    obtain ⟨m, p, hp⟩ : ∃ (m : I) (p : r.k ⟶ m), r.fi ≫ p = r.fj ≫ p :=
      ⟨_, IsFiltered.coeqHom r.fi r.fj, IsFiltered.coeq_condition r.fi r.fj⟩
    have mk_congr (a b a' b' : i ⟶ m)
        (f : ((D.map ⟨a⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
          ((D.map ⟨b⟩).hom.app ⟨op U⟩).toFunctor.obj x')
        (f' : ((D.map ⟨a'⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
          ((D.map ⟨b'⟩).hom.app ⟨op U⟩).toFunctor.obj x')
        (ha : a = a') (hb : b = b') (hf : HEq f f') :
        (⟨m, a, b, f⟩ : ObjectwiseBicolimitHomRep J D U i i x x') = ⟨m, a', b', f'⟩ := by
      subst ha hb
      rw [eq_of_heq hf]
    have h1 : homMk J D (r.pastRep p) = φ :=
      ((homMk_eq_iff J D _ _).2 (agree_pastRep r p)).symm.trans hr
    let g : i ⟶ m := r.fi ≫ p
    have ha : r.fi ≫ p = 𝟙 i ≫ g := (Category.id_comp g).symm
    have hb : r.fj ≫ p = 𝟙 i ≫ g := hp.symm.trans ha
    let s : ((D.map ⟨𝟙 i ≫ g⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
        ((D.map ⟨𝟙 i ≫ g⟩).hom.app ⟨op U⟩).toFunctor.obj x' :=
      eqToHom (by rw [ha]; rfl) ≫ past r.fi r.fj p r.mor ≫ eqToHom (by rw [hb]; rfl)
    let α : ((D.map ⟨𝟙 i ≫ g⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶
        ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj
          (((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x) :=
      ((D.mapComp ⟨𝟙 i⟩ ⟨g⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x ≫
        eqToHom (congrArg (fun F => F.obj x) (Cat.Hom.comp_toFunctor
          ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩) ((D.map ⟨g⟩).hom.app ⟨op U⟩)))
    let β : ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.obj
          (((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x') ⟶
        ((D.map ⟨𝟙 i ≫ g⟩).hom.app ⟨op U⟩).toFunctor.obj x' :=
      eqToHom (congrArg (fun F => F.obj x') (Cat.Hom.comp_toFunctor
          ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩) ((D.map ⟨g⟩).hom.app ⟨op U⟩)).symm) ≫
        ((D.mapComp ⟨𝟙 i⟩ ⟨g⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'
    have := hgrp m
    have : IsIso α := IsGroupoid.all_isIso α
    have : IsIso β := IsGroupoid.all_isIso β
    have := hfull i m g
    obtain ⟨t, ht⟩ := ((D.map ⟨g⟩).hom.app ⟨op U⟩).toFunctor.map_surjective (inv α ≫ s ≫ inv β)
    let ε : ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶ x :=
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x
    let η : x' ⟶ ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x' :=
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'
    have := hgrp i
    have : IsIso ε := IsGroupoid.all_isIso ε
    have : IsIso η := IsGroupoid.all_isIso η
    refine ⟨inv ε ≫ t ≫ inv η, ?_⟩
    have hmor : ε ≫ (inv ε ≫ t ≫ inv η) ≫ η = t := by simp
    rw [hmap]
    change homMk J D (⟨i, 𝟙 i, 𝟙 i, ε ≫ (inv ε ≫ t ≫ inv η) ≫ η⟩ :
      ObjectwiseBicolimitHomRep J D U i i x x') = φ
    rw [hmor]
    have hpast : past (J := J) (D := D) (x := x) (y := x') (𝟙 i) (𝟙 i) g t = s := by
      rw [ObjectwiseBicolimitHomRep.past_def, ht]
      have e1 : α ≫ (inv α ≫ s ≫ inv β) ≫ β = s := by simp
      simpa only [α, β, Category.assoc] using e1
    have h2 : (⟨i, 𝟙 i, 𝟙 i, t⟩ : ObjectwiseBicolimitHomRep J D U i i x x').pastRep g =
        r.pastRep p := by
      rw [pastRep_eq, pastRep_eq]
      refine mk_congr _ _ _ _ _ _ ha.symm hb.symm ?_
      refine (heq_of_eq hpast).trans ?_
      exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)
    rw [← h1, ← h2]
    exact (homMk_eq_iff J D _ _).2
      (agree_pastRep (⟨i, 𝟙 i, 𝟙 i, t⟩ : ObjectwiseBicolimitHomRep J D U i i x x') g)
  · rw [hmap, hmap] at h
    obtain ⟨m, p, q, h₁, _, h₃⟩ := (ObjectwiseBicolimitHomRep.agree_iff _ _).1
      ((homMk_eq_iff J D _ _).1 h)
    change 𝟙 i ≫ p = 𝟙 i ≫ q at h₁
    rw [Category.id_comp, Category.id_comp] at h₁
    subst h₁
    have h₄ := eq_of_heq h₃
    rw [ObjectwiseBicolimitHomRep.past_def, ObjectwiseBicolimitHomRep.past_def] at h₄
    have := hgrp m
    have := hgrp i
    simp only [cancel_epi, cancel_mono] at h₄
    have := hfaith i m p
    have h₅ := ((D.map ⟨p⟩).hom.app ⟨op U⟩).toFunctor.map_injective h₄
    let ε : ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x ⟶ x :=
      ((D.mapId ⟨i⟩).hom.hom.as.app ⟨op U⟩).toNatTrans.app x
    let η : x' ⟶ ((D.map ⟨𝟙 i⟩).hom.app ⟨op U⟩).toFunctor.obj x' :=
      ((D.mapId ⟨i⟩).inv.hom.as.app ⟨op U⟩).toNatTrans.app x'
    have : IsIso ε := IsGroupoid.all_isIso ε
    have : IsIso η := IsGroupoid.all_isIso η
    change ε ≫ φ ≫ η = ε ≫ ψ ≫ η at h₅
    exact (cancel_mono η).1 ((cancel_epi ε).1 h₅)

end HodgeAtoms.CommonStage
