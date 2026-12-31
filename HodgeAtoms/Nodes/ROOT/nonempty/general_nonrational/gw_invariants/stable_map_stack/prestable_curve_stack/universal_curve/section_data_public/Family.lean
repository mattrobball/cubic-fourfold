module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.EpiMono
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Y⟪" f "⟫" => InducedCategory.Hom.hom (AlgSpace.ofScheme.map f)

set_option backward.isDefEq.respectTransparency false

namespace MarkedCurveSections

abbrev Family (n : ℕ) (T : Scheme.{u}) :=
  (markedCurveStack.{u} n).obj ⟨op T⟩

abbrev familyOf {n : ℕ} {T : Scheme.{u}} (X : Family n T) :
    MarkedCurveFamily T n := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T⟩)).obj X).obj.of

abbrev familyHom {n : ℕ} {T : Scheme.{u}} {X Y : Family n T} (f : X ⟶ Y) :
    (familyOf X).space ⟶ (familyOf Y).space :=
  ((ShrinkHoms.inverse _).map f).hom.iso.hom.1

def sections (n : ℕ) (T : Scheme.{u}) : Family n T ⥤ Type (u + 1) where
  obj X := SplitEpi (familyOf X).space.hom
  map f := TypeCat.ofHom fun s =>
    { section_ := s.section_ ≫ (familyHom f).left
      id := by rw [Category.assoc, Over.w, s.id] }
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro s
    apply SplitEpi.ext
    change s.section_ ≫ (familyHom (𝟙 X)).left = s.section_
    unfold familyHom
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro s
    apply SplitEpi.ext
    change s.section_ ≫ (familyHom (f ≫ g)).left = (s.section_ ≫ (familyHom f).left) ≫ (familyHom g).left
    unfold familyHom
    erw [CategoryTheory.Functor.map_comp]
    exact (Category.assoc s.section_ (familyHom f).left (familyHom g).left).symm

abbrev Curve (n : ℕ) (T : Scheme.{u}) := (sections n T).Elements

private theorem familyHom_restrict {A B : Scheme.{u}} (g : op A ⟶ op B) {n : ℕ}
    {X Y : Family n A} (f : X ⟶ Y) :
    (familyHom ((((markedCurveStack n).map g.toLoc).toFunctor).map f)).left.hom = pullback.map
      (familyOf X).space.hom.hom Y⟪g.unop⟫ (familyOf Y).space.hom.hom Y⟪g.unop⟫
      (familyHom f).left.hom (𝟙 _) (𝟙 _)
      (by
        rw [Category.comp_id]
        exact (congrArg (·.hom) (Over.w (familyHom f))).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm) := by
  let F := markedCurveFamilies.{u} n
  change ((((ShrinkHoms.inverse (F.obj ⟨op B⟩)).map ((ShrinkHoms.functor (F.obj ⟨op B⟩)).map
    ((F.map g.toLoc).toFunctor.map ((ShrinkHoms.inverse (F.obj ⟨op A⟩)).map f)))).hom.iso.hom.1).left).hom = _
  rw [shrinkHoms_inverse_map_functor_map]
  rfl

private theorem pullSection_natural_op {a b : Scheme.{u}ᵒᵖ} (g : a ⟶ b) {n : ℕ}
    {X Y : Family n a.unop} (f : X ⟶ Y) (s : SplitEpi (familyOf X).space.hom) :
    (sections n b.unop).map ((((markedCurveStack n).map g.toLoc).toFunctor).map f)
        ({ section_ := InducedCategory.Hom.mk
              (SplitEpi.pullback (f := (familyOf X).space.hom.hom)
                ⟨s.section_.hom, congrArg (·.hom) s.id⟩ Y⟪g.unop⟫).section_
           id := InducedCategory.hom_ext
              (SplitEpi.pullback (f := (familyOf X).space.hom.hom)
                ⟨s.section_.hom, congrArg (·.hom) s.id⟩ Y⟪g.unop⟫).id } :
          SplitEpi (familyOf ((((markedCurveStack n).map g.toLoc).toFunctor).obj X)).space.hom) =
      ({ section_ := InducedCategory.Hom.mk
            (SplitEpi.pullback (f := (familyOf Y).space.hom.hom)
              ⟨((sections n a.unop).map f s).section_.hom,
                congrArg (·.hom) ((sections n a.unop).map f s).id⟩ Y⟪g.unop⟫).section_
         id := InducedCategory.hom_ext
            (SplitEpi.pullback (f := (familyOf Y).space.hom.hom)
              ⟨((sections n a.unop).map f s).section_.hom,
                congrArg (·.hom) ((sections n a.unop).map f s).id⟩ Y⟪g.unop⟫).id } :
          SplitEpi (familyOf ((((markedCurveStack n).map g.toLoc).toFunctor).obj Y)).space.hom) := by
  apply SplitEpi.ext
  apply InducedCategory.hom_ext
  change (SplitEpi.pullback (f := (familyOf X).space.hom.hom)
        ⟨s.section_.hom, congrArg (·.hom) s.id⟩ Y⟪g.unop⟫).section_ ≫
      (familyHom ((((markedCurveStack n).map g.toLoc).toFunctor).map f)).left.hom =
    (SplitEpi.pullback (f := (familyOf Y).space.hom.hom)
      ⟨((sections n a.unop).map f s).section_.hom,
        congrArg (·.hom) ((sections n a.unop).map f s).id⟩ Y⟪g.unop⟫).section_
  rw [familyHom_restrict]
  exact SplitEpi.pullback_section_naturality _ _ _
    (congrArg (·.hom) (Over.w (familyHom f))).symm rfl _


def restrictCurve {a b : Scheme.{u}ᵒᵖ} (g : a ⟶ b) (n : ℕ) :
    Curve n a.unop ⥤ Curve n b.unop where
  obj X := Functor.elementsMk _ ((((markedCurveStack n).map g.toLoc).toFunctor).obj X.obj)
    { section_ := InducedCategory.Hom.mk
        (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
          ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).section_
      id := InducedCategory.hom_ext
        (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
          ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).id }
  map {X Y} f := ⟨(((markedCurveStack n).map g.toLoc).toFunctor).map f.hom, by
    have h := pullSection_natural_op g f.hom X.val
    rw [f.map_val] at h
    exact h⟩
  map_id _ := Functor.Elements.hom_ext (CategoryTheory.Functor.map_id (((markedCurveStack n).map g.toLoc).toFunctor) _)
  map_comp f h := Functor.Elements.hom_ext
    (CategoryTheory.Functor.map_comp (((markedCurveStack n).map g.toLoc).toFunctor) f.hom h.hom)

def curveId (n : ℕ) (a : Scheme.{u}ᵒᵖ) :
    restrictCurve (𝟙 a) n ≅ 𝟭 (Curve n a.unop) :=
  NatIso.ofComponents (fun X =>
    Functor.Elements.isoMk ((Cat.Hom.toNatIso ((markedCurveStack n).mapId ⟨a⟩)).app X.obj)
      (by
        apply SplitEpi.ext
        apply InducedCategory.hom_ext
        let F := markedCurveFamilies.{u} n
        change (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
            ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪(𝟙 a).unop⟫).section_ ≫
          (((ShrinkHoms.inverse (F.obj ⟨a⟩)).map ((ShrinkHoms.functor (F.obj ⟨a⟩)).map
            ((F.mapId ⟨a⟩).hom.toNatTrans.app X.obj))).hom.iso.hom.1.left).hom = X.val.section_.hom
        rw [shrinkHoms_inverse_map_functor_map]
        change (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
            ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪(𝟙 a).unop⟫).section_ ≫
          pullback.fst (familyOf X.obj).space.hom.hom Y⟪(𝟙 a).unop⟫ = X.val.section_.hom
        rw [SplitEpi.pullback_section_fst]
        erw [unop_id, CategoryTheory.Functor.map_id]
        exact Category.id_comp _))
    (by
      intro X Y f
      apply Functor.Elements.hom_ext
      exact (Cat.Hom.toNatIso ((markedCurveStack n).mapId ⟨a⟩)).hom.naturality f.hom)

def curveComp (n : ℕ) {a b c : Scheme.{u}ᵒᵖ} (g : a ⟶ b) (h : b ⟶ c) :
    restrictCurve (g ≫ h) n ≅ restrictCurve g n ⋙ restrictCurve h n :=
  NatIso.ofComponents (fun X =>
    Functor.Elements.isoMk
      ((Cat.Hom.toNatIso ((markedCurveStack n).mapComp g.toLoc h.toLoc)).app X.obj)
      (by
        apply SplitEpi.ext
        apply InducedCategory.hom_ext
        let F := markedCurveFamilies.{u} n
        change (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
            ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪(g ≫ h).unop⟫).section_ ≫
          (((ShrinkHoms.inverse (F.obj ⟨c⟩)).map ((ShrinkHoms.functor (F.obj ⟨c⟩)).map
            ((F.mapComp g.toLoc h.toLoc).hom.toNatTrans.app X.obj))).hom.iso.hom.1.left).hom =
          (SplitEpi.pullback
            (f := (familyOf ((((markedCurveStack n).map g.toLoc).toFunctor).obj X.obj)).space.hom.hom)
            ⟨(SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
                  ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).section_,
              (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
                  ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).id⟩ Y⟪h.unop⟫).section_
        rw [shrinkHoms_inverse_map_functor_map]
        change (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
            ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪(g ≫ h).unop⟫).section_ ≫
          ((MarkedCurveFamily.pullbackCompIso g.unop h.unop n).hom.app (familyOf X.obj)).1.left.hom =
          (SplitEpi.pullback
            (f := (familyOf ((((markedCurveStack n).map g.toLoc).toFunctor).obj X.obj)).space.hom.hom)
            ⟨(SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
                  ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).section_,
              (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
                  ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).id⟩ Y⟪h.unop⟫).section_
        refine SplitEpi.eq_pullback_section _ _ _ ?_ ?_
        · apply pullback.hom_ext
          · dsimp only [MarkedCurveFamily.pullbackCompIso,
              NatIso.ofComponents_hom_app, MarkedCurveFamily.homMk, Over.homMk_left]
            repeat (first | erw [Category.assoc] | erw [pullback.lift_fst_assoc] |
              erw [pullback.lift_fst] | erw [SplitEpi.pullback_section_fst])
            erw [unop_comp, ofScheme_map_comp_hom, Category.assoc]
          · dsimp only [MarkedCurveFamily.pullbackCompIso,
              NatIso.ofComponents_hom_app, MarkedCurveFamily.homMk, Over.homMk_left]
            have e1 := (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
              ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪(g ≫ h).unop⟫).id
            have e2 := (SplitEpi.pullback (f := (familyOf X.obj).space.hom.hom)
              ⟨X.val.section_.hom, congrArg (·.hom) X.val.id⟩ Y⟪g.unop⟫).id
            repeat (first | erw [Category.assoc] | erw [pullback.lift_fst_assoc] |
              erw [pullback.lift_snd])
            erw [reassoc_of% e1, e2]
            exact (Category.comp_id _).symm
        · dsimp only [MarkedCurveFamily.pullbackCompIso,
              NatIso.ofComponents_hom_app, MarkedCurveFamily.homMk, Over.homMk_left]
          repeat (first | erw [Category.assoc] | erw [pullback.lift_snd])
          exact SplitEpi.id _))
    (by
      intro X Y f
      apply Functor.Elements.hom_ext
      exact (Cat.Hom.toNatIso ((markedCurveStack n).mapComp g.toLoc h.toLoc)).hom.naturality
        f.hom)

private theorem restriction_eqToHom (n : ℕ) {a b : Scheme.{u}ᵒᵖ} {g h : a ⟶ b}
    (e : g = h) (X : Curve n a.unop) :
    ((eqToHom (congrArg (fun f => (restrictCurve f n).toCatHom) e)).toNatTrans.app X).hom =
      (eqToHom (congrArg (fun f => ((markedCurveStack n).map f.toLoc).toFunctor.toCatHom) e)).toNatTrans.app X.obj := by
  subst h
  rfl

def curvePseudofunctor (n : ℕ) : SchPseudofunctor.{u} :=
  LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (Curve n b.unop))
    (fun f => (restrictCurve f n).toCatHom)
    (fun b => Cat.Hom.isoMk (curveId n b))
    (fun f g => Cat.Hom.isoMk (curveComp n f g))
    (by
      intro a b c d f g h
      have hb := (markedCurveStack n).map₂_associator f.toLoc g.toLoc h.toLoc
      rw [show (α_ f.toLoc g.toLoc h.toLoc).hom =
        eqToHom (congrArg (fun k => k.toLoc) (Category.assoc f g h)) from Subsingleton.elim _ _,
        PrelaxFunctor.map₂_eqToHom] at hb
      apply Cat.Hom₂.ext
      ext X
      apply Functor.Elements.hom_ext
      have he := congrArg (fun k => k.toNatTrans.app X.obj) hb
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_hom_app,
        Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, NatTrans.toCatHom₂_toNatTrans,
        NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, Functor.toCatHom_toFunctor,
        curveComp, Functor.Elements.isoMk_hom, Functor.Elements.isoMk_inv] at he ⊢
      rw [restriction_eqToHom (e := Category.assoc f g h)]
      change _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ _ = _
      exact he.symm)
    (by
      intro a b f
      have hb := (markedCurveStack n).map₂_left_unitor f.toLoc
      rw [show (λ_ f.toLoc).hom =
        eqToHom (congrArg (fun k => k.toLoc) (Category.id_comp f)) from Subsingleton.elim _ _,
        PrelaxFunctor.map₂_eqToHom] at hb
      apply Cat.Hom₂.ext
      ext X
      apply Functor.Elements.hom_ext
      have he := congrArg (fun k => k.toNatTrans.app X.obj) hb
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.toCatHom_toFunctor,
        curveComp, curveId, Functor.Elements.isoMk_hom] at he ⊢
      rw [restriction_eqToHom (e := Category.id_comp f)]
      change _ ≫ _ ≫ 𝟙 _ = _
      exact he.symm)
    (by
      intro a b f
      have hb := (markedCurveStack n).map₂_right_unitor f.toLoc
      rw [show (ρ_ f.toLoc).hom =
        eqToHom (congrArg (fun k => k.toLoc) (Category.comp_id f)) from Subsingleton.elim _ _,
        PrelaxFunctor.map₂_eqToHom] at hb
      apply Cat.Hom₂.ext
      ext X
      apply Functor.Elements.hom_ext
      have he := congrArg (fun k => k.toNatTrans.app X.obj) hb
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.Hom.isoMk_hom,
        NatTrans.toCatHom₂_toNatTrans, NatIso.ofComponents_hom_app, Functor.toCatHom_toFunctor,
        curveComp, curveId, Functor.Elements.isoMk_hom] at he ⊢
      rw [restriction_eqToHom (e := Category.comp_id f)]
      change _ ≫ _ ≫ 𝟙 _ = _
      exact he.symm)

def projection (n : ℕ) : (curvePseudofunctor.{u} n).StrongTrans (markedCurveStack n) where
  app b := (Functor.Elements.π (sections n b.as.unop)).toCatHom
  naturality f := Iso.refl (((curvePseudofunctor n).map f) ≫
    (Functor.Elements.π (sections n _)).toCatHom)
  naturality_naturality := by
    intro a b f g η
    have e := LocallyDiscrete.eq_of_hom η
    subst g
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext X
    simp [curvePseudofunctor, curveId]
  naturality_comp := by
    intro a b c f g
    cases f
    cases g
    apply Cat.Hom₂.ext
    ext X
    simp [curvePseudofunctor, curveComp]
    change _ = _ ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.comp_id, Category.comp_id]
    rfl

def markingFunctor (n : ℕ) (i : Fin n) (T : Scheme.{u}) :
    Family n T ⥤ Curve n T where
  obj X := ⟨{ section_ := (familyOf X).marking i
              id := (familyOf X).marking_comp_hom i }⟩
  map f := ⟨f, SplitEpi.ext (((ShrinkHoms.inverse _).map f).hom.iso.hom.2 i)⟩
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

@[no_expose]
def marking (n : ℕ) (i : Fin n) :
    (markedCurveStack.{u} n).StrongTrans (curvePseudofunctor n) where
  app b := (markingFunctor n i b.as.unop).toCatHom
  naturality {a b} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun X => Functor.Elements.isoMk (Iso.refl _) (by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
      apply SplitEpi.ext
      apply InducedCategory.hom_ext
      refine SplitEpi.eq_pullback_section _ _ _ ?_ ?_
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _))
    (by
      intro X Y g
      apply Functor.Elements.hom_ext
      change (((markedCurveStack n).map f.as.toLoc).toFunctor).map g ≫ 𝟙 _ = 𝟙 _ ≫ (((markedCurveStack n).map f.as.toLoc).toFunctor).map g
      rw [Category.comp_id, Category.id_comp]))
  naturality_naturality := by
    intro a b f g η
    have e := LocallyDiscrete.eq_of_hom η
    subst g
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    intro a
    apply Cat.Hom₂.ext
    ext X
    apply Functor.Elements.hom_ext
    change 𝟙 _ ≫ ((markedCurveStack n).mapId a).hom.toNatTrans.app X =
      ((markedCurveStack n).mapId a).hom.toNatTrans.app X ≫ 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Category.comp_id]
  naturality_comp := by
    intro a b c f g
    apply Cat.Hom₂.ext
    ext X
    apply Functor.Elements.hom_ext
    change 𝟙 _ ≫ ((markedCurveStack n).mapComp f g).hom.toNatTrans.app X =
      ((markedCurveStack n).mapComp f g).hom.toNatTrans.app X ≫
      𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ ≫ (((markedCurveStack n).map g.as.toLoc).toFunctor).map (𝟙 _) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact (Category.comp_id _).symm

private theorem family_isGroupoid (n : ℕ) (T : Scheme.{u}) : IsGroupoid (Family n T) := by
  let F := markedCurveFamilies.{u} n
  let P : ObjectProperty (Core (MarkedCurveFamily T n)) := fun X => X.of.GenusZero
  have := P.fullyFaithfulι.reflectsIsomorphisms
  let hF : IsGroupoid (F.obj ⟨op T⟩) := isGroupoid_of_reflects_iso P.ι
  let E : Family n T ⥤ F.obj ⟨op T⟩ := ShrinkHoms.inverse (F.obj ⟨op T⟩)
  have : E.ReflectsIsomorphisms :=
    (ShrinkHoms.equivalence (F.obj ⟨op T⟩)).fullyFaithfulInverse.reflectsIsomorphisms
  exact isGroupoid_of_reflects_iso E

private theorem curve_isGroupoid (n : ℕ) (T : Scheme.{u}) :
    IsGroupoid ((curvePseudofunctor.{u} n).obj ⟨op T⟩) := by
  let h := family_isGroupoid n T
  let _ : Groupoid (Family n T) := Groupoid.ofIsGroupoid
  exact inferInstanceAs (IsGroupoid (Curve n T))

end MarkedCurveSections

/-- The category-valued pseudofunctor of curves with an arbitrary extra section,
with its forgetful transformation and the transformations given by the markings. -/
structure MarkedCurveSectionData (n : ℕ) where
  /-- The pseudofunctor of marked families with an arbitrary extra section. -/
  curve : SchPseudofunctor.{u}
  /-- This is the actual section-pair curve pseudofunctor, not an arbitrary pseudofunctor. -/
  curve_isCurve : curve = MarkedCurveSections.curvePseudofunctor n
  /-- The morphism forgetting the extra section. -/
  projection : curve.StrongTrans (markedCurveStack n)
  /-- The projection is the forgetful transformation on the actual section-pair fibres. -/
  projection_isForgetful : HEq projection (MarkedCurveSections.projection n)
  /-- The morphisms assigning an existing marking as the extra section. -/
  marking : Fin n → (markedCurveStack n).StrongTrans curve
  /-- The markings are the tautological section transformations on the actual fibres. -/
  marking_isTautological : ∀ i : Fin n, HEq (marking i) (MarkedCurveSections.marking n i)
  /-- Each marking is a section on the fibre over every test scheme. -/
  marking_over (i : Fin n) (T : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    (marking i).app T ≫ projection.app T = 𝟙 _
  /-- The fibres of the total pseudofunctor are groupoids. -/
  isGroupoid : IsGroupoidValued curve
  /-- The fibres of the base pseudofunctor are groupoids. -/
  base_isGroupoid : IsGroupoidValued (markedCurveStack.{u} n)

/-- The groupoids of marked prestable families with an arbitrary extra section,
their base changes, and the forgetful and tautological marking transformations. -/
@[blueprint "prestable_curve_section_data"]
def markedCurveSectionData (n : ℕ) : MarkedCurveSectionData.{u} n where
  curve := MarkedCurveSections.curvePseudofunctor n
  curve_isCurve := rfl
  projection := MarkedCurveSections.projection n
  projection_isForgetful := HEq.rfl
  marking := MarkedCurveSections.marking n
  marking_isTautological _ := HEq.rfl
  marking_over _ _ := by rfl
  isGroupoid := by exact MarkedCurveSections.curve_isGroupoid n
  base_isGroupoid := by exact MarkedCurveSections.family_isGroupoid n

end HodgeAtoms.Stack
