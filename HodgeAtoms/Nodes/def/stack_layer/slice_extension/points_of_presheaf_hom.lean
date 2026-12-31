module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_pull_hom

/-!
# Points of the isomorphism sheaf as morphisms of the slice extension

Let `F` be a pseudofunctor on `C / S` whose fibres are groupoids, and let `x₁`, `x₂` be objects of
`F` over `X₁`, `X₂`. If the presheaf of morphisms between their pullbacks to `X₁ ×_S X₂` is
represented by `Z`, then maps to `Z` are the same as morphisms between pullbacks of the two
objects in the slice extension, compatibly with restriction.
-/

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

noncomputable section

universe w w' v u v' u'

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

section Conjugate

variable {D : Type u'} [Category.{v'} D] (G : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{w, w'})
  {A₁ A₂ B : D} (r₁ : B ⟶ A₁) (r₂ : B ⟶ A₂) {x₁ : G.obj ⟨op A₁⟩} {x₂ : G.obj ⟨op A₂⟩}

/-- A morphism between iterated pullbacks, as a morphism between pullbacks along the
composites. -/
private def conjHom {Y : D} (t : Y ⟶ B) (f₁ : Y ⟶ A₁) (f₂ : Y ⟶ A₂) (h₁ : t ≫ r₁ = f₁)
    (h₂ : t ≫ r₂ = f₂)
    (φ : (G.map t.op.toLoc).toFunctor.obj ((G.map r₁.op.toLoc).toFunctor.obj x₁) ⟶
      (G.map t.op.toLoc).toFunctor.obj ((G.map r₂.op.toLoc).toFunctor.obj x₂)) :
    (G.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (G.map f₂.op.toLoc).toFunctor.obj x₂ :=
  (G.mapComp' r₁.op.toLoc t.op.toLoc f₁.op.toLoc (by subst h₁; rfl)).hom.toNatTrans.app x₁ ≫ φ ≫
    (G.mapComp' r₂.op.toLoc t.op.toLoc f₂.op.toLoc (by subst h₂; rfl)).inv.toNatTrans.app x₂

private theorem conjHom_bijective {Y : D} (t : Y ⟶ B) (f₁ : Y ⟶ A₁) (f₂ : Y ⟶ A₂)
    (h₁ : t ≫ r₁ = f₁) (h₂ : t ≫ r₂ = f₂) :
    Function.Bijective (conjHom G r₁ r₂ (x₁ := x₁) (x₂ := x₂) t f₁ f₂ h₁ h₂) := by
  let e₁ := (Cat.Hom.toNatIso (G.mapComp' r₁.op.toLoc t.op.toLoc f₁.op.toLoc
    (by subst h₁; rfl))).app x₁
  let e₂ := (Cat.Hom.toNatIso (G.mapComp' r₂.op.toLoc t.op.toLoc f₂.op.toLoc
    (by subst h₂; rfl))).app x₂
  exact (Iso.homCongr e₁ e₂).symm.bijective

private theorem pullHom_conjHom {Y Y' : D} (t : Y ⟶ B) (f₁ : Y ⟶ A₁) (f₂ : Y ⟶ A₂)
    (h₁ : t ≫ r₁ = f₁) (h₂ : t ≫ r₂ = f₂)
    (φ : (G.map t.op.toLoc).toFunctor.obj ((G.map r₁.op.toLoc).toFunctor.obj x₁) ⟶
      (G.map t.op.toLoc).toFunctor.obj ((G.map r₂.op.toLoc).toFunctor.obj x₂))
    (s : Y' ⟶ Y) (t' : Y' ⟶ B) (ht : s ≫ t = t') (f₁' : Y' ⟶ A₁) (f₂' : Y' ⟶ A₂)
    (h₁' : s ≫ f₁ = f₁') (h₂' : s ≫ f₂ = f₂') :
    pullHom (conjHom G r₁ r₂ t f₁ f₂ h₁ h₂ φ) s f₁' f₂' h₁' h₂' =
      conjHom G r₁ r₂ t' f₁' f₂' (by rw [← ht, Category.assoc, h₁, h₁'])
        (by rw [← ht, Category.assoc, h₂, h₂']) (pullHom φ s t' t' ht ht) := by
  dsimp [pullHom, conjHom]
  rw [Functor.map_comp_assoc, Functor.map_comp_assoc,
    G.mapComp'_inv_whiskerRight_mapComp'₀₂₃_inv_app _ _ _ _ t'.op.toLoc _ _
      (by subst ht; rfl) (by subst h₂'; rfl),
    G.mapComp'₀₂₃_hom_comp_mapComp'_hom_whiskerRight_app_assoc _ _ _ _ t'.op.toLoc _ _
      (by subst ht; rfl) (by subst h₁'; rfl)]
  simp only [Category.assoc]

end Conjugate

section Total

variable {C : Type u} [Category.{v} C] {S : C} {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  {E X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S} (r₁ : E ⟶ X₁) (r₂ : E ⟶ X₂)
  (hr : r₂ ≫ w₂ = r₁ ≫ w₁)
  {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}

/-- The object of `C / S` underlying a map to `E`. -/
private abbrev ovr (w₁ : X₁ ⟶ S) (r₁ : E ⟶ X₁) {W : C} (t : W ⟶ E) : Over S :=
  Over.mk (t ≫ (Over.mk (r₁ ≫ w₁)).hom)

/-- The first projection in `C / S`. -/
private abbrev pr₁ (w₁ : X₁ ⟶ S) (r₁ : E ⟶ X₁) : Over.mk (r₁ ≫ w₁) ⟶ Over.mk w₁ :=
  Over.homMk r₁ rfl

/-- The second projection in `C / S`. -/
private abbrev pr₂ (w₁ : X₁ ⟶ S) (w₂ : X₂ ⟶ S) (r₁ : E ⟶ X₁) (r₂ : E ⟶ X₂)
    (hr : r₂ ≫ w₂ = r₁ ≫ w₁) : Over.mk (r₁ ≫ w₁) ⟶ Over.mk w₂ :=
  Over.homMk r₂ hr

/-- The structure map of a `W`-point of `E` in `C / S`. -/
private abbrev strMap (w₁ : X₁ ⟶ S) (r₁ : E ⟶ X₁) {W : C} (t : W ⟶ E) :
    ovr w₁ r₁ t ⟶ Over.mk (r₁ ≫ w₁) :=
  Over.homMk t rfl

/-- The first component of a `W`-point of `E`, in `C / S`. -/
private abbrev leg₁ (w₁ : X₁ ⟶ S) (r₁ : E ⟶ X₁) {W : C} (t : W ⟶ E) (p : W ⟶ X₁)
    (hp : t ≫ r₁ = p) : ovr w₁ r₁ t ⟶ Over.mk w₁ :=
  Over.homMk p (by rw [← hp]; exact Category.assoc _ _ _)

/-- The second component of a `W`-point of `E`, in `C / S`. -/
private abbrev leg₂ (w₁ : X₁ ⟶ S) (w₂ : X₂ ⟶ S) (r₁ : E ⟶ X₁) (r₂ : E ⟶ X₂)
    (hr : r₂ ≫ w₂ = r₁ ≫ w₁) {W : C} (t : W ⟶ E) (q : W ⟶ X₂) (hq : t ≫ r₂ = q) :
    ovr w₁ r₁ t ⟶ Over.mk w₂ :=
  Over.homMk q (by rw [← hq]; exact (Category.assoc _ _ _).trans (whisker_eq t hr))

/-- The structure map of a restricted point, in `C / S`. -/
private abbrev resMap (w₁ : X₁ ⟶ S) (r₁ : E ⟶ X₁) {W W' : C} (t : W ⟶ E) (s : W' ⟶ W)
    (t' : W' ⟶ E) (ht : s ≫ t = t') : ovr w₁ r₁ t' ⟶ ovr w₁ r₁ t :=
  Over.homMk s (by rw [← ht]; exact (Category.assoc _ _ _).symm)

/-- A morphism between the pullbacks to a `W`-point of `E`, as a morphism of the slice
extension. -/
private def totalHom {W : C} (t : W ⟶ E) (p : W ⟶ X₁) (q : W ⟶ X₂) (hp : t ≫ r₁ = p)
    (hq : t ≫ r₂ = q)
    (φ : (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁) ⟶
      (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂)) :
    ((sliceExtension F).map p.op.toLoc).toFunctor.obj (SliceExtension.mk w₁ x₁) ⟶
      ((sliceExtension F).map q.op.toLoc).toFunctor.obj (SliceExtension.mk w₂ x₂) :=
  lam (F := F) (Y := ovr w₁ r₁ t)
    (leg₁ w₁ r₁ t p hp)
    (leg₂ w₁ w₂ r₁ r₂ hr t q hq)
    (conjHom F (pr₁ w₁ r₁) (pr₂ w₁ w₂ r₁ r₂ hr) (strMap w₁ r₁ t) _ _
      (Over.OverMorphism.ext hp) (Over.OverMorphism.ext hq) φ)

private theorem totalHom_bijective {W : C} (t : W ⟶ E) (p : W ⟶ X₁) (q : W ⟶ X₂)
    (hp : t ≫ r₁ = p) (hq : t ≫ r₂ = q) :
    Function.Bijective (totalHom (F := F) r₁ r₂ hr (x₁ := x₁) (x₂ := x₂) t p q hp hq) := by
  constructor
  · intro φ ψ h
    exact (conjHom_bijective F _ _ _ _ _ _ _).1 (lamG_injective _ _ h)
  · intro m
    obtain ⟨φ, hφ⟩ := (conjHom_bijective F (pr₁ w₁ r₁) (pr₂ w₁ w₂ r₁ r₂ hr) (strMap w₁ r₁ t)
      (leg₁ w₁ r₁ t p hp)
      (leg₂ w₁ w₂ r₁ r₂ hr t q hq)
      (Over.OverMorphism.ext hp) (Over.OverMorphism.ext hq)).2 (unlam (F := F)
        (leg₁ w₁ r₁ t p hp) (leg₂ w₁ w₂ r₁ r₂ hr t q hq) m)
    refine ⟨φ, ?_⟩
    unfold totalHom
    rw [hφ]
    exact lamG_unlam (F := F) (leg₁ w₁ r₁ t p hp) (leg₂ w₁ w₂ r₁ r₂ hr t q hq) m

private theorem isIso_totalHom (hF : ∀ (Y : LocallyDiscrete (Over S)ᵒᵖ) {a b : F.obj Y}
    (f : a ⟶ b), IsIso f) {W : C} (t : W ⟶ E) (p : W ⟶ X₁) (q : W ⟶ X₂) (hp : t ≫ r₁ = p)
    (hq : t ≫ r₂ = q)
    (φ : (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁) ⟶
      (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂)) :
    IsIso (totalHom (F := F) r₁ r₂ hr t p q hp hq φ) := by
  unfold totalHom lam
  have := hF _ (conjHom F (pr₁ w₁ r₁) (pr₂ w₁ w₂ r₁ r₂ hr) (strMap w₁ r₁ t)
      (leg₁ w₁ r₁ t p hp)
      (leg₂ w₁ w₂ r₁ r₂ hr t q hq)
      (Over.OverMorphism.ext hp) (Over.OverMorphism.ext hq) φ)
  infer_instance

private theorem pullHom_totalHom {W W' : C} (t : W ⟶ E) (p : W ⟶ X₁) (q : W ⟶ X₂)
    (hp : t ≫ r₁ = p) (hq : t ≫ r₂ = q)
    (φ : (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁) ⟶
      (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂))
    (s : W' ⟶ W) (t' : W' ⟶ E) (ht : s ≫ t = t') (p' : W' ⟶ X₁) (q' : W' ⟶ X₂)
    (hp' : s ≫ p = p') (hq' : s ≫ q = q') :
    pullHom (F := sliceExtension F) (totalHom (F := F) r₁ r₂ hr t p q hp hq φ) s p' q' hp' hq' =
      totalHom (F := F) r₁ r₂ hr t' p' q' (by rw [← ht, Category.assoc, hp, hp'])
        (by rw [← ht, Category.assoc, hq, hq'])
        (pullHom φ (resMap w₁ r₁ t s t' ht) (strMap w₁ r₁ t') (strMap w₁ r₁ t')
          (Over.OverMorphism.ext ht) (Over.OverMorphism.ext ht)) := by
  have hp'' : t' ≫ r₁ = p' := by rw [← ht, Category.assoc, hp, hp']
  have hq'' : t' ≫ r₂ = q' := by rw [← ht, Category.assoc, hq, hq']
  have h := lamG_pullHom (F := F) (leg₁ w₁ r₁ t p hp) (leg₂ w₁ w₂ r₁ r₂ hr t q hq)
    (conjHom F (pr₁ w₁ r₁) (pr₂ w₁ w₂ r₁ r₂ hr) (strMap w₁ r₁ t) _ _
      (Over.OverMorphism.ext hp) (Over.OverMorphism.ext hq) φ)
    (resMap w₁ r₁ t s t' ht) (leg₁ w₁ r₁ t' p' hp'') (leg₂ w₁ w₂ r₁ r₂ hr t' q' hq'')
    (Over.OverMorphism.ext hp') (Over.OverMorphism.ext hq')
  refine h.symm.trans (congrArg (lam (F := F) (leg₁ w₁ r₁ t' p' hp'')
    (leg₂ w₁ w₂ r₁ r₂ hr t' q' hq'')) ?_)
  exact pullHom_conjHom F (pr₁ w₁ r₁) (pr₂ w₁ w₂ r₁ r₂ hr) (strMap w₁ r₁ t)
    (leg₁ w₁ r₁ t p hp) (leg₂ w₁ w₂ r₁ r₂ hr t q hq) (Over.OverMorphism.ext hp)
    (Over.OverMorphism.ext hq) φ (resMap w₁ r₁ t s t' ht) (strMap w₁ r₁ t')
    (Over.OverMorphism.ext ht) (leg₁ w₁ r₁ t' p' hp'') (leg₂ w₁ w₂ r₁ r₂ hr t' q' hq'')
    (Over.OverMorphism.ext hp') (Over.OverMorphism.ext hq')

end Total

section Representation

variable {C : Type u} [Category.{v} C] {S : C}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{v, w'}}
  {E X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S} {r₁ : E ⟶ X₁} {r₂ : E ⟶ X₂}
  {hr : r₂ ≫ w₂ = r₁ ≫ w₁}
  {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩} {Z : Over E}

/-- The morphism between pullbacks named by a map to the representing object. -/
private def ptHom
    (iZ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ w₁))).op ⋙
      F.presheafHom ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁)
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂))
    {W : C} (t : W ⟶ E) (m : Over.mk t ⟶ Z) :
    (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁) ⟶
      (F.map (strMap w₁ r₁ t).op.toLoc).toFunctor.obj
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂) :=
  iZ.hom.app (op (Over.mk t)) m

private theorem ptHom_bijective
    (iZ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ w₁))).op ⋙
      F.presheafHom ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁)
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂))
    {W : C} (t : W ⟶ E) : Function.Bijective (ptHom iZ t) :=
  (isIso_iff_bijective (iZ.hom.app (op (Over.mk t)))).1 inferInstance

private theorem ptHom_comp
    (iZ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ w₁))).op ⋙
      F.presheafHom ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁)
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂))
    {W W' : C} (t : W ⟶ E) (m : Over.mk t ⟶ Z) (s : W' ⟶ W) (t' : W' ⟶ E) (ht : s ≫ t = t') :
    pullHom (ptHom iZ t m) (resMap w₁ r₁ t s t' ht) (strMap w₁ r₁ t') (strMap w₁ r₁ t')
          (Over.OverMorphism.ext ht) (Over.OverMorphism.ext ht) =
      ptHom iZ t' ((Over.homMk s ht : Over.mk t' ⟶ Over.mk t) ≫ m) :=
  (ConcreteCategory.congr_hom
    (iZ.hom.naturality (Over.homMk s ht : Over.mk t' ⟶ Over.mk t).op) m).symm

private theorem totalHom_ptHom_heq
    (iZ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ w₁))).op ⋙
      F.presheafHom ((F.map (pr₁ w₁ r₁).op.toLoc).toFunctor.obj x₁)
        ((F.map (pr₂ w₁ w₂ r₁ r₂ hr).op.toLoc).toFunctor.obj x₂))
    {W : C} {t t' : W ⟶ E} {p p' : W ⟶ X₁} {q q' : W ⟶ X₂} (hp : t ≫ r₁ = p) (hq : t ≫ r₂ = q)
    (hp' : t' ≫ r₁ = p') (hq' : t' ≫ r₂ = q') (m : Over.mk t ⟶ Z) (m' : Over.mk t' ⟶ Z)
    (ht : t = t') :
    HEq (totalHom (F := F) r₁ r₂ hr t p q hp hq (ptHom iZ t m))
        (totalHom (F := F) r₁ r₂ hr t' p' q' hp' hq' (ptHom iZ t' m')) ↔ m.left = m'.left := by
  subst ht hp hq hp' hq'
  constructor
  · intro h
    exact congrArg CommaMorphism.left
      ((ptHom_bijective iZ t).1 ((totalHom_bijective r₁ r₂ hr t _ _ rfl rfl).1 (eq_of_heq h)))
  · intro h
    rw [show m = m' from Over.OverMorphism.ext h]

/-- Let `F` be a pseudofunctor on `C / S` with groupoid fibres, `x₁` and `x₂` objects over `X₁`
and `X₂`, and `Z → E = X₁ ×_S X₂` an object representing the presheaf of morphisms between their
pullbacks to `E`. Then every map `e : W ⟶ Z` names an isomorphism between the pullbacks of `x₁`
and `x₂` to `W` in the slice extension; it determines `e`, every morphism between such pullbacks
arises, and the construction is compatible with restriction along `W' ⟶ W`. -/
@[blueprint "slice_extension_points_of_presheaf_hom"]
theorem exists_pullback_iso_of_presheafHom_representation (hE : IsPullback r₁ r₂ w₁ w₂)
    (hF : ∀ (Y : LocallyDiscrete (Over S)ᵒᵖ) {a b : F.obj Y} (f : a ⟶ b), IsIso f)
    (iZ : yoneda.obj Z ≅ (Over.iteratedSliceBackward (Over.mk (r₁ ≫ w₁))).op ⋙
      F.presheafHom
        ((F.map (Over.homMk (U := Over.mk (r₁ ≫ w₁)) (V := Over.mk w₁) r₁ rfl).op.toLoc
          ).toFunctor.obj x₁)
        ((F.map (Over.homMk (U := Over.mk (r₁ ≫ w₁)) (V := Over.mk w₂) r₂ hE.w.symm).op.toLoc
          ).toFunctor.obj x₂)) :
    ∃ θ : ∀ {W : C} (e : W ⟶ Z.left),
      ((sliceExtension F).map (e ≫ (Z.hom ≫ r₁)).op.toLoc).toFunctor.obj
          (SliceExtension.mk w₁ x₁) ≅
        ((sliceExtension F).map (e ≫ (Z.hom ≫ r₂)).op.toLoc).toFunctor.obj
          (SliceExtension.mk w₂ x₂),
      (∀ {W : C} (e₁ e₂ : W ⟶ Z.left), e₁ ≫ (Z.hom ≫ r₁) = e₂ ≫ (Z.hom ≫ r₁) →
        e₁ ≫ (Z.hom ≫ r₂) = e₂ ≫ (Z.hom ≫ r₂) → HEq (θ e₁).hom (θ e₂).hom → e₁ = e₂) ∧
      (∀ {W : C} (p : W ⟶ X₁) (q : W ⟶ X₂)
        (φ : ((sliceExtension F).map p.op.toLoc).toFunctor.obj (SliceExtension.mk w₁ x₁) ⟶
          ((sliceExtension F).map q.op.toLoc).toFunctor.obj (SliceExtension.mk w₂ x₂)),
        ∃ (e : W ⟶ Z.left) (_ : e ≫ (Z.hom ≫ r₁) = p) (_ : e ≫ (Z.hom ≫ r₂) = q),
          HEq (θ e).hom φ) ∧
      ∀ {W W' : C} (s : W' ⟶ W) (e : W ⟶ Z.left),
        pullHom (F := sliceExtension F) (θ e).hom s
          ((s ≫ e) ≫ (Z.hom ≫ r₁)) ((s ≫ e) ≫ (Z.hom ≫ r₂))
          (Category.assoc s e (Z.hom ≫ r₁)).symm (Category.assoc s e (Z.hom ≫ r₂)).symm =
        (θ (s ≫ e)).hom := by
  have hθ : ∀ {W : C} (e : W ⟶ Z.left),
      IsIso (totalHom (F := F) r₁ r₂ hE.w.symm (e ≫ Z.hom) (e ≫ (Z.hom ≫ r₁)) (e ≫ (Z.hom ≫ r₂))
        (Category.assoc _ _ _) (Category.assoc _ _ _) (ptHom iZ (e ≫ Z.hom) (Over.homMk e rfl))) :=
    fun e => isIso_totalHom r₁ r₂ hE.w.symm hF _ _ _ _ _ _
  refine ⟨fun e => @asIso _ _ _ _ _ (hθ e), ?_, ?_, ?_⟩
  · intro W e₁ e₂ h₁ h₂ h
    have ht : e₁ ≫ Z.hom = e₂ ≫ Z.hom := hE.hom_ext
      (by rw [Category.assoc, Category.assoc, h₁]) (by rw [Category.assoc, Category.assoc, h₂])
    exact (totalHom_ptHom_heq iZ (Category.assoc _ _ _) (Category.assoc _ _ _)
      (Category.assoc _ _ _) (Category.assoc _ _ _) (Over.homMk e₁ rfl) (Over.homMk e₂ rfl) ht).1 h
  · intro W p q φ
    have hpq : p ≫ w₁ = q ≫ w₂ := SliceExtension.g_eq_of_hom φ
    obtain ⟨φ', hφ'⟩ := (totalHom_bijective r₁ r₂ hE.w.symm (hE.lift p q hpq) p q
      (hE.lift_fst _ _ _) (hE.lift_snd _ _ _)).2 φ
    obtain ⟨m, hm⟩ := (ptHom_bijective iZ (hE.lift p q hpq)).2 φ'
    have hZ : m.left ≫ Z.hom = hE.lift p q hpq := Over.w m
    refine ⟨m.left, by rw [← Category.assoc, hZ, hE.lift_fst],
      by rw [← Category.assoc, hZ, hE.lift_snd], ?_⟩
    rw [← hφ', ← hm]
    exact (totalHom_ptHom_heq iZ (Category.assoc _ _ _) (Category.assoc _ _ _)
      (hE.lift_fst _ _ _) (hE.lift_snd _ _ _) (Over.homMk m.left rfl) m hZ).2 rfl
  · intro W W' s e
    have h := pullHom_totalHom (F := F) (x₁ := x₁) (x₂ := x₂) r₁ r₂ hE.w.symm (e ≫ Z.hom)
      (e ≫ (Z.hom ≫ r₁)) (e ≫ (Z.hom ≫ r₂)) (Category.assoc _ _ _) (Category.assoc _ _ _)
      (ptHom iZ (e ≫ Z.hom) (Over.homMk e rfl)) s ((s ≫ e) ≫ Z.hom) (Category.assoc _ _ _).symm
      ((s ≫ e) ≫ (Z.hom ≫ r₁)) ((s ≫ e) ≫ (Z.hom ≫ r₂)) (Category.assoc _ _ _).symm
      (Category.assoc _ _ _).symm
    refine h.trans (congrArg _ ?_)
    exact (ptHom_comp iZ (e ≫ Z.hom) (Over.homMk e rfl) s _ (Category.assoc _ _ _).symm).trans
      (congrArg _ (Over.OverMorphism.ext rfl))

end Representation

end HodgeAtoms.Stack
