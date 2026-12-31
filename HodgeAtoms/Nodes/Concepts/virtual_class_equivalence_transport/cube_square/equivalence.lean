/-
The induced functor between the categorical pullbacks of the two pairs `(P₂, Q₂)` and
`(P₁, Q₁)` over a common base, given functors of the three factors and two natural
isomorphisms, is an equivalence whenever the three factor functors are. These are the
"plain category" form of step 1 of the proof of `cube_square.lean`: no stacks, no
topology, only categories and functors.
-/
module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import StacksFrontier.CategoryTheory.TwoFibreProduct.Functoriality

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

universe u u₁

variable {M₁ M₂ C₁ C₂ B₁ B₂ : Type u}
  [Category.{u₁} M₁] [Category.{u₁} M₂] [Category.{u₁} C₁] [Category.{u₁} C₂]
  [Category.{u₁} B₁] [Category.{u₁} B₂]
  {P₁ : M₁ ⥤ B₁} {Q₁ : C₁ ⥤ B₁} {P₂ : M₂ ⥤ B₂} {Q₂ : C₂ ⥤ B₂}
  {M : M₂ ⥤ M₁} {C : C₂ ⥤ C₁} {B : B₂ ⥤ B₁}

/-- The functor between the categorical pullbacks of `(P₂, Q₂)` and `(P₁, Q₁)` induced by
functors `M : M₂ ⥤ M₁`, `C : C₂ ⥤ C₁`, `B : B₂ ⥤ B₁` and natural isomorphisms
`e : M ⋙ P₁ ≅ P₂ ⋙ B`, `d : C ⋙ Q₁ ≅ Q₂ ⋙ B`. This is a transparent abbreviation for
`Stacks.CategoryTheory.Limits.CategoricalPullback.map`, whose object and morphism formulas
are used definitionally below. -/
abbrev pullbackMap (e : M ⋙ P₁ ≅ P₂ ⋙ B) (d : C ⋙ Q₁ ≅ Q₂ ⋙ B) :
    CategoricalPullback P₂ Q₂ ⥤ CategoricalPullback P₁ Q₁ :=
  Stacks.CategoryTheory.Limits.CategoricalPullback.map P₂ Q₂ M C B P₁ Q₁ d e.symm

/-- The functor `pullbackMap` is faithful when the two factor functors are. -/
theorem pullbackMap_faithful (e : M ⋙ P₁ ≅ P₂ ⋙ B) (d : C ⋙ Q₁ ≅ Q₂ ⋙ B)
    [M.Faithful] [C.Faithful] : (pullbackMap e d).Faithful where
  map_injective {x y} φ ψ h := by
    have h1 : M.map φ.fst = M.map ψ.fst := congrArg CategoricalPullback.Hom.fst h
    have h2 : C.map φ.snd = C.map ψ.snd := congrArg CategoricalPullback.Hom.snd h
    exact CategoricalPullback.hom_ext (M.map_injective h1) (C.map_injective h2)

/-- The functor `pullbackMap` is full when the two factor functors are full and `B` is
faithful. -/
theorem pullbackMap_full (e : M ⋙ P₁ ≅ P₂ ⋙ B) (d : C ⋙ Q₁ ≅ Q₂ ⋙ B)
    [M.Full] [C.Full] [B.Faithful] : (pullbackMap e d).Full where
  map_surjective {x y} φ' := by
    obtain ⟨f, hf⟩ := M.map_surjective φ'.fst
    obtain ⟨g, hg⟩ := C.map_surjective φ'.snd
    have hφw : P₁.map (M.map f) ≫ e.hom.app y.fst ≫ B.map y.iso.hom ≫ d.inv.app y.snd =
        (e.hom.app x.fst ≫ B.map x.iso.hom ≫ d.inv.app x.snd) ≫ Q₁.map (C.map g) := by
      have hφw0 : P₁.map φ'.fst ≫
          (e.hom.app y.fst ≫ B.map y.iso.hom ≫ d.inv.app y.snd) =
        (e.hom.app x.fst ≫ B.map x.iso.hom ≫ d.inv.app x.snd) ≫ Q₁.map φ'.snd := φ'.w
      rwa [← hf, ← hg] at hφw0
    have h3 : P₁.map (M.map f) ≫ e.hom.app y.fst ≫ B.map y.iso.hom =
        e.hom.app x.fst ≫ B.map x.iso.hom ≫ d.inv.app x.snd ≫ Q₁.map (C.map g) ≫
          d.hom.app y.snd := by
      have h := congrArg (· ≫ d.hom.app y.snd) hφw
      simpa only [Category.assoc, d.inv_hom_id_app, Category.comp_id, Category.id_comp,
        Functor.comp_obj] using h
    have e1 : B.map (P₂.map f) =
        e.inv.app x.fst ≫ (P₁.map (M.map f) ≫ e.hom.app y.fst) := by
      have h := e.hom.naturality f
      rw [Functor.comp_map, Functor.comp_map] at h
      change P₁.map (M.map f) ≫ e.hom.app y.fst =
        e.hom.app x.fst ≫ B.map (P₂.map f) at h
      rw [h, ← Category.assoc, e.inv_hom_id_app, Category.id_comp]
    have e2 : B.map (Q₂.map g) =
        d.inv.app x.snd ≫ (Q₁.map (C.map g) ≫ d.hom.app y.snd) := by
      have h := d.hom.naturality g
      rw [Functor.comp_map, Functor.comp_map] at h
      change Q₁.map (C.map g) ≫ d.hom.app y.snd =
        d.hom.app x.snd ≫ B.map (Q₂.map g) at h
      rw [h, ← Category.assoc, d.inv_hom_id_app, Category.id_comp]
    have hw : P₂.map f ≫ y.iso.hom = x.iso.hom ≫ Q₂.map g := by
      apply B.map_injective
      rw [B.map_comp, B.map_comp, e1, e2]
      simp only [Category.assoc]
      rw [h3, ← Category.assoc]
      simp only [Functor.comp_obj, e.inv_hom_id_app]
      exact Category.id_comp _
    refine ⟨⟨f, g, hw⟩, ?_⟩
    apply CategoricalPullback.hom_ext
    · show M.map f = φ'.fst
      exact hf
    · show C.map g = φ'.snd
      exact hg

/-- The functor `pullbackMap` is essentially surjective when the two factor functors are
essentially surjective and `B` is full and faithful. -/
theorem pullbackMap_essSurj (e : M ⋙ P₁ ≅ P₂ ⋙ B) (d : C ⋙ Q₁ ≅ Q₂ ⋙ B)
    [M.EssSurj] [C.EssSurj] [B.Full] [B.Faithful] : (pullbackMap e d).EssSurj where
  mem_essImage y' := by
    let u := M.objPreimage y'.fst
    let v := C.objPreimage y'.snd
    let α := M.objObjPreimageIso y'.fst
    let β := C.objObjPreimageIso y'.snd
    let jj : B.obj (P₂.obj u) ≅ B.obj (Q₂.obj v) :=
      (e.app u).symm ≪≫ P₁.mapIso α ≪≫ y'.iso ≪≫ (Q₁.mapIso β).symm ≪≫ d.app v
    have hB : B.map (B.preimageIso jj).hom = jj.hom := B.map_preimage _
    refine ⟨⟨u, v, B.preimageIso jj⟩, ⟨CategoricalPullback.mkIso α β ?_⟩⟩
    show P₁.map α.hom ≫ y'.iso.hom =
      ((e.app u).hom ≫ B.map (B.preimageIso jj).hom ≫ (d.app v).inv) ≫ Q₁.map β.hom
    rw [hB]
    have hJh : jj.hom =
        (e.app u).inv ≫ P₁.map α.hom ≫ y'.iso.hom ≫ Q₁.map β.inv ≫ (d.app v).hom := by
      show (((e.app u).symm ≪≫ P₁.mapIso α ≪≫ y'.iso ≪≫ (Q₁.mapIso β).symm ≪≫ d.app v).hom =
        (e.app u).inv ≫ P₁.map α.hom ≫ y'.iso.hom ≫ Q₁.map β.inv ≫ (d.app v).hom)
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
        Iso.app_hom, Iso.app_inv]
    rw [hJh]
    simp only [Iso.app_hom, Iso.app_inv, Category.assoc,
      Iso.hom_inv_id_app_assoc, d.hom_inv_id_app_assoc,
      ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id,
      Category.comp_id]

/-- The functor `pullbackMap` is an equivalence when the three factor functors are. -/
theorem pullbackMap_isEquivalence (e : M ⋙ P₁ ≅ P₂ ⋙ B) (d : C ⋙ Q₁ ≅ Q₂ ⋙ B)
    [M.IsEquivalence] [C.IsEquivalence] [B.IsEquivalence] : (pullbackMap e d).IsEquivalence := by
  have : (pullbackMap e d).Faithful := pullbackMap_faithful e d
  have : (pullbackMap e d).Full := pullbackMap_full e d
  have : (pullbackMap e d).EssSurj := pullbackMap_essSurj e d
  exact (Functor.isEquivalence_iff_essImage_of_full_of_faithful (pullbackMap e d)).mpr
    ((Functor.essSurj_iff_essImage_eq_top (pullbackMap e d)).mp inferInstance)

end HodgeAtoms.Stack


