module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_presheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Groupoid

/-!
# General fibre lemmas for sections of representable separated morphisms of stacks

Pure category-theory lemmas on a categorical pullback along a section.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

section Fibre

variable {Xb Pb Tb : Type*} [Category Xb] [Category Pb] [Category Tb]

/-- The categorical pullback `X ×_P T` along a section `σ : X ⟶ P` of `q : P ⟶ X` (over a
discrete test category `T`) is thin: there is at most one morphism between any two objects. -/
theorem subsingleton_hom_categoricalPullback_section [IsDiscrete Tb]
    (qb : Pb ⥤ Xb) (σb : Xb ⥤ Pb) (ησ : σb ⋙ qb ≅ 𝟭 Xb) (tb : Tb ⥤ Pb)
    (c d : CategoricalPullback σb tb) : Subsingleton (c ⟶ d) := by
  constructor
  intro f f'
  have hsnd : f.snd = f'.snd := Subsingleton.elim _ _
  have h1 : σb.map f.fst = c.iso.hom ≫ tb.map f.snd ≫ d.iso.inv := by
    rw [← Category.assoc, ← f.w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1' : σb.map f'.fst = c.iso.hom ≫ tb.map f'.snd ≫ d.iso.inv := by
    rw [← Category.assoc, ← f'.w, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h2 : (σb ⋙ qb).map f.fst = (σb ⋙ qb).map f'.fst := by
    rw [Functor.comp_map, Functor.comp_map, h1, h1', hsnd]
  have key : ∀ {A B : Xb} (g : A ⟶ B),
      (σb ⋙ qb).map g = (ησ.app A).hom ≫ g ≫ (ησ.app B).inv := by
    intro A B g
    have hnat : (σb ⋙ qb).map g ≫ (ησ.app B).hom = (ησ.app A).hom ≫ (𝟭 Xb).map g :=
      ησ.hom.naturality g
    rw [Functor.id_map] at hnat
    calc (σb ⋙ qb).map g
        = ((σb ⋙ qb).map g ≫ (ησ.app B).hom) ≫ (ησ.app B).inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((ησ.app A).hom ≫ g) ≫ (ησ.app B).inv := by rw [hnat]
      _ = (ησ.app A).hom ≫ g ≫ (ησ.app B).inv := Category.assoc _ _ _
  have hfst : f.fst = f'.fst := by
    rw [key, key] at h2
    exact (cancel_mono (ησ.app d.fst).inv).mp ((cancel_epi (ησ.app c.fst).hom).mp h2)
  exact CategoricalPullback.hom_ext hfst hsnd

/-- Given an object `c` of `X ×_P T` (along a section `σ` of `q` and a discrete test `T`), the
two "sections" of `P ×_X T` over the `T`-component of `c` are isomorphic. -/
theorem categoricalPullback_section_c1_iso_c2 [IsDiscrete Tb]
    (qb : Pb ⥤ Xb) (σb : Xb ⥤ Pb) (ησ : σb ⋙ qb ≅ 𝟭 Xb) (tb : Tb ⥤ Pb) (xb : Tb ⥤ Xb)
    (ξ : xb ≅ tb ⋙ qb) (c : CategoricalPullback σb tb) :
    Nonempty ((⟨tb.obj c.snd, c.snd, (ξ.app c.snd).symm⟩ : CategoricalPullback qb xb) ≅
             (⟨σb.obj (xb.obj c.snd), c.snd, ησ.app (xb.obj c.snd)⟩ :
               CategoricalPullback qb xb)) := by
  let gg := c.snd
  let ι' : c.fst ≅ xb.obj gg := (ησ.app c.fst).symm ≪≫ qb.mapIso c.iso ≪≫ (ξ.app gg).symm
  let k : tb.obj gg ≅ σb.obj (xb.obj gg) := c.iso.symm ≪≫ σb.mapIso ι'
  have hk : k.hom = c.iso.inv ≫ σb.map ι'.hom := rfl
  have hι : ι'.hom = (ησ.app c.fst).inv ≫ qb.map c.iso.hom ≫ (ξ.app gg).symm.hom := rfl
  have hnat : (σb ⋙ qb).map ι'.hom ≫ (ησ.app (xb.obj gg)).hom =
      (ησ.app c.fst).hom ≫ (𝟭 Xb).map ι'.hom := ησ.hom.naturality ι'.hom
  have hw : qb.map k.hom ≫ (ησ.app (xb.obj gg)).hom = (ξ.app gg).symm.hom := by
    rw [hk, Functor.map_comp]
    have h1 : (σb ⋙ qb).map ι'.hom ≫ (ησ.app (xb.obj gg)).hom =
        (ησ.app c.fst).hom ≫ ι'.hom := by
      simpa using ησ.hom.naturality ι'.hom
    calc (qb.map c.iso.inv ≫ qb.map (σb.map ι'.hom)) ≫ (ησ.app (xb.obj gg)).hom
        = qb.map c.iso.inv ≫ ((σb ⋙ qb).map ι'.hom ≫ (ησ.app (xb.obj gg)).hom) := by
            rw [Category.assoc, Functor.comp_map]
      _ = qb.map c.iso.inv ≫ ((ησ.app c.fst).hom ≫ ι'.hom) := by rw [h1]
      _ = (qb.map c.iso.inv ≫ (ησ.app c.fst).hom) ≫ ι'.hom := by rw [Category.assoc]
      _ = (qb.map c.iso.inv ≫ (ησ.app c.fst).hom) ≫
            ((ησ.app c.fst).inv ≫ qb.map c.iso.hom ≫ (ξ.app gg).symm.hom) := by rw [hι]
      _ = qb.map c.iso.inv ≫ (ησ.app c.fst).hom ≫ (ησ.app c.fst).inv ≫
            qb.map c.iso.hom ≫ (ξ.app gg).symm.hom := by rw [Category.assoc]
      _ = qb.map c.iso.inv ≫ qb.map c.iso.hom ≫ (ξ.app gg).symm.hom := by
            rw [Iso.hom_inv_id_assoc]
      _ = qb.map (c.iso.inv ≫ c.iso.hom) ≫ (ξ.app gg).symm.hom := by
            rw [Functor.map_comp, Category.assoc]
      _ = (ξ.app gg).symm.hom := by
            rw [c.iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨CategoricalPullback.mkIso k (Iso.refl gg) ?_⟩
  rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  exact hw

end Fibre

end HodgeAtoms.Stack
