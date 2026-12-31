module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_unique

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Descent cocycle for a lift under a stabilizer-preserving map: for any
stabilizer-preserving `f : W ⟶ X`, any scheme `B`, objects `x x2` of `W` over `B`,
a morphism `δ` in `X` over `B` from `f(x)` to `f(x2)`, any morphism `p : Z ⟶ B`, and a
morphism `γZ` over `Z` between the pullbacks of `x` and `x2` whose image under `f` is
the transport of the pullback of `δ` along the naturality isomorphisms of `f` on `p`,
the two pullbacks of `γZ` to any scheme over `B` through two maps to `Z` agree in the
descent-data sense, because both composites are lifts of the same morphism in `X`
under `f`. This is the uniqueness step behind the descent in Stacks Project,
Lemma 106.13.5 (Tag 0DUQ) and Lemma 106.13.7 (Tag 0DUS). -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_comparison_full_affine_lift_x_after_cover_chart_morphism_overlap_compat"]
theorem glueWellNighAffine_localComparison_full_affine_liftX_afterCover_chartMorphism_overlapCompat
    (X W : StackInGroupoids.{u})
    (f : StackInGroupoids.Hom W X)
    (hf_stab : IsStabilizerPreserving f)
    (B : Scheme.{u})
    (x x2 : W.toSchPseudofunctor.obj ⟨op B⟩)
    (δ : (f.app ⟨op B⟩).toFunctor.obj x ⟶ (f.app ⟨op B⟩).toFunctor.obj x2)
    (Z : Scheme.{u}) (p : Z ⟶ B)
    (γZ : (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x ⟶
      (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x2)
    (hγZ : (f.app ⟨op Z⟩).toFunctor.map γZ =
      (f.naturalityObjIso p.op.toLoc x).hom ≫
        (X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map δ ≫
        (f.naturalityObjIso p.op.toLoc x2).inv) :
    ∀ ⦃Y : Scheme.{u}⦄ (q : Y ⟶ B) (f₁ f₂ : Y ⟶ Z)
      (hf₁ : f₁ ≫ p = q) (hf₂ : f₂ ≫ p = q),
      (W.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map γZ ≫
          (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) x2).hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ =
        (CategoryTheory.Pseudofunctor.DescentData.ofObj
            (f := fun _ : Unit => p) x).hom
            (i₁ := Unit.unit) (i₂ := Unit.unit) q f₁ f₂ hf₁ hf₂ ≫
          (W.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.map γZ := by
  intro Y q f₁ f₂ hf₁ hf₂
  apply glueWellNighAffine_localComparison_full_affine_liftX_unique f hf_stab (op Y)
  have hstep : ∀ (g : Y ⟶ Z) (hg : g ≫ p = q),
      (f.app ⟨op Y⟩).toFunctor.map
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γZ) =
        (f.app ⟨op Y⟩).toFunctor.map
            ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
                (by change (g ≫ p).op.toLoc = q.op.toLoc; rw [hg])).inv.toNatTrans.app x) ≫
          (f.naturalityObjIso q.op.toLoc x).hom ≫
            (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map δ ≫
            (f.naturalityObjIso q.op.toLoc x2).inv ≫
            (f.app ⟨op Y⟩).toFunctor.map
              ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
                  (by change (g ≫ p).op.toLoc = q.op.toLoc; rw [hg])).hom.toNatTrans.app x2) := by
    intro g hg
    have hcomp : p.op.toLoc ≫ g.op.toLoc = q.op.toLoc := by
      change (g ≫ p).op.toLoc = q.op.toLoc
      rw [hg]
    have hx_hom :=
      Pseudofunctor.StrongTrans.naturalityObjIso_hom_comp'
        f p.op.toLoc g.op.toLoc q.op.toLoc hcomp x
    have hx2_hom :=
      Pseudofunctor.StrongTrans.naturalityObjIso_hom_comp'
        f p.op.toLoc g.op.toLoc q.op.toLoc hcomp x2
    have hx_cancel :
        (f.app ⟨op Y⟩).toFunctor.map
            ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.app x) ≫
          (f.naturalityObjIso q.op.toLoc x).hom =
        (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)).hom ≫
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (f.naturalityObjIso p.op.toLoc x).hom ≫
          (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.app
            ((f.app ⟨op B⟩).toFunctor.obj x) := by
      rw [hx_hom]
      simp [← Functor.map_comp_assoc]
    have hx2_cancel :
        (f.naturalityObjIso q.op.toLoc x2).inv ≫
          (f.app ⟨op Y⟩).toFunctor.map
            ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app x2) =
        (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app
            ((f.app ⟨op B⟩).toFunctor.obj x2) ≫
          (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
            (f.naturalityObjIso p.op.toLoc x2).inv ≫
          (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x2)).inv := by
      rw [Iso.inv_comp_eq]
      symm
      rw [hx2_hom]
      have hX_inv :
          (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.app
              ((f.app ⟨op B⟩).toFunctor.obj x2) ≫
            (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app
              ((f.app ⟨op B⟩).toFunctor.obj x2) = 𝟙 _ := by
        simp
      rw [Category.assoc, Category.assoc, Category.assoc]
      have hX_inv_r := reassoc_of% hX_inv
      rw [hX_inv_r, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Iso.hom_inv_id, Category.comp_id]
    have hnat_X :
        (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.app
            ((f.app ⟨op B⟩).toFunctor.obj x) ≫
          (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map δ ≫
          (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app
            ((f.app ⟨op B⟩).toFunctor.obj x2) =
        (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map δ) := by
      have h :=
        ((X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.naturality δ)
      simp
    calc
      (f.app ⟨op Y⟩).toFunctor.map
          ((W.toSchPseudofunctor.map g.op.toLoc).toFunctor.map γZ)
        = (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)).hom ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((f.app ⟨op Z⟩).toFunctor.map γZ) ≫
            (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x2)).inv := by
          rw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality_assoc]
          simp
      _ = (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)).hom ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (f.naturalityObjIso p.op.toLoc x).hom ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              ((X.toSchPseudofunctor.map p.op.toLoc).toFunctor.map δ) ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (f.naturalityObjIso p.op.toLoc x2).inv ≫
            (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x2)).inv := by
          rw [hγZ]
          simp [Functor.map_comp, Category.assoc]
      _ = (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x)).hom ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (f.naturalityObjIso p.op.toLoc x).hom ≫
            (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).inv.toNatTrans.app
              ((f.app ⟨op B⟩).toFunctor.obj x) ≫
            (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map δ ≫
            (X.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app
              ((f.app ⟨op B⟩).toFunctor.obj x2) ≫
            (X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
              (f.naturalityObjIso p.op.toLoc x2).inv ≫
            (f.naturalityObjIso g.op.toLoc ((W.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x2)).inv := by
          simp only [← hnat_X, Category.assoc]
      _ = _ := by
          have := congrArg
            (fun m => m ≫ (X.toSchPseudofunctor.map q.op.toLoc).toFunctor.map δ ≫
              ((f.naturalityObjIso q.op.toLoc x2).inv ≫
                (f.app ⟨op Y⟩).toFunctor.map
                  ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc hcomp).hom.toNatTrans.app x2)))
            hx_cancel.symm
          simp only [Category.assoc, hx2_cancel] at this ⊢
          exact this
  dsimp only [CategoryTheory.Pseudofunctor.DescentData.ofObj]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    hstep f₁ hf₁, hstep f₂ hf₂]
  simp only [Category.assoc]
  have hW_id (g : Y ⟶ Z) (hg : g ≫ p = q) (m : W.toSchPseudofunctor.obj ⟨op B⟩) :
      (f.app ⟨op Y⟩).toFunctor.map
          ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
              (by change (g ≫ p).op.toLoc = q.op.toLoc; rw [hg])).hom.toNatTrans.app m) ≫
        (f.app ⟨op Y⟩).toFunctor.map
          ((W.toSchPseudofunctor.mapComp' p.op.toLoc g.op.toLoc q.op.toLoc
              (by change (g ≫ p).op.toLoc = q.op.toLoc; rw [hg])).inv.toNatTrans.app m) = 𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  have hW_id_r (g : Y ⟶ Z) (hg : g ≫ p = q) (m : W.toSchPseudofunctor.obj ⟨op B⟩) :=
    reassoc_of% (hW_id g hg m)
  rw [hW_id_r f₁ hf₁ x2, hW_id_r f₂ hf₂ x]

end HodgeAtoms.Stack
