module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import TauCeti.AlgebraicGeometry.Stack.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.Cat
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.cover_amalgamation

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

/-- Two parallel arrows in the total category of a prestack with groupoid fibres over schemes,
with the same base map, agree if they agree after precomposition by an arrow over a flat,
locally finitely presented surjective map. -/
theorem total_arrow_cancel_prestack (F : SchPseudofunctor.{0})
    (hG : ∀ V : Scheme.{0}, IsGroupoid (F.obj ⟨op V⟩))
    [F.IsPrestack Scheme.fppfTopology]
    {x y w : F.CoGrothendieck} (p : w ⟶ x)
    [Flat p.base] [LocallyOfFinitePresentation p.base] [Surjective p.base]
    {f g : x ⟶ y} (hb : f.base = g.base) (h : p ≫ f = p ≫ g) : f = g := by
  rcases f with ⟨b, φ⟩
  rcases g with ⟨b', φ'⟩
  dsimp only at hb
  subst hb
  have hfiber : (p ≫ (⟨b, φ⟩ : x ⟶ y)).fiber =
      (p ≫ (⟨b, φ'⟩ : x ⟶ y)).fiber := by
    exact eq_of_heq (congr_arg_heq (fun t : w ⟶ y => t.fiber) h)
  simp only [CategoryTheory.Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber] at hfiber
  haveI : IsGroupoid (F.obj ⟨op w.base⟩) := hG w.base
  haveI : IsIso p.fiber := IsGroupoid.all_isIso p.fiber
  have h1 : ((F.map p.base.op.toLoc).toFunctor.map φ) ≫
        (F.mapComp b.op.toLoc p.base.op.toLoc).inv.toNatTrans.app y.fiber =
      ((F.map p.base.op.toLoc).toFunctor.map φ') ≫
        (F.mapComp b.op.toLoc p.base.op.toLoc).inv.toNatTrans.app y.fiber :=
    (cancel_epi p.fiber).1 hfiber
  have hα : IsIso ((F.mapComp b.op.toLoc p.base.op.toLoc).inv.toNatTrans.app y.fiber) := by
    change IsIso ((Cat.Hom.toNatIso (F.mapComp b.op.toLoc p.base.op.toLoc)).app y.fiber).inv
    infer_instance
  haveI := hα
  have hmap : (F.map p.base.op.toLoc).toFunctor.map φ =
      (F.map p.base.op.toLoc).toFunctor.map φ' :=
    (cancel_mono ((F.mapComp b.op.toLoc p.base.op.toLoc).inv.toNatTrans.app y.fiber)).1 h1
  have hφ : φ = φ' := by
    refine hom_ext_of_prestack (J := Scheme.fppfTopology) (G := F)
      (T := x.base) (M := x.fiber)
      (N := (F.map b.op.toLoc).toFunctor.obj y.fiber)
      (S := Sieve.generate (Presieve.singleton p.base))
      (generate_singleton_mem_fppf p.base) ?_
    intro T' a ha
    rw [CategoryTheory.Sieve.generate_apply] at ha
    obtain ⟨Y, k, g', hg', rfl⟩ := ha
    cases hg'
    let f₁ := p.base.op.toLoc
    let g₁ := k.op.toLoc
    let fg := (k ≫ p.base).op.toLoc
    have hfg : f₁ ≫ g₁ = fg := by
      simp [f₁, g₁, fg]
    let c := F.mapComp' f₁ g₁ fg hfg
    have h2 : c.hom.toNatTrans.app x.fiber ≫
        (F.map g₁).toFunctor.map ((F.map f₁).toFunctor.map φ) ≫
        c.inv.toNatTrans.app ((F.map b.op.toLoc).toFunctor.obj y.fiber) =
        (F.map fg).toFunctor.map φ := by
      exact CategoryTheory.Pseudofunctor.mapComp'_naturality_2 (F := F)
        (f := f₁) (g := g₁) (fg := fg) (hfg := hfg)
        (X := x.fiber) (Y := (F.map b.op.toLoc).toFunctor.obj y.fiber) (a := φ)
    have h2' : c.hom.toNatTrans.app x.fiber ≫
        (F.map g₁).toFunctor.map ((F.map f₁).toFunctor.map φ') ≫
        c.inv.toNatTrans.app ((F.map b.op.toLoc).toFunctor.obj y.fiber) =
        (F.map fg).toFunctor.map φ' := by
      exact CategoryTheory.Pseudofunctor.mapComp'_naturality_2 (F := F)
        (f := f₁) (g := g₁) (fg := fg) (hfg := hfg)
        (X := x.fiber) (Y := (F.map b.op.toLoc).toFunctor.obj y.fiber) (a := φ')
    calc
      (F.map fg).toFunctor.map φ
          = c.hom.toNatTrans.app x.fiber ≫
              (F.map g₁).toFunctor.map ((F.map f₁).toFunctor.map φ) ≫
              c.inv.toNatTrans.app ((F.map b.op.toLoc).toFunctor.obj y.fiber) := h2.symm
      _ = c.hom.toNatTrans.app x.fiber ≫
              (F.map g₁).toFunctor.map ((F.map f₁).toFunctor.map φ') ≫
              c.inv.toNatTrans.app ((F.map b.op.toLoc).toFunctor.obj y.fiber) := by
            rw [hmap]
      _ = (F.map fg).toFunctor.map φ' := h2'
  refine Hom.ext _ _ rfl ?_
  simpa only [eqToHom_refl, Category.comp_id] using hφ

end HodgeAtoms.Stack

end
