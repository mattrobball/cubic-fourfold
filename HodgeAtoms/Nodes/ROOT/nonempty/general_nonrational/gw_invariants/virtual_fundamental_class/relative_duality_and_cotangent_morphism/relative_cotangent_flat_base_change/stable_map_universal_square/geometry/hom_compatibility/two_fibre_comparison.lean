module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.ladder
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Naturality of a transformation of pseudofunctors along a composite, at an object. -/
theorem strongTrans_naturality_comp'_app {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{0, 1}}
    (α : F ⟶ G) {a b c : B} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c) (h : f ≫ g = k) (x : F.obj a) :
    (α.naturality k).hom.toNatTrans.app x ≫
        (G.mapComp' f g k h).hom.toNatTrans.app ((α.app a).toFunctor.obj x) =
      (α.app c).toFunctor.map ((F.mapComp' f g k h).hom.toNatTrans.app x) ≫
        (α.naturality g).hom.toNatTrans.app ((F.map f).toFunctor.obj x) ≫
          (G.map g).toFunctor.map ((α.naturality f).hom.toNatTrans.app x) := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp, Pseudofunctor.mapComp'_eq_mapComp,
    Pseudofunctor.StrongTrans.naturality_comp_hom_app]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))

variable {C : Type*} [Category* C] {M B D K : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}}
  (p : M ⟶ B) (t : D ⟶ B) (b : B ⟶ K)

/-- The structure isomorphism of an object of a 2-fibre product is compatible with restriction,
after a further transformation. -/
theorem twoFibre_iso_restrict {W W' : C} (ψ : W' ⟶ W)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (z' : CategoricalPullback (p.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor)
    (l : z' ⟶ (TauCeti.Stack.twoFiberProduct.map p t ψ.op).obj z) :
    (b.app ⟨op W'⟩).toFunctor.map ((p.app ⟨op W'⟩).toFunctor.map l.fst) ≫
        ((b.app ⟨op W'⟩).toFunctor.map ((p.naturality ψ.op.toLoc).hom.toNatTrans.app z.fst) ≫
          (b.naturality ψ.op.toLoc).hom.toNatTrans.app ((p.app ⟨op W⟩).toFunctor.obj z.fst)) ≫
        (K.map ψ.op.toLoc).toFunctor.map ((b.app ⟨op W⟩).toFunctor.map z.iso.hom) =
      (b.app ⟨op W'⟩).toFunctor.map z'.iso.hom ≫
        (b.app ⟨op W'⟩).toFunctor.map ((t.app ⟨op W'⟩).toFunctor.map l.snd) ≫
          ((t ≫ b).naturality ψ.op.toLoc).hom.toNatTrans.app z.snd := by
  have hw : (p.app ⟨op W'⟩).toFunctor.map l.fst ≫
      (p.naturality ψ.op.toLoc).hom.toNatTrans.app z.fst ≫
        (B.map ψ.op.toLoc).toFunctor.map z.iso.hom ≫
          (t.naturality ψ.op.toLoc).inv.toNatTrans.app z.snd =
      z'.iso.hom ≫ (t.app ⟨op W'⟩).toFunctor.map l.snd := l.w
  refine (fibre_iso_restrict (fB := (B.map ψ.op.toLoc).toFunctor)
    (fK := (K.map ψ.op.toLoc).toFunctor)
    (b := (b.app ⟨op W⟩).toFunctor) (b' := (b.app ⟨op W'⟩).toFunctor)
    (p' := (p.app ⟨op W'⟩).toFunctor) (t' := (t.app ⟨op W'⟩).toFunctor)
    (fun x => (b.naturality ψ.op.toLoc).hom.toNatTrans.app x)
    (fun g => (b.naturality ψ.op.toLoc).hom.toNatTrans.naturality g)
    ((Cat.Hom.toNatIso (p.naturality ψ.op.toLoc)).app z.fst)
    ((Cat.Hom.toNatIso (t.naturality ψ.op.toLoc)).app z.snd)
    z.iso.hom z'.iso.hom l.fst l.snd hw).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (Pseudofunctor.StrongTrans.comp_naturality_hom_app t b ψ.op.toLoc z.snd).symm)

/-- The comparison attached to an object of a 2-fibre product over a pseudofunctor with only
trivial isomorphisms is compatible with restriction. -/
theorem twoFibre_comparison_restrict (hsub : ∀ (W : C) (x y : D.obj ⟨op W⟩), Subsingleton (x ⟶ y))
    {T W W' : C} (ψ : W' ⟶ W) (a : W ⟶ T) (a' : W' ⟶ T)
    (e : a.op.toLoc ≫ ψ.op.toLoc = a'.op.toLoc) (x₀ : D.obj ⟨op T⟩)
    (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : (D.map a.op.toLoc).toFunctor.obj x₀ ⟶ z.snd)
    (z' : CategoricalPullback (p.app ⟨op W'⟩).toFunctor (t.app ⟨op W'⟩).toFunctor)
    (h' : (D.map a'.op.toLoc).toFunctor.obj x₀ ⟶ z'.snd)
    (l : z' ≅ (TauCeti.Stack.twoFiberProduct.map p t ψ.op).obj z) :
    (((t ≫ b).naturality a'.op.toLoc).inv.toNatTrans.app x₀ ≫
        ((t ≫ b).app ⟨op W'⟩).toFunctor.map h' ≫
          (b.app ⟨op W'⟩).toFunctor.map z'.iso.inv) ≫
      (b.app ⟨op W'⟩).toFunctor.map ((p.app ⟨op W'⟩).toFunctor.map l.hom.fst) ≫
        (b.app ⟨op W'⟩).toFunctor.map ((p.naturality ψ.op.toLoc).hom.toNatTrans.app z.fst) ≫
          (b.naturality ψ.op.toLoc).hom.toNatTrans.app ((p.app ⟨op W⟩).toFunctor.obj z.fst) =
      (K.mapComp' a.op.toLoc ψ.op.toLoc a'.op.toLoc e).hom.toNatTrans.app
          (((t ≫ b).app ⟨op T⟩).toFunctor.obj x₀) ≫
        (K.map ψ.op.toLoc).toFunctor.map
          (((t ≫ b).naturality a.op.toLoc).inv.toNatTrans.app x₀ ≫
            ((t ≫ b).app ⟨op W⟩).toFunctor.map h ≫ (b.app ⟨op W⟩).toFunctor.map z.iso.inv) := by
  have hs := hsub W'
  exact fibre_comparison_restrict (fE := (M.map ψ.op.toLoc).toFunctor)
    (fK := (K.map ψ.op.toLoc).toFunctor) (fD := (D.map ψ.op.toLoc).toFunctor)
    (c := (p.app ⟨op W⟩).toFunctor ⋙ (b.app ⟨op W⟩).toFunctor)
    (c' := (p.app ⟨op W'⟩).toFunctor ⋙ (b.app ⟨op W'⟩).toFunctor)
    (τ := ((t ≫ b).app ⟨op W⟩).toFunctor) (τ' := ((t ≫ b).app ⟨op W'⟩).toFunctor)
    (fun x => (b.app ⟨op W'⟩).toFunctor.map ((p.naturality ψ.op.toLoc).hom.toNatTrans.app x) ≫
      (b.naturality ψ.op.toLoc).hom.toNatTrans.app ((p.app ⟨op W⟩).toFunctor.obj x))
    (fun x => ((t ≫ b).naturality ψ.op.toLoc).hom.toNatTrans.app x)
    (fun g => ((t ≫ b).naturality ψ.op.toLoc).hom.toNatTrans.naturality g)
    ((Cat.Hom.toNatIso ((t ≫ b).naturality a.op.toLoc)).app x₀).symm
    ((Cat.Hom.toNatIso ((t ≫ b).naturality a'.op.toLoc)).app x₀).symm
    h h' ((b.app ⟨op W⟩).toFunctor.mapIso z.iso) ((b.app ⟨op W'⟩).toFunctor.mapIso z'.iso)
    ((CategoricalPullback.π₁ _ _).mapIso l) l.hom.snd
    (twoFibre_iso_restrict p t b ψ z z' l.hom) _ _
    (strongTrans_naturality_comp'_app (t ≫ b) a.op.toLoc ψ.op.toLoc a'.op.toLoc e x₀)

end HodgeAtoms.Stack
