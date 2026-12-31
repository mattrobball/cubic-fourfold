module

public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.strict_leg
public import Mathlib.CategoryTheory.EssentiallySmall

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory

universe u v w z w'

namespace HodgeAtoms

variable {B : Type u} [Category.{v} B]
  {F G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{w, z}} {D : B → Type z} [∀ U, Category.{w'} (D U)]
  [∀ U, LocallySmall.{w} (D U)]

/-- The restriction isomorphisms of a system of evaluation functors, read on the shrunk
categories. -/
private noncomputable def shrunkIso {V U : B} {r : D U ⥤ D V} {evU : D U ⥤ ↥(G.obj ⟨op U⟩)}
    {evV : D V ⥤ ↥(G.obj ⟨op V⟩)} {m : ↥(G.obj ⟨op U⟩) ⥤ ↥(G.obj ⟨op V⟩)}
    (nu : r ⋙ evV ≅ evU ⋙ m) :
    ((ShrinkHoms.equivalence (D U)).inverse ⋙ r ⋙ (ShrinkHoms.equivalence (D V)).functor) ⋙
        ((ShrinkHoms.equivalence (D V)).inverse ⋙ evV) ≅
      ((ShrinkHoms.equivalence (D U)).inverse ⋙ evU) ⋙ m :=
  isoWhiskerLeft ((ShrinkHoms.equivalence (D U)).inverse ⋙ r)
      (isoWhiskerRight (ShrinkHoms.equivalence (D V)).unitIso.symm evV) ≪≫
    isoWhiskerLeft (ShrinkHoms.equivalence (D U)).inverse nu

private theorem shrunkIso_hom_app {V U : B} {r : D U ⥤ D V} {evU : D U ⥤ ↥(G.obj ⟨op U⟩)}
    {evV : D V ⥤ ↥(G.obj ⟨op V⟩)} {m : ↥(G.obj ⟨op U⟩) ⥤ ↥(G.obj ⟨op V⟩)}
    (nu : r ⋙ evV ≅ evU ⋙ m) (y : ShrinkHoms (D U)) :
    (shrunkIso nu).hom.app y = nu.hom.app ((ShrinkHoms.equivalence (D U)).inverse.obj y) := by
  refine (congrArg (· ≫ nu.hom.app _) (evV.map_id _)).trans (Category.id_comp _)

private theorem shrunkIso_inv_app {V U : B} {r : D U ⥤ D V} {evU : D U ⥤ ↥(G.obj ⟨op U⟩)}
    {evV : D V ⥤ ↥(G.obj ⟨op V⟩)} {m : ↥(G.obj ⟨op U⟩) ⥤ ↥(G.obj ⟨op V⟩)}
    (nu : r ⋙ evV ≅ evU ⋙ m) (y : ShrinkHoms (D U)) :
    (shrunkIso nu).inv.app y = nu.inv.app ((ShrinkHoms.equivalence (D U)).inverse.obj y) := by
  refine (congrArg (nu.inv.app _ ≫ ·) (evV.map_id _)).trans (Category.comp_id _)

/-- Evaluation functors on locally small categories, compatible with restriction, give a
morphism out of the pseudofunctor of the shrunk categories. -/
theorem shrunkStrongTrans_exists
    (hE : ∀ U : B, F.obj ⟨op U⟩ = Cat.of (ShrinkHoms (D U)))
    (r : ∀ {V U : B} (_ : V ⟶ U), D U ⥤ D V)
    (hR : ∀ {V U : B} (f : V ⟶ U), HEq (F.map ⟨f.op⟩)
      (((ShrinkHoms.equivalence (D U)).inverse ⋙ r f ⋙
        (ShrinkHoms.equivalence (D V)).functor).toCatHom))
    (hI : ∀ U : B, ∃ h, (F.mapId ⟨op U⟩).hom = eqToHom h)
    (hC : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, (F.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h)
    (ev : ∀ U : B, D U ⥤ ↥(G.obj ⟨op U⟩))
    (nu : ∀ {V U : B} (f : V ⟶ U), (r f ⋙ ev V) ≅ (ev U ⋙ (G.map ⟨f.op⟩).toFunctor))
    (nu_id : ∀ (U : B) (y : D U) (hr : (r (𝟙 U)).obj y = y),
      (nu (𝟙 U)).hom.app y ≫ (G.mapId ⟨op U⟩).hom.toNatTrans.app ((ev U).obj y)
        = eqToHom (congrArg (ev U).obj hr))
    (nu_comp : ∀ {W V U : B} (f : V ⟶ U) (g : W ⟶ V) (y : D U)
      (hr : (r (g ≫ f)).obj y = (r f ⋙ r g).obj y),
      (nu (g ≫ f)).hom.app y ≫ (G.mapComp ⟨f.op⟩ ⟨g.op⟩).hom.toNatTrans.app ((ev U).obj y)
        = (ev W).map (eqToHom hr) ≫ (nu g).hom.app ((r f).obj y)
          ≫ (G.map ⟨g.op⟩).toFunctor.map ((nu f).hom.app y)) :
    ∃ s : Pseudofunctor.StrongTrans F G,
      (∀ U : B, (eqToHom (hE U).symm).toFunctor ⋙ (s.app ⟨op U⟩).toFunctor =
        (ShrinkHoms.equivalence (D U)).inverse ⋙ ev U) ∧
      (∀ {V U : B} (f : V ⟶ U) (x : ↥(F.obj ⟨op U⟩)),
        HEq ((s.naturality ⟨f.op⟩).inv.toNatTrans.app x)
          ((nu f).inv.app ((ShrinkHoms.equivalence (D U)).inverse.obj
            ((eqToHom (hE U)).toFunctor.obj x)))) := by
  refine (strictStrongTrans_exists (F := F) (G := G)
    (E := fun U => Cat.of (ShrinkHoms (D U))) hE
    (fun {V U} f => (ShrinkHoms.equivalence (D U)).inverse ⋙ r f ⋙
      (ShrinkHoms.equivalence (D V)).functor) hR hI hC
    (fun U => (ShrinkHoms.equivalence (D U)).inverse ⋙ ev U)
    (fun f => shrunkIso (nu f)) ?_ ?_).imp fun s hs =>
      ⟨hs.1, fun {V U} f x => (hs.2 f x).trans (heq_of_eq (shrunkIso_inv_app (nu f) _))⟩
  · intro U y hr
    refine (congrArg (· ≫ _) (shrunkIso_hom_app (nu (𝟙 U)) y)).trans ?_
    exact nu_id U ((ShrinkHoms.equivalence (D U)).inverse.obj y) hr
  · intro W V U f g y hr
    refine (congrArg (· ≫ _) (shrunkIso_hom_app (nu (g ≫ f)) y)).trans ?_
    refine (nu_comp f g ((ShrinkHoms.equivalence (D U)).inverse.obj y) hr).trans ?_
    refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·)
      (shrunkIso_hom_app (nu g) _).symm (congrArg _ (shrunkIso_hom_app (nu f) y).symm))
    exact (eqToHom_map (ev W) _).trans
      (eqToHom_map ((ShrinkHoms.equivalence (D W)).inverse ⋙ ev W) hr).symm

end HodgeAtoms
