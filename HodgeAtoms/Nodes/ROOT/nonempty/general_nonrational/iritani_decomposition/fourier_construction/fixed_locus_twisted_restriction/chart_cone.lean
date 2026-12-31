module
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Comparison with a scheme chart induces a natural arrow of every
family to the chart family. This also commutes with a vertical comparison
of projected objects, even if it does not lift to the source. -/
theorem bigJFixed_chart_cone {U : Scheme.{0}} {W M : SchPseudofunctor.{0}}
    (z : W ⟶ (schemeStack U).toSchPseudofunctor)
    (p : (schemeStack U).toSchPseudofunctor ⟶ M) (g : W ⟶ M) (e : g ≅ z ≫ p) :
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let t := (map p).obj o
    ∃ a : ∀ x, (map g).obj x ⟶ t,
      (∀ x, (a x).base = ((map z).obj x).fiber.down.as) ∧
      (∀ {x y} (f : x ⟶ y), (map g).map f ≫ a y = a x) ∧
      ∀ (V : Scheme.{0}) (x y : W.obj ⟨op V⟩)
        (r : (z.app ⟨op V⟩).toFunctor.obj x ⟶ (z.app ⟨op V⟩).toFunctor.obj y)
        (l : (g.app ⟨op V⟩).toFunctor.obj x ⟶ (g.app ⟨op V⟩).toFunctor.obj y),
        l ≫ (e.hom.as.app ⟨op V⟩).toNatTrans.app y =
          (e.hom.as.app ⟨op V⟩).toNatTrans.app x ≫ (p.app ⟨op V⟩).toFunctor.map r →
        (ι M V).map l ≫ a ⟨V,y⟩ = a ⟨V,x⟩ := by
  intro o t
  obtain ⟨h⟩ := nonempty_isTerminal_schemeStack_id U
  let f := fun x => h.from ((map z).obj x)
  let d := coGrothendieckMapIso e
  let a := fun x => d.hom.app x ≫ (map p).map (f x)
  refine ⟨a,?_,?_,?_⟩
  · intro x
    have base : (f x).base = ((map z).obj x).fiber.down.as :=
      (Category.comp_id _).symm.trans (f x).fiber.eq.symm
    change (d.hom.app x).base ≫ (f x).base = _
    rw [show (d.hom.app x).base = 𝟙 x.base by
      unfold d; rw [coGrothendieckMapIso_hom_app]; rfl]
    exact (Category.id_comp (f x).base).trans base
  · intro x y l
    have eq : (map (z ≫ p)).map l = (map p).map ((map z).map l) := by
      have h' := (Pseudofunctor.CoGrothendieck.mapCompIso z p).hom.naturality l
      simpa only [Pseudofunctor.CoGrothendieck.mapCompIso,NatIso.ofComponents_hom_app,
        eqToIso.hom,eqToHom_refl,Category.comp_id,Category.id_comp,Functor.comp_map] using h'
    unfold a
    rw [← Category.assoc,d.hom.naturality,eq,Category.assoc,← Functor.map_comp,
      h.hom_ext ((map z).map l ≫ f y) (f x)]
  · intro V x y r l hl
    let b := ι (schemeStack U).toSchPseudofunctor V
    have eq : b.map r ≫ f ⟨V,y⟩ = f ⟨V,x⟩ := h.hom_ext _ _
    unfold a d
    rw [coGrothendieckMapIso_hom_app,coGrothendieckMapIso_hom_app,← Category.assoc,
      ← Functor.map_comp,hl,Functor.map_comp,Category.assoc,
      ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,← Functor.map_comp,eq]
end HodgeAtoms
