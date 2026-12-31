module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_sieve_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.stack_closed_image_test

public section

universe u v w z t
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map forget)
namespace HodgeAtoms

/-- Transfer a closed image test to a fully faithful map of stacks via its
presentation on total categories. The projection need only be essentially
surjective on slices. -/
theorem closed_image_of_total_presentation
    {X Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (hf : ∀ b, (f.app b).toFunctor.Full ∧ (f.app b).toFunctor.Faithful)
    {C : Type v} [Category.{w} C]
    {F G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{z,t}}
    (g : F ⟶ G) (hG : ∀ T : C, IsGroupoid (G.obj ⟨op T⟩))
    (p : C ⥤ Scheme.{u}) (hp : ∀ U, (Over.post (X := U) p).EssSurj)
    (n : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (w : Y.toSchPseudofunctor.CoGrothendieck ⥤ G.CoGrothendieck)
    [n.EssSurj] [w.Full]
    (e : n ⋙ map g ≅ map f ⋙ w)
    (h : w ⋙ forget G ⋙ p ≅ forget Y.toSchPseudofunctor)
    (hc : ∀ (U : C) (y : G.obj ⟨op U⟩),
      ∃ (Z : Scheme.{u}) (i : Z ⟶ p.obj U), IsClosedImmersion i ∧
        ∀ (W : C) (l : W ⟶ U),
          (g.app ⟨op W⟩).toFunctor.essImage ((G.map l.op.toLoc).toFunctor.obj y) ↔
          ∃ a : p.obj W ⟶ Z, a ≫ i = p.map l) :
    Stack.IsClosedImmersion (X := X) (Y := Y) f := by
  refine Stack.isClosedImmersion_of_closed_image_tests f hf ?_
  intro T y
  let b : Y.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let c := w.obj b
  obtain ⟨Z, i, hi, htest⟩ := hc c.base c.fiber
  let j : p.obj c.base ≅ T := h.app b
  refine ⟨Z, i ≫ j.hom, inferInstance, fun V u => ?_⟩
  refine (coGrothendieck_image_sieve f Y.isGroupoid b V u).trans ?_
  refine (image_sieve_transfer (map f) (map g) n w e (forget Y.toSchPseudofunctor)
    (forget G ⋙ p) h b V u).trans ?_
  refine (image_sieve_factorization g hG p c (hp c.base) i htest V (u ≫ j.inv)).trans ?_
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← Category.assoc, ha, Category.assoc, j.inv_hom_id, Category.comp_id]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, by rw [Category.assoc, Category.assoc, j.hom_inv_id, Category.comp_id]⟩

end HodgeAtoms
