module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.vertical_factor
import HodgeAtoms.Nodes.«def».stack_layer.total_cartesian_square

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Two natural families of arrows into one classified object over the
same test maps determine an isomorphism of stack maps. Its components
are exactly the comparisons between the two given families. -/
theorem totalConeComparison {X : StackInGroupoids.{u}} {P : SchPseudofunctor.{u}}
    {D : Type*} [Category* D] (J : X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    [J.Full] [J.Faithful] (f g : P ⟶ X.toSchPseudofunctor)
    {z : X.toSchPseudofunctor.CoGrothendieck}
    (a : map f ⋙ J ⟶ (Functor.const _).obj (J.obj z))
    (b : map g ⋙ J ⟶ (Functor.const _).obj (J.obj z))
    (h : ∀ x, (J.preimage (a.app x)).base = (J.preimage (b.app x)).base) :
    ∃ e : f ≅ g, ∀ x : P.CoGrothendieck,
      J.map ((ι X.toSchPseudofunctor x.base).map
        ((e.hom.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)) ≫ b.app x = a.app x := by
  let F := X.toSchPseudofunctor
  have h₁ (x : P.CoGrothendieck) :
      ∃ k : (map f).obj x ≅ (map g).obj x, k.hom.base = 𝟙 x.base ∧
        J.map k.hom ≫ b.app x = a.app x := by
    obtain ⟨l, hl, _⟩ := verticalFactorThroughTest (X := X) J
      (x := (f.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (y := (g.app ⟨op x.base⟩).toFunctor.obj x.fiber)
      (z := z) (a.app x) (b.app x) (h x)
    have := X.isGroupoid x.base
    exact ⟨(ι F x.base).mapIso (asIso l), rfl, hl⟩
  choose k hk hm using h₁
  have hn {x y : P.CoGrothendieck} (m : x ⟶ y) :
      (map f).map m ≫ (k y).hom = (k x).hom ≫ (map g).map m := by
    refine eq_of_comp_eq_of_base_eq F X.isGroupoid _ _ (J.preimage (b.app y)) ?_ ?_
    · change m.base ≫ (k y).hom.base = (k x).hom.base ≫ m.base
      rw [hk, hk]
      exact (Category.comp_id m.base).trans (Category.id_comp m.base).symm
    apply J.map_injective
    have ha : J.map ((map f).map m) ≫ a.app y = a.app x :=
      (a.naturality m).trans (Category.comp_id _)
    have hb : J.map ((map g).map m) ≫ b.app y = b.app x :=
      (b.naturality m).trans (Category.comp_id _)
    simp only [J.map_comp, J.map_preimage, Category.assoc, hm, ha, hb]
  let e := NatIso.ofComponents k (fun m => hn m)
  obtain ⟨α, hα⟩ := exists_strongTransIso_of_total f g e hk
  refine ⟨α, fun x => ?_⟩
  exact (congrArg (fun l => J.map l ≫ b.app x) (hα x.base x.fiber)).trans (hm x)

end HodgeAtoms.Stack
