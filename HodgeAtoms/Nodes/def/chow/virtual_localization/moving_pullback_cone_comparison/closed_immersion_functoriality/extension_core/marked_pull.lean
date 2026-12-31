module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.marked_restriction

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A scheme point of the refined chart lying over the original marked lift gives a common
stack point with the two prescribed composites, over the specified scheme maps. -/
theorem coneSpecialization_markedPull {X : StackInGroupoids.{0}} {C D V : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) (A : StackInGroupoids.Hom (schemeStack D) X)
    (s : StackInGroupoids.Hom (schemeStack V) (schemeStack C))
    (h : StackInGroupoids.Hom (schemeStack V) (schemeStack D))
    (c : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (s.vcomp L) (h.vcomp A))
    {z w : (schemeStack V).toSchPseudofunctor.CoGrothendieck}
    (a : (map s).obj z ⟶ ⟨C, ⟨⟨𝟙 C⟩⟩⟩) (b : (map h).obj z ⟶ ⟨D, ⟨⟨𝟙 D⟩⟩⟩)
    (a' : (map s).obj w ⟶ ⟨C, ⟨⟨𝟙 C⟩⟩⟩) (b' : (map h).obj w ⟶ ⟨D, ⟨⟨𝟙 D⟩⟩⟩)
    {o : X.toSchPseudofunctor.CoGrothendieck}
    (δ : (map A).obj ((map h).obj z) ⟶ o)
    (f : o ⟶ schemePointObject L) (g : o ⟶ schemePointObject A)
    {T : Scheme.{0}} (r : T ⟶ z.base) (y : T ⟶ w.base)
    (eq : y ≫ w.fiber.down.as = r ≫ z.fiber.down.as) :
    let F := map h ⋙ map A
    let e := fun (x : (schemeStack V).toSchPseudofunctor.CoGrothendieck) =>
      (ι X.toSchPseudofunctor x.base).map ((c.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
    δ ≫ f = e z ≫ (map L).map a →
    δ ≫ g = (map A).map b →
    ∃ (v : X.toSchPseudofunctor.obj ⟨op T⟩)
      (d : (⟨T,v⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ o)
      (n : (⟨T,v⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ F.obj w),
      d.base = r ≫ δ.base ∧ n.base = y ∧
      d ≫ f = n ≫ e w ≫ (map L).map a' ∧ d ≫ g = n ≫ (map A).map b' := by
  intro F e hf hg
  let t : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨T, ⟨⟨r ≫ z.fiber.down.as⟩⟩⟩
  obtain ⟨p, hp⟩ := exists_schemeStack_arrow (r ≫ z.fiber.down.as) z.fiber.down.as r rfl
  obtain ⟨q, hq⟩ := exists_schemeStack_arrow (r ≫ z.fiber.down.as) w.fiber.down.as y eq
  change t ⟶ z at p
  change t ⟶ w at q
  obtain ⟨l, k⟩ := coneSpecialization_markedRestriction L A s h c a b a' b' p q
  refine ⟨(F.obj t).fiber, F.map p ≫ δ, F.map q, congrArg (· ≫ δ.base) hp, hq, ?_, ?_⟩
  · rw [Category.assoc, hf]
    exact l
  · rw [Category.assoc, hg]
    exact k

end HodgeAtoms.Stack
