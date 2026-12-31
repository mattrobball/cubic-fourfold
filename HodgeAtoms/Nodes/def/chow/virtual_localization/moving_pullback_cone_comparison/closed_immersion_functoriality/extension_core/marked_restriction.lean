module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.scheme_point_object

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Two lifts to the same paired chart give identical comparison arrows after restriction
to any common point. Each projection uses the arrow of its own scheme chart. -/
theorem coneSpecialization_markedRestriction {X : StackInGroupoids.{0}} {C D V : Scheme.{0}}
    (L : StackInGroupoids.Hom (schemeStack C) X) (A : StackInGroupoids.Hom (schemeStack D) X)
    (s : StackInGroupoids.Hom (schemeStack V) (schemeStack C))
    (h : StackInGroupoids.Hom (schemeStack V) (schemeStack D))
    (c : @Iso ((schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (s.vcomp L) (h.vcomp A))
    {z w t : (schemeStack V).toSchPseudofunctor.CoGrothendieck}
    (a : (map s).obj z ⟶ ⟨C, ⟨⟨𝟙 C⟩⟩⟩) (b : (map h).obj z ⟶ ⟨D, ⟨⟨𝟙 D⟩⟩⟩)
    (a' : (map s).obj w ⟶ ⟨C, ⟨⟨𝟙 C⟩⟩⟩) (b' : (map h).obj w ⟶ ⟨D, ⟨⟨𝟙 D⟩⟩⟩)
    (r : t ⟶ z) (y : t ⟶ w) :
    let F := map h ⋙ map A
    let e := fun (x : (schemeStack V).toSchPseudofunctor.CoGrothendieck) => (ι X.toSchPseudofunctor x.base).map
      ((c.inv.as.app ⟨op x.base⟩).toNatTrans.app x.fiber)
    F.map r ≫ e z ≫ (map L).map a = F.map y ≫ e w ≫ (map L).map a' ∧
    F.map r ≫ (map A).map b = F.map y ≫ (map A).map b' := by
  intro F e
  have uniq {P : Scheme.{0}} {o : (schemeStack P).toSchPseudofunctor.CoGrothendieck}
      (f g : o ⟶ ⟨P, ⟨⟨𝟙 P⟩⟩⟩) : f = g := by
    apply schemeStack_arrow_ext
    exact (Category.comp_id _).symm.trans (((schemeStack_arrow_base
      (p := o.fiber.down.as) f).trans (schemeStack_arrow_base (p := o.fiber.down.as) g).symm).trans
      (Category.comp_id _))
  obtain ⟨N, hn⟩ := exists_iso_map_comp h A s L c.symm
  have nat {x : (schemeStack V).toSchPseudofunctor.CoGrothendieck} (k : t ⟶ x) :
      F.map k ≫ e x = e t ≫ (map L).map ((map s).map k) := by
    have h := N.hom.naturality k
    rw [hn, hn] at h
    exact h
  constructor
  · rw [← Category.assoc, nat, ← Category.assoc (F.map y), nat, Category.assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp, uniq ((map s).map r ≫ a) ((map s).map y ≫ a')]
  · exact (Functor.map_comp (map A) _ _).symm.trans
      ((congrArg (map A).map (uniq ((map h).map r ≫ b) ((map h).map y ≫ b'))).trans
        (Functor.map_comp (map A) _ _))

end HodgeAtoms.Stack
