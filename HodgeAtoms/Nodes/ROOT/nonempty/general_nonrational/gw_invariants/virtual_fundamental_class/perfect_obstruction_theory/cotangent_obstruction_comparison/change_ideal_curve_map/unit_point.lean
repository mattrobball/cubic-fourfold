module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Evaluation of the canonical unit comparison at a scheme point. -/
theorem schemeIdentityUnitorAtPoint {T : Scheme.{u}} {X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom (schemeStack T) X)
    (s : StackInGroupoids.Hom (schemeStack T) (schemeStack T))
    (hs : s = Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
    {V : Scheme.{u}} (x : (schemeStack T).toSchPseudofunctor.obj ⟨op V⟩)
    (hx : (s.app ⟨op V⟩).toFunctor.obj x = x) :
    let α : Cell(schemeStack T, X; s.vcomp g, g) := eqToIso (congrArg (fun k => k.vcomp g) hs) ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op V⟩)).app x).hom =
      ((g.app ⟨op V⟩).toFunctor.mapIso (eqToIso hx)).hom := by
  intro α
  subst s
  simp only [α, Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  let G := (g.app ⟨op V⟩).toFunctor
  change 𝟙 (G.obj x) ≫ 𝟙 (G.obj x) = G.map (𝟙 x)
  exact (Category.id_comp _).trans (G.map_id x).symm

end HodgeAtoms.Stack
