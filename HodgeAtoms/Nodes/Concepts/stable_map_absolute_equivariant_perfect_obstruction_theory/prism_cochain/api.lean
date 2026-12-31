module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import TauCeti.AlgebraicTopology.DoldKan.SimplicialHomotopy

public section
open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u v w z
set_option backward.isDefEq.respectTransparency false

/-- Passage to derived sheafified cochains identifies maps related by a
chain of simplicial homotopies before applying the coefficient functor. -/
theorem towerCochainFunctor_homotopy {E : Type u} [SmallCategory E]
    {J : GrothendieckTopology E} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) [HasDerivedCategory.{z} (SheafOfModules.{u} (ringCatSheaf R))]
    {C : Type w} [Category.{v} C] (D : C ⥤ PresheafOfModulesOfCommRing.{u} R.obj)
    {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (h : Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g) :
    DerivedCategory.Q.map ((towerCochainFunctor R).map (Functor.whiskerRight f D)) =
      DerivedCategory.Q.map ((towerCochainFunctor R).map (Functor.whiskerRight g D)) := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ h k => exact h.trans k
  | rel f g h =>
    obtain ⟨e⟩ := h
    let F := PresheafOfModules.sheafification.{u} (𝟙 (ringCatSheaf R).obj)
    let p := ((e.whiskerRight D).whiskerRight F).toChainHomotopy
    exact DerivedCategory.Q_map_eq_of_homotopy _ (p.extend ComplexShape.embeddingDownNat)

end HodgeAtoms.Stack
