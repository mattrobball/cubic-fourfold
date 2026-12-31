module

public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

public section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false in
/-- The evaluation of a labelled equivariant map from a trivial action
to the discrete points of a scheme is fixed by every group label. -/
theorem bigJFixed_label_fixed {S : Scheme.{0}} (G : Grp (Over S))
    (Y : Over S) [ModObj G.X Y] (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (f : (trivialCoherentAction (yonedaGrp.obj G) F).action ⟶
      (schemeActionPoints G Y ⋙ discreteCat.{0,1}).toPseudofunctor')
    (U : Over S) (z : F.obj ⟨op U⟩) (g : U ⟶ G.X) :
    let J := (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
    let x : U ⟶ Y := ((f.app (J.obj ⟨op U⟩)).toFunctor.obj z).down.as
    g • x = x := by
  intro J x
  let u := J.obj ⟨op U⟩
  let φ : u ⟶ u := ⟨⟨𝟙 (op U), g⟩⟩
  have e := (f.naturality φ).inv.toNatTrans.app z
  have d := (f.app u).toFunctor.map ((F.mapId ⟨op U⟩).hom.toNatTrans.app z)
  have h : g • (𝟙 U ≫ x) = x := Discrete.eq_of_hom (e ≫ d)
  rwa [Category.id_comp] at h

end HodgeAtoms
