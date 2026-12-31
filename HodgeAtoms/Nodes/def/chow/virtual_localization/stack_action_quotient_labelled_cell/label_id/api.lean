module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- For a quotient transformation `p₀.whiskerLeft j` arising from a slice morphism `j : F ⟶ Z`,
the trivial-action label isomorphism is the identity. -/
theorem trivialActionLabelIso_whiskerLeft_hom_eq_id
    {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (j : F ⟶ Z) (U : C) (g : P.obj (op U)) (y : F.obj ⟨op U⟩) :
    let p₀ := (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor
    (trivialActionLabelIso P F Z (p₀.whiskerLeft j) U g y).hom = 𝟙 _ := by
  intro p₀
  have hnat := j.naturality_id ⟨op U⟩
  have happ := congrArg (fun α => α.toNatTrans.app y) hnat
  have h1 : ((j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y) ≫
      ((Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y)) =
      (j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).hom.toNatTrans.app y) := by
    have happ' : ((j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y) ≫
        ((Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y)) =
        (j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).hom.toNatTrans.app y) ≫
          𝟙 _ ≫ 𝟙 _ := happ
    simpa only [Category.comp_id] using happ'
  have hinv : ((F.mapId ⟨op U⟩).inv.toNatTrans.app y) ≫
      ((F.mapId ⟨op U⟩).hom.toNatTrans.app y) = 𝟙 _ := by
    simp
  change ((j.app ⟨op U⟩).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app y)) ≫
      ((j.naturality (𝟙 ⟨op U⟩)).hom.toNatTrans.app y) ≫
      ((Z.mapId ⟨op U⟩).hom.toNatTrans.app ((j.app ⟨op U⟩).toFunctor.obj y)) = 𝟙 _
  rw [h1, ← CategoryTheory.Functor.map_comp, hinv, CategoryTheory.Functor.map_id]

end HodgeAtoms
