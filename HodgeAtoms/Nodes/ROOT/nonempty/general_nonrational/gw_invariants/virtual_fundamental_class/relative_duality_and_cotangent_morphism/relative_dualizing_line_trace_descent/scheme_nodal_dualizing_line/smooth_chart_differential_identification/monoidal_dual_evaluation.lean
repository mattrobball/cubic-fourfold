module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public section
open CategoryTheory
open scoped MonoidalCategory
namespace HodgeAtoms
@[blueprint "HodgeAtoms.functor_dual_eval_transport"]
theorem functor_dual_eval_transport {C D : Type*} [Category C] [Category D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalClosed C] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] (P V : C) (j : V ⟶ (ihom P).obj (𝟙_ C)) :
    F.obj P ◁ (F.map j ≫ (F.ihomComparison P).app (𝟙_ C) ≫
      (ihom (F.obj P)).map (Functor.OplaxMonoidal.η F)) ≫ (ihom.ev (F.obj P)).app (𝟙_ D) =
      Functor.LaxMonoidal.μ F P V ≫ F.map (P ◁ j ≫ (ihom.ev P).app (𝟙_ C)) ≫
        Functor.OplaxMonoidal.η F := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality,
    Functor.ihomComparison_ev_assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc]

end HodgeAtoms
