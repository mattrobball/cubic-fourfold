module

public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.pullback_curry_comparison

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

/-- A strong monoidal functor preserves the dual section of a map to the unit
after identifying its source through the specified isomorphism. -/
theorem mapDualSection_of_iso {C D : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    [Category D] [MonoidalCategory D] [MonoidalClosed D]
    (F : C ⥤ D) [F.Monoidal] {A : C} {B : D} (b : A ⟶ 𝟙_ C) (c : B ⟶ 𝟙_ D)
    (i : F.obj A ⟶ B) [IsIso i]
    (h : i ≫ c = F.map b ≫ Functor.OplaxMonoidal.η F) :
    F.map (curry ((ρ_ A).hom ≫ b)) ≫ (F.ihomComparison A).app (𝟙_ C) ≫
      (pre (inv i)).app (F.obj (𝟙_ C)) ≫ (ihom B).map (Functor.OplaxMonoidal.η F) =
      Functor.OplaxMonoidal.η F ≫ curry ((ρ_ B).hom ≫ c) := by
  rw [← cancel_epi (Functor.LaxMonoidal.ε F), Functor.Monoidal.ε_η_assoc]
  rw [← NatTrans.naturality]
  have hh := congrArg (fun u => u ≫ (pre (inv i)).app (𝟙_ D))
    (curry_rightUnitor_map_ihomComparison F b)
  simp only [Category.assoc] at hh
  rw [hh, ← h, curry_rightUnitor_comp_pre_app, IsIso.inv_hom_id_assoc]

end HodgeAtoms.Stack
