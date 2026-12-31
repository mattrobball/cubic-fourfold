module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Restriction along the identity preserves the action as a module object. -/
theorem bigJFixed_scalar_id {D : Scheme.{0}} (G : Grp (Over D)) (X : Over D)
    [a : ModObj G.X X] : Mod.scalarRestriction (𝟙 G.X) X = a := by
  apply ModObj.ext
  rw [Mod.scalarRestriction_smul]
  simp [MonoidalLeftActionStruct.actionHomLeft]

/-- After restriction along any group homomorphism every test point of the fixed
component still maps to a fixed point. -/
theorem bigJFixed_scalar_fix {Y F : SmoothProjectiveComplexVariety}
    [ModObj (T₀).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] {i : F.over ⟶ Y.over}
    (hi : IsTorusFixedComponent Y F i) (G : Grp (Over S)) (ρ : G ⟶ T₀) :
    letI : ModObj G.X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ {V : Over S} (l : V ⟶ G.X) (x : V ⟶ F.over), l • (x ≫ i) = x ≫ i := by
  let _ : ModObj (T₀).X F.over := ModObj.trivialAction _ _
  have _ : IsModHom (T₀).X i := ((isTorusFixedComponent_iff Y F i).mp hi).2.1
  let _ : ModObj G.X Y.over := Mod.scalarRestriction ρ.hom.hom Y.over
  intro V l x
  have h : (l ≫ ρ.hom.hom) • x = x := by
    rw [CategoryTheory.Hom.smul_def]
    exact lift_snd _ _
  have hl : CartesianMonoidalCategory.lift l (x ≫ i) ≫
      MonoidalLeftActionStruct.actionHomLeft ρ.hom.hom Y.over =
      CartesianMonoidalCategory.lift (l ≫ ρ.hom.hom) (x ≫ i) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [MonoidalLeftActionStruct.actionHomLeft]
  calc
    _ = (l ≫ ρ.hom.hom) • (x ≫ i) := by
      rw [CategoryTheory.Hom.smul_def, CategoryTheory.Hom.smul_def,
        Mod.scalarRestriction_smul, ← Category.assoc, hl]
    _ = _ := by rw [← IsModHom.map_smul, h]

end HodgeAtoms.Stack
