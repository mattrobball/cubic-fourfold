module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonObj

namespace HodgeAtoms

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

omit [IsAlgClosed K] in
open MonoidalCategory CartesianMonoidalCategory in
/-- A morphism into an acted-on object along which the action is trivial is fixed by
every translation. -/
theorem comp_translation_hom_of_fixed {W : Scheme} {w : W ⟶ 𝐒}
    [ModObj 𝐆 (Over.mk w)] {T : Over 𝐒} (e : T ⟶ Over.mk w)
    (he : (𝐆 ◁ e) ≫ ModObj.smul (M := 𝐆) (X := Over.mk w) = CartesianMonoidalCategory.snd 𝐆 T ≫ e)
    (g : 𝟙_ (Over 𝐒) ⟶ 𝐆) :
    e ≫ (TauCeti.translation (Over.mk w) g).hom = e := by
  rw [TauCeti.comp_translation_hom, Hom.smul_def]
  calc CartesianMonoidalCategory.lift (toUnit T ≫ g) e ≫ ModObj.smul (M := 𝐆) (X := Over.mk w)
      = CartesianMonoidalCategory.lift (toUnit T ≫ g) (𝟙 T) ≫ (𝐆 ◁ e) ≫
          ModObj.smul (M := 𝐆) (X := Over.mk w) := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    _ = e := by
        rw [he, CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]

end

end HodgeAtoms
