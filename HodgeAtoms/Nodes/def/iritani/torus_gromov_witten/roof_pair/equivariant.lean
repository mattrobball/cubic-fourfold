module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Equivariance for a change of group can be tested on complex points when
the source of the action is reduced and the target separated. -/
theorem equivariant_of_complex_points
    {G H : Grp (Over S)} {X Y : Over S} [ModObj G.X X] [ModObj H.X Y]
    [AlgebraicGeometry.IsReduced (G.X ⊗ X).left] [LocallyOfFiniteType (G.X ⊗ X).hom]
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom]
    (φ : G ⟶ H) (i : X ⟶ Y)
    (h : ∀ (g : 𝟙_ (Over S) ⟶ G.X) (x : ComplexPoint X),
      lift g x ≫ ModObj.smul (M := G.X) (X := X) ≫ i =
        lift (g ≫ φ.hom.hom) (x ≫ i) ≫ ModObj.smul (M := H.X) (X := Y)) :
    ModObj.smul (M := G.X) (X := X) ≫ i =
      (φ.hom.hom ⊗ₘ i) ≫ ModObj.smul (M := H.X) (X := Y) := by
  apply Stacks.Varieties.overHom_ext_of_points
  intro p
  have hp : lift (p ≫ fst _ _) (p ≫ snd _ _) = p := by
    rw [← comp_lift, lift_fst_snd]
    exact Category.comp_id p
  have ht : lift ((p ≫ fst _ _) ≫ φ.hom.hom) ((p ≫ snd _ _) ≫ i) =
      p ≫ (φ.hom.hom ⊗ₘ i) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have e := h (p ≫ fst _ _) (p ≫ snd _ _)
  rw [hp, ht, Category.assoc] at e
  exact e

end HodgeAtoms
