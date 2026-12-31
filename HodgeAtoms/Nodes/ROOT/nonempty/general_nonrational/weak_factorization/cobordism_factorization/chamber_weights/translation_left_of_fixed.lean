module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.comp_translation_hom_of_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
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
/-- A closed point in the image of a torus-fixed morphism is fixed by every unit. -/
theorem translation_left_of_fixed {W : Scheme} {w : W ⟶ 𝐒}
    [LocallyOfFiniteType w] [ModObj 𝐆 (Over.mk w)] {T : Over 𝐒} (e : T ⟶ Over.mk w)
    (he : (𝐆 ◁ e) ≫ ModObj.smul (M := 𝐆) (X := Over.mk w) = CartesianMonoidalCategory.snd 𝐆 T ≫ e)
    (u : Kˣ) (y : T.left) :
    (ClosedPointAction.translation w u).hom.left (e.left y) = e.left y := by
  have h : e ≫ (ClosedPointAction.translation w u).hom = e :=
    comp_translation_hom_of_fixed e he (ClosedPointAction.pointsEquiv.symm u)
  have h' := congrArg (fun k : T ⟶ Over.mk w => k.left y) h
  rw [Over.comp_left, Scheme.Hom.comp_apply] at h'
  exact h'

end

end HodgeAtoms
