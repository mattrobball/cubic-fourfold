module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_fixed_component.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.CategoryTheory.Action.Concrete

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option linter.style.haveILetI false

/-- The inclusion of a torus-fixed component is equivariant for the trivial action on the
component: its continuous map on complex points carries trivial orbits to orbits fixed by the
ambient action. -/
theorem fixedComponent_point_equivariance
    (Y F : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ (i : F.over ⟶ Y.over), IsTorusFixedComponent Y F i →
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    ∀ (t : ℂˣ) (q : ComplexPoint F.over),
      Point.continuousMap i (t • q) = t • Point.continuousMap i q := by
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  intro i h
  letI : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  letI : ModObj (T).X F.over := ModObj.trivialAction (T).X F.over
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint F.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  have hi : IsModHom (T).X i := ((isTorusFixedComponent_iff Y F i).mp h).2.1
  intro t q
  have htq : t • q = q := by rfl
  have hq : (ClosedPointAction.pointsEquiv.symm t) • q = q := by
    rw [CategoryTheory.Hom.smul_def]
    exact CategoryTheory.CartesianMonoidalCategory.lift_snd _ _
  have hmap := CategoryTheory.IsModHom.map_smul (M := (T).X) i
    (ClosedPointAction.pointsEquiv.symm t) q
  rw [htq]
  change q ≫ i = (ClosedPointAction.pointsEquiv.symm t) • (q ≫ i)
  simpa [hq] using hmap

end HodgeAtoms
