module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms.ClosedPointAction

/-- The coordinate of the rank-one torus point attached to a unit `u` is `u`. -/
@[blueprint "HodgeAtoms.ClosedPointAction.schemePointsMulEquiv_baseIso_pointsEquiv_symm"]
theorem schemePointsMulEquiv_baseIso_pointsEquiv_symm {R : Type} [CommRing R] (u : Rˣ) :
    TauCeti.SplitTorus.schemePointsMulEquiv (R := R) (A := R) (sigma := Fin 1)
      ((baseIso (R := R)).hom ≫ pointsEquiv.symm u) 0 = u := by
  have h : pointsEquiv (pointsEquiv.symm u) = u := MulEquiv.apply_symm_apply _ _
  generalize pointsEquiv.symm u = g at h ⊢
  rw [pointsEquiv, MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.funUnique_apply,
    TauCeti.SplitTorus.pointsMulEquiv_eq_freeAbelianCharEquiv] at h
  rw [TauCeti.SplitTorus.schemePointsMulEquiv_eq_freeAbelianCharEquiv,
    TauCeti.DiagonalizableGroup.schemePointsMulEquiv_eq_pointsMulEquiv_groupSchemePointsMulEquiv]
  exact h

/-- Translation by a unit is Tau Ceti's translation at the corresponding torus point. -/
theorem translation_eq {R : Type} [CommRing R] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of R))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))) (Over.mk v)]
    (u : Rˣ) :
    translation v u = TauCeti.translation (Over.mk v) (pointsEquiv.symm u) := by
  rw [translation]

/-- The orbit morphism of a closed point is Tau Ceti's orbit map at the
corresponding point of `V`. -/
theorem orbit_def {K : Type} [Field K] [IsAlgClosed K] {V : Scheme}
    (v : V ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType v]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]
    (x : closedPoints V) :
    orbit v x = TauCeti.orbitMap (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1)))
      ((closedPointEquiv v).symm x) := by
  rw [orbit]

end HodgeAtoms.ClosedPointAction
