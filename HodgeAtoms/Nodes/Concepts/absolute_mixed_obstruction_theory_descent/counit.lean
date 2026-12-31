module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.torsor_adjunction

public section

open CategoryTheory AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The universal map from the trivial torsor on the total scheme of a
torsor is over its projection and sends the unit to the tautological point.
Every map out of a trivial torsor factors uniquely through it. -/
theorem trivialTorsorUniversalMap {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] :
    let L := trivialTorsorFunctor G
    let R := torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    let B := Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))
    let e : L ⋙ B ≅ 𝟭 _ := eqToIso (trivialTorsorFunctor_forget G)
    ∃ ε : R ⋙ L ⟶ 𝟭 _,
      (∀ y, B.map (ε.app y) = e.hom.app (R.obj y) ≫ y.fiber.π) ∧
      (∀ y, (trivialTorsorPointedFamily G).sec (R.obj y) ≫ R.map (ε.app y) =
        e.hom.app (R.obj y)) ∧
      ∀ U y (f : L.obj U ⟶ y), ∃! g : U ⟶ R.obj y, L.map g ≫ ε.app y = f := by
  intro L R B e
  obtain ⟨a, ha⟩ := trivialTorsorAdjunction G
  let s := trivialTorsorPointedFamily G
  have he (y) : s.sec (R.obj y) ≫ R.map (a.counit.app y) = e.hom.app (R.obj y) := by
    apply (cancel_epi (e.inv.app (R.obj y))).1
    rw [Iso.inv_hom_id_app]
    refine (ha (R.obj y) y (a.counit.app y)).symm.trans ?_
    exact (a.homEquiv_apply _ _ _).trans (a.right_triangle_components y)
  refine ⟨a.counit, ?_, he, ?_⟩
  · intro y
    have h := congrArg (· ≫ y.fiber.π) (he y)
    have hp : R.map (a.counit.app y) ≫ y.fiber.π =
        (L.obj (R.obj y)).fiber.π ≫ B.map (a.counit.app y) :=
      (torsorTotalProjection G).naturality (a.counit.app y)
    rw [Category.assoc, hp, ← Category.assoc, s.sec_π, Category.id_comp] at h
    exact h
  · intro U y f
    refine ⟨a.homEquiv U y f, ?_, ?_⟩
    · exact (a.homEquiv_symm_apply U y _).symm.trans ((a.homEquiv U y).symm_apply_apply f)
    · intro g hg
      apply (a.homEquiv U y).symm.injective
      exact (a.homEquiv_symm_apply U y g).trans (hg.trans ((a.homEquiv U y).symm_apply_apply f).symm)

end HodgeAtoms.Stack
