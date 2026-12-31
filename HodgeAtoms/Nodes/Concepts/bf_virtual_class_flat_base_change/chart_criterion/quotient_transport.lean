module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel.atlas_section

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Transport the chart quotient to the conormal translation quotient.
The transport factors the given comparison functor and carries each atlas
point to a torsor admitting a section with the prescribed image. -/
theorem exists_chart_quotient_transport_section {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) {Q : StackOver U}
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor)
    (hq : Q = conormalTranslationQuotient d)
    (h : isConormalQuotientAtlasAlong d (conormalTranslationQuotient d)
      (hq ▸ atlas) (𝟙 (StackOver.toOver (conormalTranslationQuotient d))))
    {C : Type*} [Category* C] (G : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤ C) :
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    ∃ L : Q.X.toSchPseudofunctor.CoGrothendieck ⥤
        (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck,
      (hq ▸ G : Q.X.toSchPseudofunctor.CoGrothendieck ⥤ C) = L ⋙ G ∧
      ∀ (T : Over U) (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X),
        let z : Q.X.toSchPseudofunctor.CoGrothendieck :=
          ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩⟩
        let g := (conormalQuotientTotal d).obj (L.obj z)
        ∃ (j : g.base ≅ T) (σ : g.base ⟶ g.fiber.E),
          Functor.IsHomLift (Over.forget U) (𝟙 T.left) j.hom ∧
          σ ≫ g.fiber.π = 𝟙 g.base ∧ σ ≫ g.fiber.eps = j.hom ≫ x := by
  subst Q
  let _ := conormalTranslationGrpObjAdapter V
  let _ := conormalTranslationAction d
  refine ⟨𝟭 _, rfl, fun T x => ?_⟩
  exact h.exists_section T x

end HodgeAtoms.Stack
