module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An equivariant morphism sends a scaled point to a scaling of the image point. -/
private theorem equivariant_obj_scaled {U B : Scheme.{0}} {C Q : StackInGroupoids.{0}}
    {πC : StackInGroupoids.Hom C (schemeStack U)} {πQ : StackInGroupoids.Hom Q (schemeStack U)}
    {e : StackInGroupoids.Hom (schemeStack U) (schemeStack B)}
    {A : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) C πC e}
    {A' : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) Q πQ e}
    (E : HodgeAtoms.Cones.EquivariantMorphism A A') (T : Scheme.{0}) (s : Γ(T, ⊤))
    {x y : C.toSchPseudofunctor.obj ⟨op T⟩} (h : (A.m T s).obj x = y) :
    Nonempty ((A'.m T s).obj ((E.φ.app ⟨op T⟩).toFunctor.obj x) ≅
      (E.φ.app ⟨op T⟩).toFunctor.obj y) :=
  h ▸ ⟨((E.actMod T s).app x).symm⟩

/-- A scalar presentation scales atlas points. -/
theorem normalChartScalarPresentation_atlas_scaled {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (d : M ⟶ G)
    (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (quotientScale : conormalQuotientScalarModel d quotientAction)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
    (α : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source))
    (h : normalChartScalarPresentation π source ground hG d quotientAction quotientScale atlas atlasSection α) :
    ∀ (T : Over U) (s : Γ(T.left, ⊤)) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      ∃ scaled : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
        relativeSpecSymmetricAlgebraPullbackHomEquiv M T scaled =
            relativeSpecSymmetricAlgebraPullbackHomEquiv M T c ≫
              Scheme.Modules.globalSectionsSmul _ s ∧
          Nonempty ((quotientAction.m T.left s).obj
              ((atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩) ≅
            (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨scaled.left⟩⟩) := by
  obtain ⟨coneAction, tangentAction, quotientAtlas, hAtlas, hscale, -⟩ := h
  intro T s c
  obtain ⟨scaled, hScaled, hpt, -⟩ := hscale T s c
  refine ⟨scaled, hpt, ?_⟩
  subst hAtlas
  exact equivariant_obj_scaled quotientAtlas T.left s hScaled

end HodgeAtoms.Stack
