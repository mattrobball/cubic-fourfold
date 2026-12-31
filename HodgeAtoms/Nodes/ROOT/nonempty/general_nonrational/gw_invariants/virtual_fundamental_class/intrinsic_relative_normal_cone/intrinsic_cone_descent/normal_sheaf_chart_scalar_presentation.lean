module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlasAlong

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The model's chart atlas and quotient action give a scalar presentation on the
translation quotient via the same conormal atlas equivalence. -/
@[blueprint "normal_sheaf_chart_scalar_presentation"]
structure CotangentNormalSheafCharts.HasScalarPresentation
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S}
    {pX : StackInGroupoids.Hom X (schemeStack Base)}
    (model : CotangentNormalSheafCharts p pX) (c : RelativeConeEmbeddingChart p) : Prop where
  presentation :
    let I : QuasicoherentSheaf c.U :=
      ⟨(@Scheme.Hom.conormal _ _ c.i
        (@IsImmersion.instOfIsClosedImmersion _ _ _ c.isClosedImmersion)).obj, model.conormalQC c⟩
    let d : I ⟶ model.cotangent c := ⟨model.differential c⟩
    let quotient := conormalTranslationQuotient d
    ∃ (φ : StackOver.Hom (model.quotient c) quotient)
      (action : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack c.U)
        quotient.X quotient.toBase (schemeStackMap (model.ground c)))
      (transport : HodgeAtoms.Cones.EquivariantMorphism (model.quotientAction c) action)
      (scale : conormalQuotientScalarModel d action)
      (atlasSection : ∀ (T : Over c.U)
        (x : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X),
        letI := conormalTranslationGrpObjAdapter (model.cotangent c)
        letI := conormalTranslationAction d
        let atlasT := ((model.atlas c ≫ φ.left).app ⟨op T.left⟩).toFunctor.obj ⟨⟨x.left⟩⟩
        T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
      (α : Bicategory.Equivalence quotient.X.toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{1, 0} model.projection c.toSource))
      (hG : Scheme.Modules.isFiniteLocallyFree c.U (model.cotangent c).obj),
      isConormalQuotientAtlasAlong d (model.quotient c) (model.atlas c) φ ∧
      transport.φ = φ.left ∧
      Nonempty ((show (model.quotient c).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} model.projection c.toSource from
          φ.left ≫ α.hom) ≅ (model.equivalence c).hom) ∧
      normalChartScalarPresentation (X := X) (N := model.normal) model.projection
        c.toSource (model.ground c) hG d action scale (model.atlas c ≫ φ.left)
        atlasSection α

end HodgeAtoms.Stack
