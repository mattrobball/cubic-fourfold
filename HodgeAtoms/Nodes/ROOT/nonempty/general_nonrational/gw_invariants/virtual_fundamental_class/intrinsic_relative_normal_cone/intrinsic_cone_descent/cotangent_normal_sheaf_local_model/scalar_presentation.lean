module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.q

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Scalar pushforward followed by the inverse equivariance comparison preserves
the marked section at the scaled point. -/
def atlasScalarSectionLaw {U B : Scheme.{0}}
    (ground : U ⟶ B) {M G : QuasicoherentSheaf U} (d : M ⟶ G)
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
    (coneAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom) (schemeStackMap ground))
    (quotientAtlas : HodgeAtoms.Cones.EquivariantMorphism coneAction quotientAction)
    (hAtlas : quotientAtlas.φ = atlas) : Prop :=
  let spec := relativeSpecSymmetricAlgebraAddGrp U
  let tangent := (spec.obj (op G)).X
  let cone := (spec.obj (op M)).X
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  letI : IsAffineHom tangent.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  (∀ (T : Over U) (s : Γ(T.left, ⊤)) (c : T ⟶ cone),
    let point : (schemeStack cone.left).toSchPseudofunctor.obj ⟨op T.left⟩ :=
      ⟨⟨c.left⟩⟩
    ∃ (scaled : T ⟶ cone) (hScaled : (coneAction.m T.left s).obj point = ⟨⟨scaled.left⟩⟩),
      relativeSpecSymmetricAlgebraPullbackHomEquiv M T scaled =
        relativeSpecSymmetricAlgebraPullbackHomEquiv M T c ≫
          Scheme.Modules.globalSectionsSmul _ s ∧
      (let z : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck :=
         ⟨T.left, (atlas.app ⟨op T.left⟩).toFunctor.obj point⟩
       let cell := (quotientAtlas.actMod T.left s).inv.app point
       let incl := Pseudofunctor.CoGrothendieck.ι
         (conormalTranslationQuotient d).X.toSchPseudofunctor T.left
       let moveSrc : (quotientAction.m T.left s).obj ((atlas.app ⟨op T.left⟩).toFunctor.obj point) ⟶
           (quotientAction.m T.left s).obj ((quotientAtlas.φ.app ⟨op T.left⟩).toFunctor.obj point) :=
         eqToHom (by rw [hAtlas])
       let moveTgt : (quotientAtlas.φ.app ⟨op T.left⟩).toFunctor.obj ((coneAction.m T.left s).obj point) ⟶
           (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨scaled.left⟩⟩ :=
         eqToHom (by rw [hAtlas, hScaled])
       (atlasSection T c).left ≫ (quotientScale.unit z s).left ≫
           (normalQuotientCarrierMap ((conormalQuotientTotal d).map
             (incl.map (moveSrc ≫ cell ≫ moveTgt)))).left =
         (atlasSection T scaled).left))

set_option backward.isDefEq.respectTransparency false in
/-- The translation quotient chart has a scalar-equivariant conormal atlas whose
scaling agrees on trivial torsors with the simultaneous scalar pushforward, and
the composite atlas is representable, smooth and surjective. -/
def normalChartScalarPresentation {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source)) : Prop :=
  let spec := relativeSpecSymmetricAlgebraAddGrp U
  let tangent := (spec.obj (op G)).X
  let cone := (spec.obj (op M)).X
  let δ := (spec.map d.op).hom.hom
  letI := conormalTranslationGrpObjAdapter G
  letI := conormalTranslationAction d
  letI : IsAffineHom tangent.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  ∃ (coneAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (schemeStack cone.left)
      (schemeStackMap cone.hom) (schemeStackMap ground))
    (tangentAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (schemeStack tangent.left)
      (schemeStackMap tangent.hom) (schemeStackMap ground))
    (quotientAtlas : HodgeAtoms.Cones.EquivariantMorphism coneAction quotientAction)
    (hAtlas : quotientAtlas.φ = atlas),
    atlasScalarSectionLaw ground d quotientAction quotientScale atlas atlasSection coneAction quotientAtlas hAtlas ∧
    (∀ (T : Over U) (s : Γ(T.left, ⊤)) (v : T ⟶ tangent),
      let point : (schemeStack tangent.left).toSchPseudofunctor.obj ⟨op T.left⟩ :=
        ⟨⟨v.left⟩⟩
      ∃ scaled : T ⟶ tangent,
        (tangentAction.m T.left s).obj point = ⟨⟨scaled.left⟩⟩ ∧
        relativeSpecSymmetricAlgebraPullbackHomEquiv G T scaled =
          relativeSpecSymmetricAlgebraPullbackHomEquiv G T v ≫
            Scheme.Modules.globalSectionsSmul _ s) ∧
    (∀ (T : Over U) (s : Γ(T.left, ⊤)) (v : T ⟶ tangent),
      let point : (schemeStack tangent.left).toSchPseudofunctor.obj ⟨op T.left⟩ :=
        ⟨⟨v.left⟩⟩
      let scaledTangent := (tangentAction.m T.left s).obj point
      let scaledCone := (coneAction.m T.left s).obj
        (show (schemeStack cone.left).toSchPseudofunctor.obj ⟨op T.left⟩ from
          ⟨⟨(v ≫ δ).left⟩⟩)
      ((schemeStackMap δ.left).app ⟨op T.left⟩).toFunctor.obj scaledTangent =
        scaledCone) ∧
    IsRepresentableWith (HoldsViaSome @Smooth) (atlas ≫ α.hom) ∧
    IsRepresentableWith (HoldsViaSome @Surjective) (atlas ≫ α.hom)

end HodgeAtoms.Stack
