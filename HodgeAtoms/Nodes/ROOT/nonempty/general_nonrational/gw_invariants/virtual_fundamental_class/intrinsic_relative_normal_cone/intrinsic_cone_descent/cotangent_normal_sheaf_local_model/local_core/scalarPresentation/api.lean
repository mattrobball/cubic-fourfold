module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.relativeSpecScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scaledAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false in
theorem scaledTangent_map_d
    (C : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (V : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (C.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (hv : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (v : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X),
      (V.m T.left s).obj ⟨⟨v.left⟩⟩ = ⟨⟨(conormalScalePoint G T s v).left⟩⟩)
    (T : Over U) (s : Γ(T.left, ⊤))
    (v : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X) :
    let δ := ((relativeSpecSymmetricAlgebraAddGrp U).map d.op).hom.hom
    ((schemeStackMap δ.left).app ⟨op T.left⟩).toFunctor.obj ((V.m T.left s).obj ⟨⟨v.left⟩⟩) =
      (C.m T.left s).obj ⟨⟨(v ≫ δ).left⟩⟩ := by
  intro δ
  rw [hv T s v, hc T s (v ≫ δ)]
  exact ULift.ext (Discrete.ext (congrArg CommaMorphism.left
    (conormalScalePoint_map_d d T s v).symm))

set_option backward.isDefEq.respectTransparency false in
theorem normalChartScalarPresentation_intro {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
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
    (coneAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom) (schemeStackMap ground))
    (quotientAtlas : HodgeAtoms.Cones.EquivariantMorphism coneAction quotientAction)
    (hAtlas : quotientAtlas.φ = atlas)
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (coneAction.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (hs : atlasScalarSectionLaw ground d quotientAction quotientScale atlas atlasSection coneAction quotientAtlas hAtlas)
    (hsm : IsRepresentableWith (HoldsViaSome @Smooth) atlas)
    (hsur : IsRepresentableWith (HoldsViaSome @Surjective) atlas) :
    normalChartScalarPresentation (X := X) (N := N) π source ground hG d
      quotientAction quotientScale atlas atlasSection α := by
  obtain ⟨V, hv⟩ := exists_relativeSpecScalarAction ground G
  unfold normalChartScalarPresentation
  refine ⟨coneAction, V, quotientAtlas, hAtlas, ?_,
    fun T s v => ⟨conormalScalePoint G T s v, hv T s v,
      conormalScalePoint_pullbackHomEquiv G T s v⟩,
    scaledTangent_map_d ground d coneAction V hc hv,
    (isRepresentableWith_vcomp_equivalence_hom_iff _ α atlas).mp hsm,
    (isRepresentableWith_vcomp_equivalence_hom_iff _ α atlas).mp hsur⟩
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- The equivariant atlas and linear actions give the scalar presentation along any
equivalence of the chart restriction with the translation quotient. -/
theorem quotientScalarPresentation {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (α : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source)) :
    let atlas := (conormalTranslationQuotient_chartAtlas d hG).choose ≫
      𝟙 (conormalTranslationQuotient d).X.toSchPseudofunctor
    ∃ (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E),
      normalChartScalarPresentation (X := X) (N := N) π source ground hG d
        (quotientScalarAction ground d hG) (quotientScalarModel ground d hG)
        atlas atlasSection α := by
  obtain ⟨C, hc⟩ := exists_relativeSpecScalarAction ground M
  have h := exists_scaledAtlas ground d hG C hc
    (quotientScalarAction ground d hG) (quotientScalarModel ground d hG)
    (quotientScalarModel_laws ground d hG)
  refine h.elim fun σ h1 => h1.elim fun e h2 => h2.elim fun he hσ => ?_
  refine ⟨σ, normalChartScalarPresentation_intro (X := X) (N := N) π source ground hG d
    (quotientScalarAction ground d hG) (quotientScalarModel ground d hG)
    ((conormalTranslationQuotient_chartAtlas d hG).choose ≫ 𝟙 _) σ α C e he hc hσ ?_ ?_⟩
  · exact isRepresentableWith_of_iso (Bicategory.rightUnitor _).symm
      (conormalTranslationQuotient_chartAtlas d hG).choose_spec.choose_spec.2.2.1
  · exact isRepresentableWith_of_iso (Bicategory.rightUnitor _).symm
      (conormalTranslationQuotient_chartAtlas d hG).choose_spec.choose_spec.2.2.2.1

end HodgeAtoms.Stack.CotangentLocal
