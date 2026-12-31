module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.relativeSpecScalarAction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasMaterialize.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasMarks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartAtlasIdentity
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Lift simultaneous scaling to the marked atlas of the geometric quotient. -/
theorem exists_scaledAtlas
    (coneAction : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (coneAction.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (quotientAction : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (quotientScale : conormalQuotientScalarModel d quotientAction)
    (laws : quotientScalarUnitLaws ground d quotientScale) :
    let atlas := (conormalTranslationQuotient_chartAtlas d hG).choose ≫
      𝟙 (conormalTranslationQuotient d).X.toSchPseudofunctor
    ∃ (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
      (quotientAtlas : EquivariantMorphism coneAction quotientAction)
      (hAtlas : quotientAtlas.φ = atlas),
      atlasScalarSectionLaw ground d quotientAction quotientScale atlas atlasSection coneAction quotientAtlas hAtlas := by
  intro φ
  obtain ⟨σ,hπ,hε,hn⟩ := conormalAtlas_markFamily d hG
  obtain ⟨overX⟩ := (chartAtlasAlongIdentity d hG).overBase
  obtain ⟨E,e,hi⟩ := conormalAtlas_materialize ground d hG coneAction hc quotientAction
    quotientScale laws φ overX σ hπ hε hn
  obtain ⟨r,hr⟩ := atlasScalarSectionLaw_of_mark ground d coneAction hc quotientAction
    quotientScale φ E e σ hε hi
  exact ⟨r,E,e,hr⟩

end HodgeAtoms.Stack.CotangentLocal
