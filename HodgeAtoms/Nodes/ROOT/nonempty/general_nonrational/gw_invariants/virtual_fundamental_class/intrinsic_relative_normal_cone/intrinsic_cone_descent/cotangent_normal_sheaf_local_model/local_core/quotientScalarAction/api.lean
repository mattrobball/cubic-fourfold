module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalScalarZero
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalQuotientUnitsNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Limits
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory
variable {U B : Scheme.{0}} (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (d : M ⟶ G) (hG : Scheme.Modules.isFiniteLocallyFree U G.obj)

set_option backward.isDefEq.respectTransparency false

theorem conormalAtlas_markZero
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
    (laws : quotientScalarUnitLaws ground d v)
    (φ : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∀ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) →
    ∃ w : ∀ b : (schemeStack U).toSchPseudofunctor.CoGrothendieck,
        b.base ⟶ (Q.obj ((Pseudofunctor.CoGrothendieck.map D.zeroSection).obj b)).fiber.E.left,
      ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
        let z := F.obj x
        σ x ≫ (v.unit z 0).left ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor z.base).map
            ((D.zeroIso z.base).hom.app z.fiber)))).left =
          w ((Pseudofunctor.CoGrothendieck.map (conormalTranslationQuotient d).toBase).obj z) := by
  intro Q Z C F σ hπ
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let _ : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  obtain ⟨t, ht⟩ := laws.2
  refine ⟨fun b => eqToHom ((Pseudofunctor.CoGrothendieck.map D.zeroSection).obj b).fiber.2.symm ≫
    (t b).left, ?_⟩
  intro x z
  obtain ⟨a, ha, hv⟩ := ht z
  have hm := congrArg CommaMorphism.left hv
  simp only [Over.comp_left] at hm
  have hx : σ x ≫ (Q.obj z).fiber.π.left = eqToHom z.fiber.2.symm := by
    apply (cancel_mono (eqToHom z.fiber.2)).mp
    rw [Category.assoc, eqToHom_trans, eqToHom_refl]
    exact hπ x
  erw [hm, ha, ← Category.assoc, hx, eqToHom_trans_assoc]

end HodgeAtoms.Stack.CotangentLocal
