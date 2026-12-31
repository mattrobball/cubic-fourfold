module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasFamily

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

include hG in
theorem conormalAtlas_markFamily :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    let φ := (conormalTranslationQuotient_chartAtlas d hG).choose ≫ 𝟙 Z.toSchPseudofunctor
    let F := Pseudofunctor.CoGrothendieck.map φ
    ∃ σ : ∀ x : (schemeStack C.left).toSchPseudofunctor.CoGrothendieck,
      x.base ⟶ (Q.obj (F.obj x)).fiber.E.left,
      (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.π.left ≫ eqToHom (F.obj x).fiber.2 = 𝟙 x.base) ∧
      (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.eps.left = x.fiber.down.as) ∧
      ∀ {x y} (k : x ⟶ y), σ x ≫ (normalQuotientCarrierMap (Q.map (F.map k))).left = k.base ≫ σ y := by
  intro Q Z C φ F
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let _ : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  let b := conormalTranslationQuotient_chartAtlas d hG
  let r := b.choose_spec.choose C (𝟙 C)
  have hr := b.choose_spec.choose_spec.2.2.2.2 C (𝟙 C)
  exact quotientSlice_atlasFamily (C := C) (F ⋙ Q) (fun x => (F.obj x).fiber.2)
    (fun k => HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ (F.map k))
    r.left hr.1 hr.2

end HodgeAtoms.Stack.CotangentLocal
