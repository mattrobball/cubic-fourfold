module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasScaledPoint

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
theorem conormalAtlas_scaledLift
    (A : PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (hc : ∀ (T : Over U) (s : Γ(T.left, ⊤))
        (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      (A.m T.left s).obj ⟨⟨c.left⟩⟩ = ⟨⟨(conormalScalePoint M T s c).left⟩⟩)
    (D : PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (v : conormalQuotientScalarModel d D)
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
    (∀ x, σ x ≫ (Q.obj (F.obj x)).fiber.eps.left = x.fiber.down.as) →
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T⟩),
      ∃ f : (φ.app ⟨op T⟩).toFunctor.obj ((A.m T s).obj x) ⟶
          (D.m T s).obj ((φ.app ⟨op T⟩).toFunctor.obj x),
        σ ⟨T, (A.m T s).obj x⟩ ≫ (normalQuotientCarrierMap (Q.map
          ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map f))).left =
        σ ⟨T,x⟩ ≫ (v.unit (F.obj ⟨T,x⟩) s).left := by
  intro Q Z C F σ hπ hε T s x
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let _ : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  let L := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X
  haveI : Smooth L.hom := (conormalGroup_smooth G hG).1
  haveI : Q.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice L C)
  let z := F.obj ⟨T,x⟩
  obtain ⟨hp, he⟩ := conormalAtlas_scaledPoint ground d A hc D v T s z.fiber (σ ⟨T,x⟩) (hπ _)
  dsimp only at he
  have hh : σ ⟨T,x⟩ ≫ (Q.obj ⟨T,z.fiber⟩).fiber.eps.left = x.down.as := hε _
  rw [hh] at he
  exact conormalAtlasLift Q (fun w => w.fiber.2)
    (fun k => HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ k)
    _ _ _ _ (hπ ⟨T,(A.m T s).obj x⟩) hp ((hε _).trans he.symm)

end HodgeAtoms.Stack.CotangentLocal
