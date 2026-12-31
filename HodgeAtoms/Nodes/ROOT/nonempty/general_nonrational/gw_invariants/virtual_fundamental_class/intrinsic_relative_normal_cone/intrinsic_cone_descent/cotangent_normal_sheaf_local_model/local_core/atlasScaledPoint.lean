module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlas.elim.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators.projections.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling.api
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

theorem conormalAtlas_scaledPoint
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
    (v : conormalQuotientScalarModel d D) :
    letI := conormalTranslationGrpObjAdapter G
    letI := conormalTranslationAction d
    letI : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
    ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (x : Z.toSchPseudofunctor.obj ⟨op T⟩)
      (r : T ⟶ (Q.obj ⟨T,x⟩).fiber.E.left),
      r ≫ (Q.obj ⟨T,x⟩).fiber.π.left ≫ eqToHom x.2 = 𝟙 T →
      let y := (D.m T s).obj x
      let c := r ≫ (Q.obj ⟨T,x⟩).fiber.eps.left
      (r ≫ (v.unit ⟨T,x⟩ s).left) ≫ (Q.obj ⟨T,y⟩).fiber.π.left ≫ eqToHom y.2 = 𝟙 T ∧
      (r ≫ (v.unit ⟨T,x⟩ s).left) ≫ (Q.obj ⟨T,y⟩).fiber.eps.left =
        ((A.m T s).obj ⟨⟨c⟩⟩).down.as := by
  intro Q Z C T s x r hr y c
  let _ := conormalTranslationGrpObjAdapter G
  let _ := conormalTranslationAction d
  let _ : IsAffineHom ((relativeSpecSymmetricAlgebraAddGrp U).obj (op G)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj G))).prop
  let X : Z.toSchPseudofunctor.CoGrothendieck := ⟨T,x⟩
  let Y : Z.toSchPseudofunctor.CoGrothendieck := ⟨T,y⟩
  constructor
  · have h := congrArg CommaMorphism.left (v.overProjection X s)
    have h' : (v.unit X s).left ≫ (Q.obj Y).fiber.π.left ≫ eqToHom (congrArg Comma.left (v.overTest X s)) =
        (Q.obj X).fiber.π.left := by
      simpa only [Over.comp_left, Over.eqToHom_left] using h
    rw [Category.assoc]
    have hh := congrArg (fun f => r ≫ f ≫ eqToHom x.2) h'
    simp only [Category.assoc, eqToHom_trans] at hh
    exact hh.trans hr
  · let W := Over.mk (r ≫ (Q.obj X).fiber.E.hom)
    let j : W ⟶ (Q.obj X).fiber.E := Over.homMk r rfl
    have hs : ((j ≫ (Q.obj X).fiber.π).left ≫ eqToHom (v.testScheme X)).appTop s = s := by
      have hr' : (j ≫ (Q.obj X).fiber.π).left ≫ eqToHom (v.testScheme X) = 𝟙 T :=
        (Category.assoc _ _ _).trans hr
      rw [hr', Scheme.Hom.id_appTop]
      rfl
    have h := (v.equivariance X s W (conormalZeroPoint G W) j).1
    dsimp only at h
    rw [hs, ← conormalScalePoint_apply] at h
    have he := congrArg CommaMorphism.left h
    let t := j ≫ (Q.obj X).fiber.eps
    change (r ≫ (v.unit X s).left) ≫ (Q.obj Y).fiber.eps.left =
        ((A.m W.left s).obj ⟨⟨t.left⟩⟩).down.as
    rw [hc W s t, Category.assoc]
    exact he

end HodgeAtoms.Stack.CotangentLocal
