module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointScalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartPointSliceScalar {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U) (N : QuasicoherentSheaf U) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let R := O.over q
    let realization := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ realization.choose_spec.choose
    let M := toFlat.obj N
    letI := TauCeti.SheafOfModules.monoidalClosed R
    ∀ (identify : ∀ V : Over q, ((normalSheafChartTests F q sameScheme).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) →
      (SheafOfModules.dual M).val.obj (op V)),
    isChartFlatDualPointIdentification F site q sameScheme N identify →
    let test := normalSheafChartTests F q sameScheme
    ∀ (V : Over q) (W : Over V)
      (x : test.obj W.left ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
      (r : (ringCatSheaf R).obj.obj (op V)) (a : Γ((test.obj V).left, ⊤))
      (b : Γ((test.obj W.left).left, ⊤)),
      HEq (realization.choose.hom.app (op V) r).down a →
      (test.map W.hom).left.appTop a = b →
      identify W.left (CartesianMonoidalCategory.lift
        ((AffineSpace.homAsOverEquiv _).symm (fun _ => b)) x ≫
          relativeSpecSymmetricAlgebraSMul N) =
        (_root_.SheafOfModules.sliceSMul.{1,1,1} (O := ringCatSheaf R) (SheafOfModules.dual.{1} (R := R) M) V r).hom.app (op W)
          (identify W.left x) := by
  subst U
  intro O R real flat M identify hi test V W x r a b ha hb
  subst b
  have hr := eq_of_heq ha
  subst a
  refine chartPointScalar F site q rfl N identify hi W.left x
    ((ringCatSheaf R).obj.map W.hom.op r) _ ?_
  have he := congrArg (fun k => k r) (real.choose.hom.naturality W.hom.op)
  exact heq_of_eq (congrArg ULift.down he)

end HodgeAtoms.Stack.CotangentLocal
