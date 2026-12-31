module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDualScalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardPointScalarPair.api

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartPointScalar {Base U : Scheme.{0}}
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
    ∀ (V : Over q) (x : (normalSheafChartTests F q sameScheme).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X)
      (r : (ringCatSheaf R).obj.obj (op V))
      (a : Γ(((normalSheafChartTests F q sameScheme).obj V).left, ⊤)),
      HEq (realization.choose.hom.app (op V) r).down a →
      identify V (CartesianMonoidalCategory.lift
        ((AffineSpace.homAsOverEquiv _).symm (fun _ => a)) x ≫
          relativeSpecSymmetricAlgebraSMul N) = r • identify V x := by
  subst U
  intro O R real flat M identify hi V x r a ha
  have hr := eq_of_heq ha
  subst a
  let rings := real.choose
  let test := normalSheafChartTests F q rfl
  let z := CartesianMonoidalCategory.lift
    ((AffineSpace.homAsOverEquiv (test.obj V)).symm
      (fun _ => (rings.hom.app (op V) r).down)) x ≫ relativeSpecSymmetricAlgebraSMul N
  refine dualSectionScalarExt (R := R) (M := M) (W := V) rings r
    (identify V z) (identify V x) ?_
  intro W g s
  apply ULift.ext
  exact chartPointScalarPair F site q N V x r (identify V z) (identify V x)
    (hi V z) (hi V x) W g s

end HodgeAtoms.Stack.CotangentLocal
