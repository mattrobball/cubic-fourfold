module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end








set_option backward.isDefEq.respectTransparency false in
/-- Identify a represented point with its flat dual section by comparing
evaluation on every test over the point. -/
def isChartFlatDualPoint {Base U : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U)
    (N : QuasicoherentSheaf U) (V : Over q)
    (point : (normalSheafChartTests F q sameScheme).obj V ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let R := O.over q
    let realization := flatSlice_vectorModuleRealization F site q
    let toFlat : QuasicoherentSheaf U ⥤ SheafOfModules.{1} (ringCatSheaf R) :=
      sameScheme ▸ realization.choose_spec.choose
    let M := toFlat.obj N
    letI := TauCeti.SheafOfModules.monoidalClosed R
    (SheafOfModules.dual M).val.obj (op V) → Prop := by
  subst U
  intro O R realization toFlat M ξ
  let down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let U := (down.obj q).base.left
  let proj := Over.post down ⋙ Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (down.obj q).base
  let test := normalSheafChartTests F q (rfl : U = U)
  let ℓ := relativeSpecSymmetricAlgebraPullbackHomEquiv N (test.obj V) point
  let rings := realization.choose
  let modules := realization.choose_spec.choose_spec.2.choose
  exact ∀ (W : Over q) (f : W ⟶ V) (s : M.val.obj (op W)),
    let h : (proj.obj W).left ⟶ (test.obj V).left := (proj.map f).left
    let hw : h ≫ (test.obj V).hom = (proj.obj W).hom := by
      change (proj.map f).left ≫ ((proj.obj V).hom ≫ 𝟙 U) = (proj.obj W).hom
      rw [Category.comp_id, Over.w]
    let ℓW := (Scheme.Modules.pullbackCongr hw.symm).hom.app N.obj ≫
      (Scheme.Modules.pullbackComp h (test.obj V).hom).inv.app N.obj ≫
      (Scheme.Modules.pullback h).map ℓ ≫ (Scheme.Modules.pullbackObjUnitIso h).hom
    let m := (((modules.hom.app N).app (op W)) s).down
    let ξW := (SheafOfModules.dual M).val.map f.op ξ
    ((rings.hom.app (op W)) (evaluateSheafDualSection R M W s ξW)).down =
      ℓW.val.app (op ⊤) m

/-- A point of the relative symmetric spectrum represents a linear functional.
The chart identification sends that functional to a section of the internal dual
of the realized module, as tested by evaluation after every further flat base
change. -/
def isChartFlatDualPointIdentification {Base U : Scheme.{0}}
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
    (∀ V : Over q, ((normalSheafChartTests F q sameScheme).obj V ⟶
        ((relativeSpecSymmetricAlgebraAddGrp U).obj (op N)).X) →
      (SheafOfModules.dual M).val.obj (op V)) → Prop :=
  fun identify => ∀ V x, isChartFlatDualPoint F site q sameScheme N V x (identify V x)

end HodgeAtoms.Stack
