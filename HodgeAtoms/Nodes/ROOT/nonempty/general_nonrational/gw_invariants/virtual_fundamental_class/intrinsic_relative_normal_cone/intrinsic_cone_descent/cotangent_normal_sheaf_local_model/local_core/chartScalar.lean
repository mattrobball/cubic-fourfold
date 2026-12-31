module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_realization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.chosen_scalar

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The chosen ring identifications for two nested slices read a scalar
on the same underlying test scheme in the same way. -/
theorem flatSliceChartScalar
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{1} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{0,1,1}
    let _down := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
    let r := flatSlice_vectorModuleRealization F site U
    let r' := flatSlice_vectorModuleRealization F site U'
    ∀ (B : Over U') (a : (ringCatSheaf (T.over U')).obj.obj (op B)),
      (r'.choose.hom.app (op B) a).down =
        (r.choose.hom.app (op ((Over.map g).obj B)) a).down := by
  intro T down r r' B a
  have hΓ : T.obj.obj (op B.left) =
        CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op (down.obj B.left).base.left))) :=
      congrArg (fun R : CommRingCat.{0} => CommRingCat.of (ULift.{1} R))
        (congrFun (congrArg Functor.obj site.carrierSheaf_eq) (op (down.obj B.left)))
  let a' : T.obj.obj (op B.left) := a
  exact (flatSlice_chosen_ringIso_value F site U' B _ hΓ a' rfl).trans
      (flatSlice_chosen_ringIso_value F site U ((Over.map g).obj B) _ hΓ a' rfl).symm

end HodgeAtoms.Stack
