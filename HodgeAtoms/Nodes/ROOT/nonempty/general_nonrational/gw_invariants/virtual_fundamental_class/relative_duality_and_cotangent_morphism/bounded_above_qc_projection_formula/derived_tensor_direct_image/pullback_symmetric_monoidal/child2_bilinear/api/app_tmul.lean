module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- The pure-tensor pairing is the sheafification unit followed by the tensor identification. -/
@[blueprint "CategoryTheory.Sheaf.moduleTensorBilinearSheafMap_app_tmul"]
theorem moduleTensorBilinearSheafMap_app_tmul
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf K CommRingCat.{w})
    (M N : SheafOfModules.{w} (ringCatSheaf S))
    (U : Dᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (moduleTensorBilinearSheafMap S M N).hom.app U (m, n) =
      ((M.tensorUnderlyingIso N).inv.val.app U)
        (((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf S).obj)).unit.app
          (M.val ⊗ N.val)).app U (m ⊗ₜ[S.obj.obj U] n)) := by
  rfl

end CategoryTheory.Sheaf
