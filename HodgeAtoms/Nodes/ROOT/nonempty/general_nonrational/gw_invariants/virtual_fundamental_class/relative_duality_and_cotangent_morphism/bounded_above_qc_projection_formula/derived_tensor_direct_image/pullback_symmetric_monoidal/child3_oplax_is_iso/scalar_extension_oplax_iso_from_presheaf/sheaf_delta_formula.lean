module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.sheaf_composite_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.sheaf_pullback_from_composite

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- The sheafified presheaf tensor comparison controls the sheaf tensor comparison
under the canonical comparison of the underlying ring sheaves. -/
@[blueprint "sheaf_scalar_extension_sheaf_delta_formula"]
theorem sheafScalarExtensionSheafDeltaFormula
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} α).IsRightAdjoint]
    (M N : SheafOfModules.{w} (ringCatSheaf R'))
    (α' : R' ⟶ S)
    (hα : (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α' =
      α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).hom.app (ringCatSheaf S))
    (hδ :
      let aS := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf S).obj)
      let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
        (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
      letI := adj.leftAdjointOplaxMonoidal
      IsIso (aS.map
        (Functor.OplaxMonoidal.δ
          (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
            α'.hom) M.val N.val))) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N) := by
  have hF1 := sheafCompositeTransfer R' S α M N α' hα hδ
  exact sheafPullbackFromComposite R' S α M N hF1

end CategoryTheory.Sheaf
