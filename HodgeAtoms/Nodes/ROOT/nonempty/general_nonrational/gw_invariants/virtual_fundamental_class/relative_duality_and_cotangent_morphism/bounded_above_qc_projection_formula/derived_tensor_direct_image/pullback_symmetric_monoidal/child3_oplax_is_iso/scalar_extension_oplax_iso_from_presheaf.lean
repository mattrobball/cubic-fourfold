module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.presheaf_delta_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf.sheaf_delta_formula

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- Assume `SheafOfModules.pushforward α` is a right adjoint. The oplax structures on the
presheaf and sheaf scalar-extension pullbacks are the mates of their pushforward lax monoidal
structures under the pullback-pushforward adjunctions. Under these hypotheses, an isomorphism of
the presheaf oplax tensor map implies an isomorphism of the sheaf oplax tensor map. -/
@[blueprint "sheaf_scalar_extension_oplax_tensor_iso_from_presheaf"]
theorem sheafScalarExtensionOplaxTensorIsoFromPresheaf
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
    (hpre :
      let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
        (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
      letI := adj.leftAdjointOplaxMonoidal
      IsIso (Functor.OplaxMonoidal.δ
        (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
          α'.hom) M.val N.val)) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N) := by
  have hδ := sheafScalarExtensionPresheafDeltaTransport R' S M N α' hpre
  exact sheafScalarExtensionSheafDeltaFormula R' S α M N α' hα hδ

end CategoryTheory.Sheaf
