module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.twist_chern_class.projective_twist_cube.analytification_tensor.scalar_extension_tensor_cube.scalar_extension_tensor_pair_and_single.general_sheaf_tensor_scalar_extension.presheaf_scalar_extension_tensor_comparison_isomorphism.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso_from_presheaf

public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

/-- On a single small ringed site (D, K), for any morphism of sheaves of commutative rings α
over the identity functor 𝟭 D whose module pushforward is a right adjoint, the oplax monoidal
tensor comparison δ M N of SheafOfModules.pullback α (mate of SheafOfModules.pushforwardLaxMonoidal α)
is an isomorphism for all sheaves of R'-modules M and N. -/
@[blueprint "sheaf_scalar_extension_oplax_tensor_iso"]
theorem sheafScalarExtensionOplaxTensorIsIso
    {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R' S : Sheaf K CommRingCat.{w})
    (α : ringCatSheaf R' ⟶
      ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj (ringCatSheaf S))
    [(SheafOfModules.pushforward.{w} α).IsRightAdjoint]
    (M N : SheafOfModules.{w} (ringCatSheaf R')) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N) := by
  let α0 : ringCatSheaf R' ⟶ ringCatSheaf S :=
    α ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).hom.app (ringCatSheaf S)
  let e := fullyFaithfulSheafCompose K CommRingCat.fullyFaithfulForget₂ToRingCat
  let α' : R' ⟶ S := e.preimage α0
  have hα : (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map α' = α0 := by
    simp [α']
  have hpre :
      let adj := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction
        (F := 𝟭 D) (R := S.obj) (S := R'.obj) α'.hom
      letI := adj.leftAdjointOplaxMonoidal
      IsIso (Functor.OplaxMonoidal.δ
        (PresheafOfModulesOfCommRing.pullback (F := 𝟭 D) (R := S.obj) (S := R'.obj)
          α'.hom) M.val N.val) := by
    simpa using (presheaf_scalar_extension_tensor_comparison_is_iso
      R'.obj S.obj α'.hom M.val N.val)
  have h : IsIso (((SheafOfModules.pullbackPushforwardAdjunction.{w} α).leftAdjointOplaxMonoidal).δ M N) := by
    exact sheafScalarExtensionOplaxTensorIsoFromPresheaf R' S α M N α' hα hpre
  exact h

end CategoryTheory.Sheaf
