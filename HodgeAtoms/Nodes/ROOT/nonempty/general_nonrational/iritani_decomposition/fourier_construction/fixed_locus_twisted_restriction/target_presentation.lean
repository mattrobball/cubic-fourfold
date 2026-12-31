module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.scheme_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Use the exact chart map and cell of a transitivity lift as the target
cotangent presentation when both atlases are scheme identity atlases. -/
theorem bigJFixed_target_presentation
    {Y S : Scheme.{0}}
    (h : StackInGroupoids.Hom (schemeStack Y) (schemeStack S))
    (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor)
    (aY : SmoothAtlas (schemeStack Y).toSchPseudofunctor)
    (haS : aS = schemeStackSmoothAtlas S) (haY : aY = schemeStackSmoothAtlas Y)
    (k : aY.U ⟶ aS.U)
    (comm : ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aY.map ≫ h) :
    ∃ (r : (schemeStack aY.U).toSchPseudofunctor ⟶
        (twoFibreProductStack h aS.map).toSchPseudofunctor)
      (ex : r ≫ TauCeti.Stack.twoFiberProduct.fst h aS.map ≅ aY.map)
      (es : r ≫ TauCeti.Stack.twoFiberProduct.snd h aS.map ≅
        ofPresheafHom (yoneda.map k)),
      Bicategory.whiskerRightIso ex h ≪≫ comm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst h aS.map) h ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm h aS.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd h aS.map) aS.map).symm ≪≫
              Bicategory.whiskerRightIso es aS.map ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      IsRepresentableWith (HoldsViaSome @Surjective) r := by
    have hg : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (aS.map.app c).toFunctor.IsEquivalence := by
      subst aS
      rintro ⟨⟨T⟩⟩
      exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
        (schemeStackSmoothAtlas_map_isFiberwiseEquiv S) T
    have hv : IsRepresentableWith (HoldsViaSome @Etale) aY.map := by
      subst aY
      exact isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Etale) (fun _ => inferInstance) _
        (schemeStackSmoothAtlas_map_isFiberwiseEquiv Y)
    refine ⟨twoFibreProductLift h _ aY.map _ comm.symm,
      twoFibreProductLift_fstIso h _ aY.map _ comm.symm,
      twoFibreProductLift_sndIso h _ aY.map _ comm.symm, ?_, ?_, ?_⟩
    · apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack (C := aY.U) (T := S) _ _).elim _ _
    · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aY.map
        (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr hv
    · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence h aY.map
        (ofPresheafHom (yoneda.map k)) _ hg comm.symm).mpr aY.isSurjective

end HodgeAtoms
