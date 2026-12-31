module

import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech_public.smoothAtlasSplitPair.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.power_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.def.stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift_public.IsSmoothAtlasLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.smooth_cancel
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- A smooth map of source atlases over a representable étale map of stacks
induces a smooth map on each represented Čech level. -/
theorem coneSpecialization_cechLevelSmooth {B S : StackInGroupoids.{u}}
    (h : StackInGroupoids.Hom B S) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : HodgeAtoms.Stack.ofPresheafHom (yoneda.map k) ≫ aS.map ≅ aB.map ≫ h)
    [Smooth k] (htale : IsRepresentableWith (HoldsViaSome @Etale) h)
    (n : SemiSimplexCategoryᵒᵖ) :
    smoothSpaceHom ((smoothAtlasCechMap h hB hS aS aB k comm).app n) := by
  let j := ofPresheafHom (yoneda.map k)
  let r₀ := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} h aS.map aB.map j comm.symm
  let eB := TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} h aS.map aB.map j comm.symm
  let eS := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u+1,u} h aS.map aB.map j comm.symm
  have he : smoothAtlasLiftCell h aS aB k r₀ eB eS = comm := by
    suffices hc : (smoothAtlasLiftCell h aS aB k r₀ eB eS).symm = comm.symm from
      congrArg Iso.symm hc
    apply Iso.ext
    ext W v
    erw [Iso.symm_hom, smoothAtlasLiftCell_inv_app]
    change (h.app W).toFunctor.map (𝟙 _) ≫ (comm.inv.as.app W).toNatTrans.app v ≫
      (aS.map.app W).toFunctor.map (𝟙 _) = _
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    rfl
  let s := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} h aS.map
  have hst : IsRepresentableWith (HoldsViaSome @Etale) s := by
    let sw := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} h aS.map
    have hp := isRepresentableEtale_twoFiberProduct_fst htale aS.isSmooth.1 aS.map
    exact isRepresentableWith_of_iso (TauCeti.Stack.twoFiberProduct.swapCompFst.{u+1,u} h aS.map)
      (hp.comp_equivalence sw.equivalenceOfIsEquivalence)
  have hj : IsRepresentableWith (HoldsViaSome @Smooth) j := schemeMap_isRepresentableWith k (inferInstance : Smooth k)
  have hr := coneSpecialization_smoothCancel r₀ s hst (isRepresentableWith_of_iso eS.symm hj)
  have hs : IsRepresentableWith (HoldsViaSome @Smooth) h := by
    refine ⟨htale.1, htale.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := htale.2.2 T t
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  obtain ⟨q,hq,⟨eq⟩⟩ := smoothAtlasCechMap_exists_smooth_factor_of_comparison h hB hS aS aB k comm
    ⟨r₀,eB,eS,he,hr⟩ n
  let I := Fin (n.unop.len + 1)
  let r := (relativeCechAlgebraicSpaceModels hS (𝟙 S.toSchPseudofunctor)
    (stackIdentity_isRepresentable S) aS n).1.2
  let t := relativeCechPowerHom I aS.map
  let d := relativeCechPowerDiagonal I S.toSchPseudofunctor
  let g := 𝟙 S.toSchPseudofunctor ≫ d
  let f := h ≫ d
  have ht := ((isRepresentableWith_iff _).mp
    (relativeCechPowerHom_smooth aS.map aS.isSmooth (I := I))).1
  let e : f ≅ h ≫ g := (Bicategory.whiskerLeftIso h (Bicategory.leftUnitor d)).symm
  let a := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} f t
  let b := TauCeti.Stack.twoFiberProduct.swap.{u+1,u} t g
  let m := TauCeti.Stack.twoFiberProduct.lift.{u+1,u} t g
    (TauCeti.Stack.twoFiberProduct.fst.{u+1,u} t f)
    (TauCeti.Stack.twoFiberProduct.snd.{u+1,u} t f ≫ h)
    (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u+1,u} t h e)
  have ha : IsRepresentableWith (HoldsViaSome @Smooth) a :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (twoFibreProduct_isGroupoid f t B.isGroupoid ht)
      (twoFibreProduct_isGroupoid t f ht B.isGroupoid) a
      (fun w => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ ⟨w⟩) _ (fun _ => inferInstance)
  have hb : IsRepresentableWith (HoldsViaSome @Smooth) b :=
    isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (twoFibreProduct_isGroupoid t g ht S.isGroupoid)
      (twoFibreProduct_isGroupoid g t S.isGroupoid ht) b
      (fun w => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ ⟨w⟩) _ (fun _ => inferInstance)
  have hm : IsRepresentableWith (HoldsViaSome @Smooth) m :=
    twoFiberProduct_rightMap_isRepresentableWith t h e ht S.isGroupoid B.isGroupoid hs
  let l := a ≫ m ≫ b
  have hl := compositionRepresentableSmooth a (m ≫ b) ha (compositionRepresentableSmooth m b hm hb)
  let v := relativeCechLevelMap.{u+1,u,u,u+1} I h aS.map
  have pt (W : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : (TauCeti.Stack.twoFiberProduct.{u+1,u} f t).obj W) :
      (l.app W).toFunctor.obj x ≅ (v.app W).toFunctor.obj x := by
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    let y := (a.app W).toFunctor.obj x
    have hy : ((m.app W).toFunctor.obj y).iso.hom = y.iso.hom := by
      change ((TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u+1,u} t h e).hom.as.app W).toNatTrans.app y = _
      rw [TauCeti.Stack.twoFiberProduct.mapRightSquareIso_hom_app]
      change y.iso.hom ≫ 𝟙 _ = _
      exact Category.comp_id _
    have hi := congrArg (fun z => Iso.inv z) (Iso.ext hy :
      ((m.app W).toFunctor.obj y).iso = y.iso)
    simp only [Iso.refl_hom]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hi.symm
  have iso : q ≫ l ≫ r.hom ≅ q ≫ v ≫ r.hom :=
    Pseudofunctor.StrongTrans.isoMk
      (fun W => Cat.Hom.isoMk (@IsDiscrete.natIso _ _ _ _
        (Pseudofunctor.isDiscrete_ofPresheaf_obj _ _) _ _
        (fun x => (r.hom.app W).toFunctor.mapIso (pt W ((q.app W).toFunctor.obj x)))))
      (fun {_ _} _ => by ext _; exact Subsingleton.elim _ _)
  exact isRepresentableWith_of_iso (iso ≪≫ eq) (compositionRepresentableSmooth q (l ≫ r.hom) hq
    ((isRepresentableWith_vcomp_equivalence_hom_iff _ r l).mp hl))

end HodgeAtoms.Stack
