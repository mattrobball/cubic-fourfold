module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.twoFibreProductLift_id_representability
import TauCeti.CategoryTheory.Sites.Descent.Discrete

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Given a morphism from a stack to a scheme stack and a specified étale atlas of the source, there exists a cotangent presentation using the identity base atlas whose source chart receives the specified atlas over the stack. -/
theorem bigJFixed_etale_pinned
    {X : StackInGroupoids.{0}} {S U : Scheme.{0}}
    (f : StackInGroupoids.Hom X (schemeStack S))
    (v : StackInGroupoids.Hom (schemeStack U) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) v) :
    ∃ (A : RelativeDmCotangentPresentation f), A.base = schemeStackSmoothAtlas S ∧
      A.source.U = U ∧ HEq A.source.map v := by
  classical
  have hSmooth : IsRepresentableWith (HoldsViaSome @Smooth) v := by
    refine ⟨hv.1, hv.2.1, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hv.2.2 T t
    rw [holdsViaSome_iff_exists] at hR
    obtain ⟨π, hπ⟩ := hR
    refine ⟨R, ?_⟩
    rw [holdsViaSome_iff_exists]
    exact ⟨π, (letI : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ; inferInstance)⟩
  let source : SmoothAtlas X.toSchPseudofunctor :=
    { U := U
      map := v
      isSmooth := hSmooth
      isSurjective := hs }
  let base : SmoothAtlas (schemeStack S).toSchPseudofunctor :=
    { U := S
      map := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
      isSmooth := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Smooth)
        (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S))
      isSurjective := isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
        (P := @AlgebraicGeometry.Surjective)
        (fun _ => inferInstance)
        (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S)) }
  have hBaseEq : base = schemeStackSmoothAtlas S :=
    schemeStackSmoothAtlas_eq S base rfl (by rfl)
  obtain ⟨k, ⟨ek⟩⟩ := exists_schemeStackMap_iso (v ≫ f)
  let chartMap : source.U ⟶ base.U := k
  have hChartOf : ofPresheafHom (yoneda.map chartMap) =
      HodgeAtoms.schemeStackMap k := by
    change ofPresheafHom (yoneda.map k) = HodgeAtoms.schemeStackMap k
    rw [HodgeAtoms.schemeStackMap_def]
  have hBaseId : base.map = 𝟙 (schemeStack S).toSchPseudofunctor := rfl
  let chartComm : ofPresheafHom (yoneda.map chartMap) ≫ base.map ≅
      source.map ≫ f := by
    have eLeft : ofPresheafHom (yoneda.map chartMap) ≫ base.map ≅
        HodgeAtoms.schemeStackMap k ≫ 𝟙 (schemeStack S).toSchPseudofunctor := by
      rw [hChartOf, hBaseId]
    exact eLeft ≪≫ Bicategory.rightUnitor (B := SchPseudofunctor.{0})
      (HodgeAtoms.schemeStackMap k) ≪≫ ek.symm
  let r : (schemeStack source.U).toSchPseudofunctor ⟶
      (twoFibreProductStack f base.map).toSchPseudofunctor :=
    twoFibreProductLift f (𝟙 (schemeStack S).toSchPseudofunctor)
      v (HodgeAtoms.schemeStackMap k) chartComm.symm
  let ex : r ≫ TauCeti.Stack.twoFiberProduct.fst f base.map ≅ source.map :=
    twoFibreProductLift_fstIso f (𝟙 (schemeStack S).toSchPseudofunctor)
      v (HodgeAtoms.schemeStackMap k) chartComm.symm
  let es : r ≫ TauCeti.Stack.twoFiberProduct.snd f base.map ≅
      ofPresheafHom (yoneda.map chartMap) :=
    twoFibreProductLift_sndIso f (𝟙 (schemeStack S).toSchPseudofunctor)
      v (HodgeAtoms.schemeStackMap k) chartComm.symm
  have hcoh :
      Bicategory.whiskerRightIso ex f ≪≫ chartComm.symm =
        Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst f base.map) f ≪≫
          Bicategory.whiskerLeftIso r (twoFibreProductComm f base.map) ≪≫
            (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd f base.map)
              base.map).symm ≪≫
              Bicategory.whiskerRightIso es base.map := by
    apply CategoryTheory.Iso.ext
    exact (subsingleton_strongTrans_hom_schemeStack (C := source.U) (T := S) _ _).elim _ _
  have hrEt : IsRepresentableWith (HoldsViaSome @Etale) r := by
    exact (isRepresentableWith_twoFibreProductLift_id_iff f v
      (HodgeAtoms.schemeStackMap k) chartComm.symm).mpr hv
  have hrSurj : IsRepresentableWith (HoldsViaSome @Surjective) r := by
    exact (isRepresentableWith_twoFibreProductLift_id_iff f v
      (HodgeAtoms.schemeStackMap k) chartComm.symm).mpr hs
  let A : RelativeDmCotangentPresentation f :=
    { base := base
      source := source
      chartMap := chartMap
      chartComm := chartComm
      etaleCover := ⟨r, ex, es, hcoh, hrEt, hrSurj⟩ }
  exact ⟨A,hBaseEq,rfl,HEq.rfl⟩

/-- The source atlas over the ground scheme with its identity atlas is étale. -/
theorem bigJFixed_ground_etale
    {X : StackInGroupoids.{0}} {S : Scheme.{0}}
    {p : StackInGroupoids.Hom X (schemeStack S)}
    (J : RelativeDmCotangentPresentation p) (hj : J.base = schemeStackSmoothAtlas S) :
    IsRepresentableWith (HoldsViaSome @Etale) J.source.map := by
  obtain ⟨r,e,_,_,hr,_⟩ := J.etaleCover
  refine isRepresentableWith_of_iso e (compositionRepresentableEtale _ _ hr ?_)
  apply twoFibreProductFst_isRepresentableWith p J.base.map
  rw [hj]
  obtain ⟨a,hU,hm,ha⟩ := schemeStackSmoothAtlas_spec S
  rw [← ha]
  cases a with
  | mk U m sm su =>
    change U = S at hU
    subst U
    change HEq m _ at hm
    change IsRepresentableWith _ m
    rw [eq_of_heq hm]
    exact isRepresentableWith_of_fiberwiseEquiv_holdsViaSome
      (P := @AlgebraicGeometry.Etale) (fun _ => inferInstance)
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S))

end HodgeAtoms.Stack
