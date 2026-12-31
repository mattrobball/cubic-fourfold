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
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Realize the descended evaluation differential on the very same source
chart as the evaluation map and with identity base changes. -/
theorem bigJFixed_composite_presentation
    {X : StackInGroupoids.{0}} {Y S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford (schemeStack Y))
    (hS : IsAlgebraicStack (schemeStack S))
    (g : St X ⟶ St (schemeStack Y)) (h : St (schemeStack Y) ⟶ St (schemeStack S))
    (P : RelativeDmCotangentPresentation g)
    (L : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : P.base = schemeStackSmoothAtlas Y)
    (Q : RelativeDmCotangentPresentationMap L P (𝟙 (St X)) h
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)))
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let idc := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (g.vcomp h) ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (g.vcomp h)).symm
    ∃ (B : RelativeDmCotangentPresentation (g.vcomp h))
      (I : RelativeDmCotangentPresentationMap A B g (𝟙 _) e)
      (J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc),
      B.source = P.source ∧ B.base = L.base ∧ HEq B.chartMap (P.chartMap ≫ Q.baseMap) ∧
      HEq I.sourceMap P.chartMap ∧ HEq J.sourceMap Q.sourceMap ∧
      HEq I.baseMap (𝟙 L.base.U) ∧ HEq J.baseMap (𝟙 L.base.U) ∧
      (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val ≫
        (dmDerivedPullbackIdentityIso X hX).inv.app (L.cotangentObject hX hS) ≫
          J.cotangentMap hX hX hS hS = I.cotangentMap hY hX hS hS := by
  intro A idc
  have heq (T : Scheme.{0}) (a : SmoothAtlas (St (schemeStack T)))
      (ha : a = schemeStackSmoothAtlas T) :
      ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (a.map.app c).toFunctor.IsEquivalence := by
    subst a
    rintro ⟨⟨W⟩⟩
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp
      (schemeStackSmoothAtlas_map_isFiberwiseEquiv T) W
  have hv : IsRepresentableWith (HoldsViaSome @Etale) P.source.map := by
    obtain ⟨r, ex, _, _, hr, _⟩ := P.etaleCover
    let fst := TauCeti.Stack.twoFiberProduct.fst g P.base.map
    haveI : ∀ c : LocallyDiscrete Scheme.{0}ᵒᵖ, (fst.app c).toFunctor.IsEquivalence := by
      intro c
      have := heq Y P.base hP c
      infer_instance
    let u := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence fst
    have hu : u.hom = fst := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom fst
    have hr' := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) u r).mp hr
    rw [hu] at hr'
    exact isRepresentableWith_of_iso ex hr'
  let k := P.chartMap ≫ Q.baseMap
  let d : ofPresheafHom (yoneda.map k) ≅
      ofPresheafHom (yoneda.map P.chartMap) ≫ ofPresheafHom (yoneda.map Q.baseMap) := by
    dsimp only [k]
    rw [Functor.map_comp]
    exact Pseudofunctor.ofPresheafMapComp _ _
  let c : ofPresheafHom (yoneda.map k) ≫ L.base.map ≅ P.source.map ≫ g.vcomp h :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d L.base.map ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) _ Q.baseComm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) P.chartComm h ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _
  let B : RelativeDmCotangentPresentation (g.vcomp h) :=
    ⟨L.base, P.source, k, c, by
      refine ⟨twoFibreProductLift _ _ _ _ c.symm, twoFibreProductLift_fstIso _ _ _ _ c.symm,
        twoFibreProductLift_sndIso _ _ _ _ c.symm, ?_, ?_, ?_⟩
      · apply Iso.ext
        exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _
      · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence _ _ _ _
          (heq S L.base hL) c.symm).mpr hv
      · exact (isRepresentableWith_twoFibreProductLift_of_isEquivalence _ _ _ _
          (heq S L.base hL) c.symm).mpr P.source.isSurjective⟩
  let u : ofPresheafHom (yoneda.map (𝟙 L.base.U)) ≅ 𝟙 (St (schemeStack L.base.U)) := by
    rw [yoneda.map_id]
    exact Pseudofunctor.ofPresheafMapId _
  let v := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) u L.base.map ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) L.base.map ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) L.base.map).symm
  let I : RelativeDmCotangentPresentationMap A B g (𝟙 _) e :=
    ⟨P.chartMap, 𝟙 _, P.chartComm, v, (Category.comp_id k).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  let J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc :=
    ⟨Q.sourceMap, 𝟙 _, Q.sourceComm, v, Q.chartsComm.trans (Category.comp_id k).symm, by
      apply Iso.ext
      exact (subsingleton_strongTrans_hom_schemeStack _ _).elim _ _⟩
  exact ⟨B,I,J,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,
    relativeDmCotangentDescent_refinement g (𝟙 _) e A L hY hX hS hS B I J⟩

end HodgeAtoms
