module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cover
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_chart.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Present both projections from the same scheme pullback of charts.
The comparison is smooth on the base atlas and is literally the other
projection at the source. -/
theorem bigJFixed_chart_presentations {P S D C : StackInGroupoids.{0}}
    {w : St[P] ⟶ St[S]} {p : St[P] ⟶ St[D]} {γ : St[D] ⟶ St[C]} {h : St[S] ⟶ St[C]}
    {e : p ≫ γ ≅ w ≫ h} (hc : IsTwoCartesianWithCell h γ w p e.symm)
    (A : RelativeDmCotangentPresentation γ) (B : RelativeDmCotangentPresentation h)
    (hb : B.base = A.base) :
    ∃ (J : RelativeDmCotangentPresentation w) (I : RelativeDmCotangentPresentation p)
      (H : RelativeDmCotangentPresentationMap A J p h e),
      IsSmoothAtlasLift h A.base J.base H.baseMap H.baseComm ∧
      I.base = A.source ∧ I.source = J.source ∧ HEq I.chartMap H.sourceMap ∧
      HEq I.chartComm H.sourceComm := by
  obtain ⟨b,v,j,c,hb'⟩ := B
  change b = A.base at hb
  subst b
  let B : RelativeDmCotangentPresentation h := ⟨A.base,v,j,c,hb'⟩
  obtain ⟨T,r,l,sq⟩ : ∃ (T : Scheme.{0}) (r : T ⟶ A.source.U) (l : T ⟶ v.U),
      IsPullback r l A.chartMap j :=
    ⟨_,_,_,IsPullback.of_hasPullback A.chartMap j⟩
  have he : yoneda.map l ≫ yoneda.map j = yoneda.map r ≫ yoneda.map A.chartMap := by
    rw [← Functor.map_comp, ← Functor.map_comp,sq.w]
  let s : SM l ≫ SM j ≅ SM r ≫ SM A.chartMap :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map l) (yoneda.map j)).symm ≪≫
      eqToIso (congrArg (fun m => ofPresheafHom m) he) ≪≫
      Pseudofunctor.ofPresheafMapComp (yoneda.map r) (yoneda.map A.chartMap)
  obtain ⟨u,f,t,hc',hw,hp⟩ := bigJFixed_chart_lifts hc v.map A.base.map (SM j) c
    A.source.map (SM A.chartMap) A.chartComm.symm (SM l) (SM r) s
    (isTwoCartesian_swap (schemePullbackIsTwoCartesian sq))
  obtain ⟨ea,sa⟩ := HodgeAtoms.bigJFixed_chart_cover A
  obtain ⟨eb,sb⟩ := HodgeAtoms.bigJFixed_chart_cover B
  let L := twoFibreProductLift.{0,1,0,1} w v.map u (SM l) f
  let π : St[twoFibreProductStack w v.map] ⟶ St[P] := TauCeti.Stack.twoFiberProduct.fst.{1,0} w v.map
  have hπ := twoFibreProductFst_isRepresentableWith w v.map v.isSmooth
  have hπ' := twoFibreProductFst_isRepresentableWith w v.map v.isSurjective
  let a := twoFibreProductLift_fstIso.{0,1,0,1} w v.map u (SM l) f
  let Y : SmoothAtlas P.toSchPseudofunctor :=
    ⟨T,u,isRepresentableWith_of_iso a
      (smoothStackEtaleChartComp π hπ ⟨Spaces.AlgSpace.ofScheme.obj _,L,hw ea⟩),
      isRepresentableWith_of_iso a (compositionRepresentableSurjective L π (hw ea) (hw sa) hπ')⟩
  let J : RelativeDmCotangentPresentation w := ⟨v,Y,l,f.symm,L,a,
    twoFibreProductLift_sndIso.{0,1,0,1} w v.map u (SM l) f,
    Iso.ext (twoFibreProductLift_comm.{0,1,0,1} w v.map u (SM l) f),hw ea,hw sa⟩
  let I : RelativeDmCotangentPresentation p := ⟨A.source,Y,r,t.symm,
    twoFibreProductLift.{0,1,0,1} p A.source.map u (SM r) t,
    twoFibreProductLift_fstIso.{0,1,0,1} p A.source.map u (SM r) t,
    twoFibreProductLift_sndIso.{0,1,0,1} p A.source.map u (SM r) t,
    Iso.ext (twoFibreProductLift_comm.{0,1,0,1} p A.source.map u (SM r) t),hp eb,hp sb⟩
  refine ⟨J,I,⟨r,j,t.symm,c,sq.w,?_⟩,HodgeAtoms.bigJFixed_chart_lift B,rfl,rfl,HEq.rfl,HEq.rfl⟩
  as_aux_lemma =>
    apply Iso.ext
    ext V z
    have h₁ := hc' V z
    simp only [cellAt, Iso.symm_inv, Iso.symm_hom] at h₁
    have ht : (γ.app V).toFunctor.map (cellAt t.inv V z) ≫
        (γ.app V).toFunctor.map (cellAt t.hom V z) = 𝟙 _ := by
      rw [← Functor.map_comp, show cellAt t.inv V z ≫ cellAt t.hom V z = 𝟙 _ from
        congrArg (fun m => cellAt m V z) t.inv_hom_id]
      exact (γ.app V).toFunctor.map_id _
    have h₂ := congrArg (fun v => (γ.app V).toFunctor.map (cellAt t.inv V z) ≫ v) h₁
    simp only [cellAt] at ht h₂
    erw [← Category.assoc,ht,Category.id_comp] at h₂
    change (((( (γ.app V).toFunctor.map ((t.inv.as.app V).toNatTrans.app z) ≫
      ((𝟙 _ ≫ (e.hom.as.app V).toNatTrans.app ((u.app V).toFunctor.obj z)) ≫ 𝟙 _)) ≫
      (h.app V).toFunctor.map ((f.hom.as.app V).toNatTrans.app z)) ≫
      ((𝟙 _ ≫ (c.inv.as.app V).toNatTrans.app (((SM l).app V).toFunctor.obj z)) ≫ 𝟙 _)) ≫
      (A.base.map.app V).toFunctor.map ((s.hom.as.app V).toNatTrans.app z)) =
      (𝟙 _ ≫ (A.chartComm.inv.as.app V).toNatTrans.app (((SM r).app V).toFunctor.obj z)) ≫ 𝟙 _
    erw [Category.id_comp,Category.comp_id,Category.id_comp,Category.comp_id,
      Category.id_comp,Category.comp_id]
    simp only [Category.assoc]
    exact h₂.symm
end HodgeAtoms.Stack
