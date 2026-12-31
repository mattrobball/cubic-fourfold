module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_cech_powerhom_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.equivalence_hom_repr_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_lift_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_chart_level_target.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Symmetry
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_power_comparison_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_powered_chart_lift_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_base_change_lift_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.cech_level_flatten_nested_lift_rep_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.«relative_cotangent_cech_square.relativeCechPowerMapIso»

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- At every semisimplicial degree, the source Čech level of a compatible
relative Deligne-Mumford cotangent presentation admits a representable étale
map to the fibre product with the target Čech level, over the level map
with the prescribed comparison on every indexed lift. -/
@[blueprint "cech_level_source_map_rep_etale"]
theorem cechLevel_sourceMap_repEtale
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation f) (n : SemiSimplexCategoryᵒᵖ) :
    ∃ (c : (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨n⟩ ⟶
        (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 S.toSchPseudofunctor) A.base.map).obj ⟨n⟩)
      (r : (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
          (𝟙 X.toSchPseudofunctor) A.source.map).obj ⟨n⟩ ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map))),
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map) ≫ f) ∧
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map) ≫
        relativeCechPowerHom (Fin (n.unop.len + 1))
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))) ∧
      IsRepresentableWith (HoldsViaSome @Etale) r ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          ((𝟙 X.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
            (Fin (n.unop.len + 1)) X.toSchPseudofunctor)
          (relativeCechPowerHom (Fin (n.unop.len + 1)) A.source.map)) ∧
      Nonempty (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            ((𝟙 S.toSchPseudofunctor) ≫ relativeCechPowerDiagonal
              (Fin (n.unop.len + 1)) S.toSchPseudofunctor)
            (relativeCechPowerHom (Fin (n.unop.len + 1)) A.base.map)) ≅ c) ∧
      ∀ (W : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (x : (relativeCechLevel.{u + 1, u, u, u + 1} (Fin (n.unop.len + 1))
          (𝟙 X.toSchPseudofunctor) A.source.map).obj W),
        Nonempty ((c.app W).toFunctor.obj x ≅
          relativeCechSquarePoint.{u + 1, u, u, u + 1}
            (f := 𝟙 S.toSchPseudofunctor) (f' := 𝟙 X.toSchPseudofunctor)
            (h := f) (h' := f) (t := A.base.map) (t' := A.source.map)
            (b := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap))
            ((Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
              (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm)
            A.chartComm (Fin (n.unop.len + 1)) W x) := by
  obtain ⟨_rChart, _exChart, _esChart, _hCell, _hEtChart, _hSurj⟩ := A.etaleCover
  let I : Type := Fin (n.unop.len + 1)
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let δX := relativeCechPowerDiagonal I X.toSchPseudofunctor
  let δS := relativeCechPowerDiagonal I S.toSchPseudofunctor
  let tX := relativeCechPowerHom I A.source.map
  let tS := relativeCechPowerHom I A.base.map
  let chart := HodgeAtoms.Stack.ofPresheafHom (yoneda.map A.chartMap)
  let tChart := relativeCechPowerHom I chart
  let fstU := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (idX ≫ δX) tX
  let sndU := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (idX ≫ δX) tX
  let fstV := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (idS ≫ δS) tS
  let sndV := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (idS ≫ δS) tS
  let legF := fstU ≫ f
  let legC := sndU ≫ tChart
  let powF := relativeCechPowerHom I f
  let diagF : f ≫ δS ≅ δX ≫ powF := by
    set_option backward.isDefEq.respectTransparency false in
    exact Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
      intro W V r
      ext x
      funext i
      dsimp [δX, δS, powF, relativeCechPowerDiagonal, relativeCechPowerHom, catPower]
      simp)
  let cellPow : tX ≫ powF ≅ tChart ≫ tS :=
    relativeCechPowerMapIso I A.chartComm.symm
  let Φ4 : f ≫ (idS ≫ δS) ≅ (idX ≫ δX) ≫ powF :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) f idS δS).symm ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f) δS ≪≫
      diagF ≪≫
      Bicategory.whiskerRightIso
        (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) δX).symm powF
  let eCone4 : legF ≫ (idS ≫ δS) ≅ legC ≫ tS :=
    Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso fstU Φ4 ≪≫
      (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} (idX ≫ δX) tX) powF ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso sndU cellPow ≪≫
      (Bicategory.associator _ _ _).symm
  let c := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (idS ≫ δS) tS legF legC eCone4
  let eR : fstU ≫ f ≅ c ≫ fstV :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (idS ≫ δS) tS legF legC eCone4).symm
  let r := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} f fstV fstU c eR
  refine ⟨c, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (idS ≫ δS) tS legF legC eCone4⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (idS ≫ δS) tS legF legC eCone4⟩
  · have hXg : IsGroupoidValued X.toSchPseudofunctor := by
      intro T
      infer_instance
    have hSg : IsGroupoidValued S.toSchPseudofunctor := by
      intro T
      infer_instance
    have hVg : IsGroupoidValued (schemeStack A.base.U).toSchPseudofunctor := by
      intro T
      infer_instance
    have hPowG : ∀ {F : SchPseudofunctor.{u}}, IsGroupoidValued F →
        IsGroupoidValued (F.comp (catPower I)) := by
      intro F hF T
      haveI := hF T
      refine ⟨fun {x y} f => ⟨fun i => inv (f i), ?_, ?_⟩⟩
      · funext i
        set_option backward.isDefEq.respectTransparency false in
        change f i ≫ inv (f i) = 𝟙 (x i)
        simp only [CategoryTheory.IsIso.hom_inv_id]
      · funext i
        set_option backward.isDefEq.respectTransparency false in
        change inv (f i) ≫ f i = 𝟙 (y i)
        simp only [CategoryTheory.IsIso.inv_hom_id]
    have hPg : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} f A.base.map) := by
      intro T
      haveI := hXg T
      haveI := hVg T
      infer_instance
    have hDom : IsGroupoidValued
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f A.base.map).comp (catPower I)) :=
      hPowG hPg
    have hPowX : IsGroupoidValued (X.toSchPseudofunctor.comp (catPower I)) := hPowG hXg
    have hPowV : IsGroupoidValued
        ((schemeStack A.base.U).toSchPseudofunctor.comp (catPower I)) := hPowG hVg
    have hCod : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} powF tS) := by
      intro T
      haveI := hPowX T
      haveI := hPowV T
      infer_instance
    haveI hψapp : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
            (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
            (relativeCechPowerMapIso I
              (twoFibreProductComm.{u, u + 1} f A.base.map))).app W).toFunctor).IsEquivalence :=
      cechLevel_powerComparison_isEquivalence f A.base.map I
    have hψrep : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
          (relativeCechPowerMapIso I
            (twoFibreProductComm.{u, u + 1} f A.base.map))) := by
      have h := equivalenceHom_reprEtale
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} powF tS
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.base.map))
          (relativeCechPowerHom I (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.base.map))
          (relativeCechPowerMapIso I
            (twoFibreProductComm.{u, u + 1} f A.base.map))).equivalenceOfIsEquivalence
        hDom hCod
      rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
    haveI : ∀ W : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS).app W).toFunctor).IsEquivalence := by
      intro W
      rw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
      exact CategoryTheory.Limits.CategoricalPullback.isEquivalence_swap _ _
    have hswaprep : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS) := by
      have hCod2 : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} tS powF) := by
        intro T
        haveI := hPowV T
        haveI := hPowX T
        infer_instance
      have h := equivalenceHom_reprEtale
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} powF tS).equivalenceOfIsEquivalence
        hCod hCod2
      rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
    have hpowchart : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} tS powF tChart tX
          (relativeCechPowerMapIso I A.chartComm.symm).symm) :=
      cechLevel_poweredChartLift_repEtale A.chartComm.symm _rChart _exChart _esChart _hCell _hEtChart I
        hψrep hswaprep
    have hbc : IsRepresentableWith (HoldsViaSome @Etale)
        (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ((idX ≫ δX) ≫ powF) tS fstU (sndU ≫ tChart)
          ((Bicategory.associator _ _ _).symm ≪≫
            Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} (idX ≫ δX) tX) powF ≪≫
            Bicategory.associator _ _ _ ≪≫
            Bicategory.whiskerLeftIso sndU cellPow ≪≫
            (Bicategory.associator _ _ _).symm)) :=
      cechLevel_baseChangeLift_repEtale cellPow (idX ≫ δX) hpowchart hPowX hXg hPowV
    exact cechLevel_flattenNestedLift_repEtale Φ4 cellPow hbc hXg hSg hPowV
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f fstV fstU c eR⟩
  · exact ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} f fstV fstU c eR⟩
  · intro W x
    set_option backward.isDefEq.respectTransparency false in
    rw [relativeCechSquarePoint_eq.{u + 1, u, u, u + 1}]
    refine ⟨CategoryTheory.Limits.CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    set_option backward.isDefEq.respectTransparency false in
    funext i <;>
    simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] <;>
    dsimp [c, TauCeti.Stack.twoFiberProduct.lift, TauCeti.Stack.twoFiberProduct.liftApp,
      TauCeti.Stack.twoFiberProduct.liftIso] <;>
    simp [eCone4, legF, legC, Φ4, diagF, cellPow,
      twoFibreProductComm, whiskerLeftIso, whiskerRightIso]
    set_option backward.isDefEq.respectTransparency false in
    change 𝟙 ((f.app W).toFunctor.obj x.fst) ≫
        (f.app W).toFunctor.map (x.iso.hom i) ≫
          (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
      (((δS.app W).toFunctor.map (𝟙 ((f.app W).toFunctor.obj x.fst)) ≫
          (powF.app W).toFunctor.map x.iso.hom ≫
            ((relativeCechPowerMapIso I A.chartComm.symm).hom.as.app W).toNatTrans.app x.snd) i)
    set_option backward.isDefEq.respectTransparency false in
    change 𝟙 ((f.app W).toFunctor.obj x.fst) ≫
        (f.app W).toFunctor.map (x.iso.hom i) ≫
          (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
      (((δS.app W).toFunctor.map (𝟙 ((f.app W).toFunctor.obj x.fst))) i) ≫
        (((powF.app W).toFunctor.map x.iso.hom) i) ≫
          ((((relativeCechPowerMapIso I A.chartComm.symm).hom.as.app W).toNatTrans.app x.snd) i)
    set_option backward.isDefEq.respectTransparency false in
    rw [relativeCechPowerMapIso_hom_app I A.chartComm.symm W x.snd i]
    set_option backward.isDefEq.respectTransparency false in
    simp only [Iso.symm_hom, CategoryTheory.Functor.map_id, Category.id_comp]
    set_option backward.isDefEq.respectTransparency false in
    change (f.app W).toFunctor.map (x.iso.hom i) ≫
        (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i) =
      𝟙 ((f.app W).toFunctor.obj x.fst) ≫
        (f.app W).toFunctor.map (x.iso.hom i) ≫
          (A.chartComm.inv.as.app W).toNatTrans.app (x.snd i)
    set_option backward.isDefEq.respectTransparency false in
    simp only [Category.id_comp]

end HodgeAtoms.Stack
