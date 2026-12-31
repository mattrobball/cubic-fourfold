module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_chart_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_restrict_chart_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.etale_chart_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.slice_chart_geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_projection_induced_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

universe u w v

open CategoryTheory.Sheaf in
private theorem modulePullback_sections_equiv_conj
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : Sheaf.RingedToposMorphism R S) [IsIso φ.structureMap]
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (f : M ⟶ N) (Q : Dᵒᵖ) :
    ∃ (eM : ↥(((Sheaf.modulePullback R S φ).obj M).val.obj Q) ≃
          ↥(((Sheaf.moduleInverseImage φ.geometric R).obj M).val.obj Q))
      (eN : ↥(((Sheaf.modulePullback R S φ).obj N).val.obj Q) ≃
          ↥(((Sheaf.moduleInverseImage φ.geometric R).obj N).val.obj Q)),
      ∀ x, eN (((Sheaf.modulePullback R S φ).map f).val.app Q x) =
        ((Sheaf.moduleInverseImage φ.geometric R).map f).val.app Q (eM x) := by
  let P := ringCatSheaf ((Sheaf.ringedInverseImage φ.geometric).obj R)
  let Qr := ringCatSheaf S
  let s : (Sheaf.ringedInverseImage φ.geometric).obj R ≅ S := asIso φ.structureMap
  let σ := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).mapIso s
  let α : P ⟶ ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj Qr :=
    σ.hom ≫ (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app Qr
  let β : Qr ⟶ ((Functor.id D).sheafPushforwardContinuous RingCat.{w} K K).obj P :=
    σ.inv
  have hαβ : α ≫ β = 𝟙 P := by
    change (σ.hom ≫ 𝟙 _) ≫ σ.inv = 𝟙 P
    simp
    rfl
  have hβα : β ≫ α = 𝟙 Qr := by
    change σ.inv ≫ (σ.hom ≫ 𝟙 _) = 𝟙 Qr
    simp
    rfl
  let d : D ≌ D := CategoryTheory.Equivalence.refl
  letI : d.functor.IsContinuous K K := by
    change (Functor.id D).IsContinuous K K
    infer_instance
  letI : d.inverse.IsContinuous K K := by
    change (Functor.id D).IsContinuous K K
    infer_instance
  let E :=
    SheafOfModules.pushforwardPushforwardEquivalence (S := Qr) (R := P) d β α
      (by
        apply NatTrans.ext
        funext V
        change P.obj.map (𝟙 V) = α.hom.app V ≫ β.hom.app V
        rw [P.obj.map_id V]
        exact (congrArg (fun f' : P ⟶ P => f'.hom.app V) hαβ).symm)
      (by
        apply NatTrans.ext
        funext V
        let a : P.obj.obj V ⟶ Qr.obj.obj V := α.hom.app V
        let b : Qr.obj.obj V ⟶ P.obj.obj V := β.hom.app V
        change b ≫ a ≫ Qr.obj.map (𝟙 V) = 𝟙 (Qr.obj.obj V)
        have h : b ≫ a = 𝟙 (Qr.obj.obj V) :=
          congrArg (fun f' : Qr ⟶ Qr => f'.hom.app V) hβα
        rw [Qr.obj.map_id V, Category.comp_id, h])
  letI : (SheafOfModules.pushforward (F := Functor.id D) α).IsRightAdjoint :=
    E.toAdjunction.isRightAdjoint
  let pullIso : SheafOfModules.pullback (F := Functor.id D) (J := K) (K := K) α ≅
      E.functor :=
    Adjunction.leftAdjointUniq (SheafOfModules.pullbackPushforwardAdjunction α)
      E.toAdjunction
  -- section equiv from an iso in SheafOfModules at Q
  let secEquiv {X Y : SheafOfModules.{w} Qr} (i : X ≅ Y) :
      ↥(X.val.obj Q) ≃ ↥(Y.val.obj Q) :=
    { toFun := fun x => i.hom.val.app Q x
      invFun := fun y => i.inv.val.app Q y
      left_inv := fun x => by
        have h2 : (i.hom.val.app Q) ≫ (i.inv.val.app Q) = 𝟙 (X.val.obj Q) :=
          congrArg (fun g => g.val.app Q) i.hom_inv_id
        exact ConcreteCategory.congr_hom h2 x
      right_inv := fun y => by
        have h2 : (i.inv.val.app Q) ≫ (i.hom.val.app Q) = 𝟙 (Y.val.obj Q) :=
          congrArg (fun g => g.val.app Q) i.inv_hom_id
        exact ConcreteCategory.congr_hom h2 y }
  refine ⟨secEquiv (pullIso.app ((Sheaf.moduleInverseImage φ.geometric R).obj M)),
    secEquiv (pullIso.app ((Sheaf.moduleInverseImage φ.geometric R).obj N)), ?_⟩
  intro x
  have hnat := pullIso.hom.naturality ((Sheaf.moduleInverseImage φ.geometric R).map f)
  have h2 : (((SheafOfModules.pullback (F := Functor.id D) (J := K) (K := K) α).map
        ((Sheaf.moduleInverseImage φ.geometric R).map f)).val.app Q) ≫
      ((pullIso.hom.app ((Sheaf.moduleInverseImage φ.geometric R).obj N)).val.app Q) =
      ((pullIso.hom.app ((Sheaf.moduleInverseImage φ.geometric R).obj M)).val.app Q) ≫
      ((E.functor.map ((Sheaf.moduleInverseImage φ.geometric R).map f)).val.app Q) :=
    congrArg (fun g => g.val.app Q) hnat
  exact ConcreteCategory.congr_hom h2 x


private def sheafOfModulesSectionEquiv {C' : Type v} [Category.{v} C'] {J' : GrothendieckTopology C'}
    {R' : Sheaf J' RingCat.{v}} (Q' : C'ᵒᵖ) {X Y : SheafOfModules.{v} R'} (i : X ≅ Y) :
    ↥(X.val.obj Q') ≃ ↥(Y.val.obj Q') :=
  { toFun := fun x => i.hom.val.app Q' x
    invFun := fun y => i.inv.val.app Q' y
    left_inv := fun x => by
      have h2 : (i.hom.val.app Q') ≫ (i.inv.val.app Q') = 𝟙 (X.val.obj Q') :=
        congrArg (fun g => g.val.app Q') i.hom_inv_id
      exact ConcreteCategory.congr_hom h2 x
    right_inv := fun y => by
      have h2 : (i.inv.val.app Q') ≫ (i.hom.val.app Q') = 𝟙 (Y.val.obj Q') :=
        congrArg (fun g => g.val.app Q') i.inv_hom_id
      exact ConcreteCategory.congr_hom h2 y }


/-- A morphism of modules on the small étale site of a Deligne-Mumford stack `Y` is
bijective on sections over an étale chart `W` as soon as its chart restriction at `W` is
bijective on sections over the identity chart of `W.V`: the chart restriction evaluated
at the identity chart is the module over `W`. -/
theorem bijective_app_of_restrictChartFunctor_bijective_identityChart
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    {A B : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))} (φ : A ⟶ B)
    (h : Function.Bijective
      (((restrictChartFunctor hY W).map φ).val.app (op (identityChart W.V)))) :
    Function.Bijective (φ.val.app (op W)) := by
  obtain ⟨rEt, eEt, t, hRingEt, -, hPB⟩ :=
    sliceProjectionRingedMorphism
      (structureSheafCommRing Y.toSchPseudofunctor) W
  obtain ⟨eComp⟩ := stacks08F4SliceProjectionInducedChart hY W rEt eEt hRingEt
  obtain ⟨hPBIso⟩ := hPB
  have iso1 : restrictChartFunctor hY W ≅
      Sheaf.modulePullback _
        (structureSheafCommRing (ofAlgSpace W.V).toSchPseudofunctor)
        (Sheaf.RingedToposMorphism.comp rEt (sliceChartRingedMorphism hY W)) := by
    rw [restrictChartFunctor_eq]
    exact (Sheaf.modulePullbackTwoIso eComp).symm
  have isoRestrict := iso1 ≪≫
    Sheaf.modulePullbackCompIso rEt (sliceChartRingedMorphism hY W) ≪≫
    Functor.isoWhiskerRight hPBIso _
  let e1M := sheafOfModulesSectionEquiv (op (identityChart W.V))
    (isoRestrict.app (A))
  let e1N := sheafOfModulesSectionEquiv (op (identityChart W.V))
    (isoRestrict.app (B))
  have h1 : ∀ x, e1N (((restrictChartFunctor hY W).map
        (φ)).val.app
        (op (identityChart W.V)) x) =
      ((Sheaf.modulePullback _ _ (sliceChartRingedMorphism hY W)).map
        ((SheafOfModules.overFunctor
          (ringCatSheaf (structureSheafCommRing
            Y.toSchPseudofunctor)) W).map
          (φ))).val.app
        (op (identityChart W.V)) (e1M x) := by
    intro x
    have hnat := isoRestrict.hom.naturality (φ)
    have h2 : (((restrictChartFunctor hY W).map
          (φ)).val.app
          (op (identityChart W.V))) ≫
        ((isoRestrict.hom.app (B)).val.app
          (op (identityChart W.V))) =
        ((isoRestrict.hom.app (A)).val.app
          (op (identityChart W.V))) ≫
        ((Sheaf.modulePullback _ _ (sliceChartRingedMorphism hY W)).map
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).map
            (φ))).val.app
          (op (identityChart W.V)) :=
      congrArg (fun g => g.val.app (op (identityChart W.V))) hnat
    exact ConcreteCategory.congr_hom h2 x
  haveI : IsIso (sliceChartRingedMorphism hY W).structureMap :=
    sliceChartRingedMorphism_structureMap_isIso hY W
  obtain ⟨e2M, e2N, h2conj⟩ := modulePullback_sections_equiv_conj (sliceChartRingedMorphism hY W)
    ((SheafOfModules.overFunctor
      (ringCatSheaf (structureSheafCommRing
        Y.toSchPseudofunctor)) W).map
      (φ)) (op (identityChart W.V))
  obtain ⟨e3M, e3N, h3conj⟩ : ∃ (eM : ↥(((Sheaf.moduleInverseImage
        (sliceChartRingedMorphism hY W).geometric
        ((structureSheafCommRing Y.toSchPseudofunctor).over W)).obj
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (A))).val.obj
          (op (identityChart W.V))) ≃
      ↥(((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (A)).val.obj
          (op ((sliceChartFunctor hY W).obj (identityChart W.V)))))
      (eN : ↥(((Sheaf.moduleInverseImage
        (sliceChartRingedMorphism hY W).geometric
        ((structureSheafCommRing Y.toSchPseudofunctor).over W)).obj
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (B))).val.obj
          (op (identityChart W.V))) ≃
        ↥(((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (B)).val.obj
          (op ((sliceChartFunctor hY W).obj (identityChart W.V))))),
      ∀ x, eN (((Sheaf.moduleInverseImage
          (sliceChartRingedMorphism hY W).geometric
          ((structureSheafCommRing Y.toSchPseudofunctor).over W)).map
            ((SheafOfModules.overFunctor
              (ringCatSheaf (structureSheafCommRing
                Y.toSchPseudofunctor)) W).map
              (φ))).val.app
          (op (identityChart W.V)) x) =
        ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).map
            (φ)).val.app
          (op ((sliceChartFunctor hY W).obj (identityChart W.V))) (eM x) := by
    letI := sliceChartDense hY W
    have hL : (sliceChartGeometricMorphism hY W).L =
        (sliceChartFunctor hY W).sheafPushforwardContinuous (Type (u + 1))
          (etaleTopology (ofAlgSpace W.V).toSchPseudofunctor)
          ((etaleTopology Y.toSchPseudofunctor).over W) :=
      sliceChartGeometricMorphism_L hY W
    rw [sliceChartRingedMorphism_geometric]
    change ∃ (eM : (((sliceChartGeometricMorphism hY W).L.obj
        ((SheafOfModules.toSheaf
          (ringCatSheaf ((structureSheafCommRing
            Y.toSchPseudofunctor).over W)) ⋙
          sheafCompose ((etaleTopology
            Y.toSchPseudofunctor).over W)
            (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (A)))).obj.obj
          (op (identityChart W.V))) ≃
      ↥(((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (A)).val.obj
          (op ((sliceChartFunctor hY W).obj (identityChart W.V)))))
      (eN : (((sliceChartGeometricMorphism hY W).L.obj
        ((SheafOfModules.toSheaf
          (ringCatSheaf ((structureSheafCommRing
            Y.toSchPseudofunctor).over W)) ⋙
          sheafCompose ((etaleTopology
            Y.toSchPseudofunctor).over W)
            (forget AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (B)))).obj.obj
          (op (identityChart W.V))) ≃
        ↥(((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).obj
            (B)).val.obj
          (op ((sliceChartFunctor hY W).obj (identityChart W.V))))),
      ∀ x, eN (((sliceChartGeometricMorphism hY W).L.map
          ((SheafOfModules.toSheaf
            (ringCatSheaf ((structureSheafCommRing
              Y.toSchPseudofunctor).over W)) ⋙
            sheafCompose ((etaleTopology
              Y.toSchPseudofunctor).over W)
              (forget AddCommGrpCat.{u + 1})).map
            ((SheafOfModules.overFunctor
              (ringCatSheaf (structureSheafCommRing
                Y.toSchPseudofunctor)) W).map
              (φ)))).hom.app
          (op (identityChart W.V)) x) =
        ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).map
            (φ)).val.app
          (op ((sliceChartFunctor hY W).obj (identityChart W.V))) (eM x)
    rw [hL]
    exact ⟨Equiv.refl _, Equiv.refl _, fun x => rfl⟩
  have h3 : ∀ x, e3N (((Sheaf.moduleInverseImage
        (sliceChartRingedMorphism hY W).geometric
        ((structureSheafCommRing Y.toSchPseudofunctor).over W)).map
          ((SheafOfModules.overFunctor
            (ringCatSheaf (structureSheafCommRing
              Y.toSchPseudofunctor)) W).map
            (φ))).val.app
        (op (identityChart W.V)) x) =
      (φ).val.app
        (op (sliceChartObj W (identityChart W.V))) (e3M x) :=
    fun x => h3conj x
  have harrow : IsIso (sliceChartArrow hY W (identityChart W.V)) := by
    haveI : IsIso (EtaleSiteHom.φ (sliceChartArrow hY W (identityChart W.V))) := by
      show IsIso (sliceMap (identityChart W.V))
      rw [identityChart_eq]
      have hh : sliceMap (⟨W.V,
          CategoryTheory.Pseudofunctor.ofPresheafMap
            (CategoryTheory.CategoryStruct.id W.V).hom,
          (isEtaleSpaceHom_iff (CategoryTheory.CategoryStruct.id W.V)).mp
            (iso_isEtaleSpaceHom (Iso.refl W.V))⟩ :
          AlgebraicSpaceEtaleObject (ofAlgSpace W.V).toSchPseudofunctor) = 𝟙 W.V := by
        apply InducedCategory.hom_ext
        ext T x
        rfl
      rw [hh]
      infer_instance
    exact etaleSiteHom_isIso_of_underlying_isIso _
  let aiso : sliceChartObj W (identityChart W.V) ≅ W :=
    ⟨sliceChartArrow hY W (identityChart W.V), harrow.out.choose,
      harrow.out.choose_spec.1, harrow.out.choose_spec.2⟩
  let e4 : ∀ (Mdec : SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing
          Y.toSchPseudofunctor))),
      ↥(Mdec.val.obj (op (sliceChartObj W (identityChart W.V)))) ≃
        ↥(Mdec.val.obj (op W)) :=
    fun Mdec =>
      { toFun := fun x => Mdec.val.map (op aiso.inv) x
        invFun := fun y => Mdec.val.map (op aiso.hom) y
        left_inv := fun x => by
          have h2 : op aiso.inv ≫ op aiso.hom =
              𝟙 (op (sliceChartObj W (identityChart W.V))) := aiso.op.inv_hom_id
          have step : Mdec.val.map (op aiso.inv ≫ op aiso.hom) x = x := by
            exact h2 ▸ ConcreteCategory.congr_hom (Mdec.val.map_id _) x
          exact (PresheafOfModules.map_comp_apply Mdec.val (op aiso.inv) (op aiso.hom) x).symm.trans step
        right_inv := fun y => by
          have h2 : op aiso.hom ≫ op aiso.inv = 𝟙 (op W) := aiso.op.hom_inv_id
          have step : Mdec.val.map (op aiso.hom ≫ op aiso.inv) y = y := by
            exact h2 ▸ ConcreteCategory.congr_hom (Mdec.val.map_id _) y
          exact (PresheafOfModules.map_comp_apply Mdec.val (op aiso.hom) (op aiso.inv) y).symm.trans step }
  have h4 : ∀ x, e4 (B)
        ((φ).val.app
          (op (sliceChartObj W (identityChart W.V))) x) =
      (φ).val.app (op W)
        (e4 (A) x) := by
    intro x
    have h2 := (φ).val.naturality
      (op aiso.inv)
    exact (ConcreteCategory.congr_hom h2 x).symm
  let eMtot := e1M.trans (e2M.trans (e3M.trans
    (e4 (A))))
  let eNtot := e1N.trans (e2N.trans (e3N.trans
    (e4 (B))))
  have hconj : ∀ x, eNtot (((restrictChartFunctor hY W).map
        (φ)).val.app
        (op (identityChart W.V)) x) =
      (φ).val.app (op W) (eMtot x) := by
    intro x
    show e4 (B)
        (e3N (e2N (e1N (((restrictChartFunctor hY W).map
          (φ)).val.app
          (op (identityChart W.V)) x)))) =
      (φ).val.app (op W)
        (e4 (A)
          (e3M (e2M (e1M x))))
    rw [h1, h2conj, h3]
    exact h4 _
  have hψ : Function.Bijective
      ((φ).val.app (op W)) := by
    have hfun : ⇑((φ).val.app (op W)) =
        ⇑eNtot ∘
          ⇑(((restrictChartFunctor hY W).map
            (φ)).val.app
            (op (identityChart W.V))) ∘ ⇑eMtot.symm := by
      funext y
      simp only [Function.comp_apply]
      conv_lhs => rw [← eMtot.apply_symm_apply y]
      exact (hconj (eMtot.symm y)).symm
    rw [hfun]
    exact eNtot.bijective.comp (h.comp eMtot.symm.bijective)
  exact hψ

namespace SimplicialSpaceEtaleSite

/-- A morphism of modules on the total étale site of `D` is bijective on sections over an
object `U` as soon as its chart restriction at `U` (restriction to the étale object `U`, the
inverse image along its étale chart `U.left → D_n`) is bijective on sections over the identity
chart of `U.left`: the chart restriction evaluated at the identity chart is the module at `U`. -/
@[blueprint "simplicial_chart_module_restriction_bijective"]
theorem chartModuleRestriction_bijective_app
    {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}} (U : SimplicialSpaceEtaleSite D)
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheaf D))} (φ : M ⟶ N)
    (h : Function.Bijective
      (((chartModuleRestriction U).map φ).val.app (op (identityChart U.obj.left)))) :
    Function.Bijective (φ.val.app (op U)) := by
  set W : AlgebraicSpaceEtaleObject
      (ofAlgSpace (D.obj U.obj.right)).toSchPseudofunctor :=
    ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
      (isEtaleSpaceHom_iff _).1 U.property⟩ with hWdef
  letI hDX : IsDeligneMumford (ofAlgSpace (D.obj U.obj.right)) :=
    algebraicSpace_isDeligneMumford _
  rw [chartModuleRestriction_eq] at h
  have h' : Function.Bijective (((restrictChartFunctor hDX W).map
      ((degreeModuleRestriction D U.obj.right).map φ)).val.app
      (op (identityChart U.obj.left))) := h
  have hψ := bijective_app_of_restrictChartFunctor_bijective_identityChart hDX W
    ((degreeModuleRestriction D U.obj.right).map φ) h'
  have hdegiff := (degreeModuleRestriction_map_val_app_bijective_iff U.obj.right φ W).mp hψ
  have hdeg : (degreeInclusion D U.obj.right).obj W = U := rfl
  rwa [hdeg] at hdegiff


end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
