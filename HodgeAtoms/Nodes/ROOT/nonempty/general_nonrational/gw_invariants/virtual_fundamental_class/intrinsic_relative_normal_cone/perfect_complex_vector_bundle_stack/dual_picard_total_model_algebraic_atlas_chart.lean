module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_isStack
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.smooth_atlas_from_family
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_fibre_essentially_small
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor_public.fiberedCategory_hasPseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.fibered_category_pseudofunctor
import Mathlib.CategoryTheory.EssentiallySmall
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_data
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import Mathlib.CategoryTheory.Whiskering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.lift_strong_trans_precompose_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.locally_small_stack_model_chart_equivalence_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_restricted_dual_arrow_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre_product_slice_quotient_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_picard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dual_picard_total_model_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_action_diagram_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.fwdFunctor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_truncation_quotient_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso

public section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

/-- Local algebraicity of the total model over a scheme chart on which the perfect complex has
a two-term presentation.  The 2-fibre product of the extended total model with the chart is an
algebraic stack. -/
@[blueprint "dual_picard_total_model_algebraic_atlas_chart"]
theorem dualPicardTotalModelAlgebraicAtlasChart
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hDM v)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hDM E)
    (G : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hStack : G.IsStack (Scheme.fppfTopology.over S))
    (π : G ⟶ F)
    (e : G.CoGrothendieck ≌ (dmStackDualPicard F hF hStk site hDM v E).CoGrothendieck)
    (hProj : Nonempty
      (e.functor ⋙ Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hDM v E) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map π))
    {V : Scheme.{0}}
    (vV : StackInGroupoids.Hom (schemeStack V) (StackOver.ofSlice F hF hStk).X)
    (hpres : HasLocalPresentation hDM E vV) :
    IsAlgebraicStack
      { toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.{1, 0}
          (StackOver.ofSliceMap hG hF hStack hStk π).left vV
        isGroupoid := twoFibreProduct_isGroupoid.{0, 1}
          (StackOver.ofSliceMap hG hF hStack hStk π).left vV
          (StackOver.ofSlice G hG hStack).X.isGroupoid (schemeStack V).isGroupoid
        isStack := haveI := (StackOver.ofSlice G hG hStack).X.isStack
          haveI := (StackOver.ofSlice F hF hStk).X.isStack
          haveI := (schemeStack V).isStack
          twoFibreProduct_isStack.{0, 1} Scheme.fppfTopology
            (StackOver.ofSliceMap hG hF hStack hStk π).left vV } := by
  -- Etale-chart core: over an etale chart carrying a two-term presentation, the
  -- derived-dual Picard stack is the translation quotient of the dual presentation
  -- (a quotient of total spaces of vector bundles by a smooth affine group scheme),
  -- and the total-category equivalence `e` transports that local model to `G`.
  -- Transport along `e` is assembled below; the remaining inputs are the Picard
  -- model on the slice and algebraicity of its fibre product over the chart.
  have hetale : ∀ {W : Scheme.{0}}
      (wW : StackInGroupoids.Hom (schemeStack W) (StackOver.ofSlice F hF hStk).X),
      IsRepresentableWith (HoldsViaSome @Etale) wW →
      HasLocalPresentation hDM E wW →
      IsAlgebraicStack (twoFibreProductStack
        (StackOver.ofSliceMap hG hF hStack hStk π).left wW) := by
    intro W wW hwW hpresW
    let P := dmStackDualPicard F hF hStk site hDM v E
    let pP : P.CoGrothendieck ⥤ Over S :=
      Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F
    have hdownFib : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤
        Pseudofunctor.CoGrothendieck F).IsFibered := by
      haveI : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤
          Pseudofunctor.CoGrothendieck F).Faithful := ⟨fun h => ULift.ext_iff.mpr h⟩
      apply Functor.IsFibered.of_exists_isStronglyCartesian
      intro a R f
      let φ : AsSmall.up.obj R ⟶ a := ⟨f⟩
      have hφmap : AsSmall.down.map φ = f := rfl
      haveI : AsSmall.down.IsHomLift f φ :=
        IsHomLift.of_fac' AsSmall.down f φ (AsSmall.up_obj_down.{0, 1, 1} R) rfl
          (by
            show AsSmall.down.map φ =
              eqToHom (show R = R from AsSmall.up_obj_down.{0, 1, 1} R) ≫ f ≫
                eqToHom (rfl : AsSmall.down.obj a = AsSmall.down.obj a).symm
            rw [eqToHom_refl _ (show R = R from AsSmall.up_obj_down.{0, 1, 1} R)]
            simp only [hφmap, eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl)
      refine ⟨AsSmall.up.obj R, φ, { universal_property' := ?_ }⟩
      intro a' g φ' hφ'
      let χ : a' ⟶ AsSmall.up.obj R := ⟨g⟩
      have hχmap : AsSmall.down.map χ = g := rfl
      have hχlift : AsSmall.down.IsHomLift g χ :=
        IsHomLift.of_fac' AsSmall.down g χ rfl (AsSmall.up_obj_down.{0, 1, 1} R)
          (by
            show AsSmall.down.map χ =
              eqToHom (rfl : AsSmall.down.obj a' = AsSmall.down.obj a') ≫ g ≫
                eqToHom (show R = R from (AsSmall.up_obj_down.{0, 1, 1} R).symm)
            rw [eqToHom_refl _ (show R = R from (AsSmall.up_obj_down.{0, 1, 1} R).symm)]
            simp only [hχmap, eqToHom_refl, Category.id_comp, Category.comp_id]
            rfl)
      refine ⟨χ, ⟨hχlift, ?_⟩, ?_⟩
      · apply AsSmall.down.map_injective
        have hfac' := IsHomLift.fac' AsSmall.down (g ≫ f) φ'
        rw [AsSmall.down.map_comp, hχmap, hφmap, hfac',
          eqToHom_refl _ (IsHomLift.domain_eq AsSmall.down (g ≫ f) φ'),
          eqToHom_refl _ (IsHomLift.codomain_eq AsSmall.down (g ≫ f) φ').symm,
          Category.id_comp, Category.comp_id]
        rfl
      · intro τ hτ
        haveI := hτ.1
        apply AsSmall.down.map_injective
        have hfac' := IsHomLift.fac' AsSmall.down g τ
        rw [hχmap, hfac', eqToHom_refl _ (IsHomLift.domain_eq AsSmall.down g τ)]
        show 𝟙 _ ≫ g ≫
            eqToHom (show R = R from (IsHomLift.codomain_eq AsSmall.down g τ).symm) = g
        rw [eqToHom_refl _ (show R = R from (IsHomLift.codomain_eq AsSmall.down g τ).symm)]
        simp
    haveI : pP.IsFibered := by
      letI := hdownFib
      haveI : (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F).IsFibered :=
        isFibered_comp _ _
      exact isFibered_comp _ _
    have hfibre : ∀ U : Over S, EssentiallySmall.{0} (pP.Fiber U) :=
      fun U => dualPicardFibreEssentiallySmall F hF hStk site hDM v E hE U
    obtain ⟨E₁, _, p₁, e₁, hp₁fib, hloc₁, he₁⟩ := fiberedCategory_smallTotalModel hfibre
    haveI := hp₁fib
    obtain ⟨P', eP', heP'⟩ := fiberedCategory_hasPseudofunctor p₁ hloc₁
    let e' : P'.CoGrothendieck ≌ P.CoGrothendieck := eP'.trans e₁
    have he' : e'.functor ⋙ pP = Pseudofunctor.CoGrothendieck.forget P' := by
      show (eP'.functor ⋙ e₁.functor) ⋙ pP =
        Pseudofunctor.CoGrothendieck.forget P'
      exact (Functor.assoc eP'.functor e₁.functor pP).trans
        ((congrArg (fun x : E₁ ⥤ Over S => eP'.functor ⋙ x) he₁).trans heP')
    obtain ⟨hPgroupoid, hPstack⟩ := dualPicardTotalModelPicard F hF hStk site hDM v E
    obtain ⟨hP'grp, hP'stk⟩ := dualPicardTotalModelProperties F hF hStk site hDM v E P' e' he'
      hPgroupoid hPstack
    obtain ⟨πP', eπ, hπcond⟩ := strongTrans_of_fibredFunctor (F := P') (H := F) (fun U => hF U)
      (e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down))
      (eqToIso (show (e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget P ⋙
          AsSmall.down)) ⋙ Pseudofunctor.CoGrothendieck.forget F =
        Pseudofunctor.CoGrothendieck.forget P' from he'))
    obtain ⟨hProj'⟩ := hProj
    have hmapπforget : Pseudofunctor.CoGrothendieck.map π ⋙
        Pseudofunctor.CoGrothendieck.forget F =
      Pseudofunctor.CoGrothendieck.forget G := rfl
    set h1α : e'.symm.functor ⋙ Pseudofunctor.CoGrothendieck.forget P' ≅
        Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F :=
      (eqToIso (by rw [← he', Functor.assoc] :
        e'.symm.functor ⋙ Pseudofunctor.CoGrothendieck.forget P' =
          (e'.symm.functor ⋙ e'.functor) ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙
            AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F)).trans
        (Functor.isoWhiskerRight e'.counitIso _) with hh1αdef
    obtain ⟨α, eα, hαcond⟩ := strongTrans_of_fibredFunctor hP'grp
      (e.functor ⋙ e'.symm.functor)
      ((eqToIso (Functor.assoc e.functor e'.symm.functor
          (Pseudofunctor.CoGrothendieck.forget P'))).trans
        ((Functor.isoWhiskerLeft e.functor h1α).trans
          ((Functor.isoWhiskerRight hProj' (Pseudofunctor.CoGrothendieck.forget F)).trans
            (eqToIso hmapπforget))))
    have hmapEq : ∀ {U : (Over S)ᵒᵖ} {x y : G.obj ⟨U⟩} (ψ : x ⟶ y),
        (Pseudofunctor.CoGrothendieck.map α).map
            ((Pseudofunctor.CoGrothendieck.ι G U.unop).map ψ) =
          (Pseudofunctor.CoGrothendieck.ι P' U.unop).map ((α.app ⟨U⟩).toFunctor.map ψ) := by
      intro U x y ψ
      ext
      · rfl
      · change ((α.app ⟨op U.unop⟩).toFunctor.map
            (ψ ≫ (G.mapId ⟨op U.unop⟩).inv.toNatTrans.app y) ≫
              (α.naturality (𝟙 U.unop).op.toLoc).hom.toNatTrans.app y) = _
        simp [Pseudofunctor.StrongTrans.naturality_id_hom_app, Cat.Hom.comp_toFunctor,
          ← Functor.map_comp_assoc]
        exact (Category.comp_id _).symm.trans (congrArg _ (eqToHom_refl _ _).symm)
    haveI hmapαEqv : (Pseudofunctor.CoGrothendieck.map α).IsEquivalence :=
      Functor.isEquivalence_of_iso eα.symm
    have hαfib : ∀ U : (Over S)ᵒᵖ, (α.app ⟨U⟩).toFunctor.IsEquivalence := by
      intro U
      haveI : IsGroupoid (G.obj ⟨U⟩) := hG U
      haveI : IsGroupoid (P'.obj ⟨U⟩) := hP'grp U
      haveI : (Pseudofunctor.CoGrothendieck.ι G U.unop).Faithful :=
        ⟨fun {x y} {f g} h => by
          have hf := Pseudofunctor.CoGrothendieck.Hom.congr h
          change f ≫ (G.mapId ⟨op U.unop⟩).inv.toNatTrans.app y =
            (g ≫ (G.mapId ⟨op U.unop⟩).inv.toNatTrans.app y) ≫ eqToHom _ at hf
          exact (cancel_mono ((G.mapId ⟨op U.unop⟩).inv.toNatTrans.app y)).mp (by
            convert hf using 1
            exact (Category.comp_id _).symm.trans
              (congrArg (fun f => (g ≫ (G.mapId ⟨op U.unop⟩).inv.toNatTrans.app y) ≫ f)
                (eqToHom_refl ((G.map (𝟙 U.unop).op.toLoc).toFunctor.obj y) _).symm))⟩
      haveI : (α.app ⟨U⟩).toFunctor.Faithful := by
        refine ⟨fun {x y} {f g} hfg => ?_⟩
        have h1 : (Pseudofunctor.CoGrothendieck.ι P' U.unop).map
            ((α.app ⟨U⟩).toFunctor.map f) =
          (Pseudofunctor.CoGrothendieck.ι P' U.unop).map
            ((α.app ⟨U⟩).toFunctor.map g) := congrArg _ hfg
        rw [← hmapEq, ← hmapEq] at h1
        have h2 := (inferInstance :
          (Pseudofunctor.CoGrothendieck.map α).Faithful).map_injective h1
        exact (inferInstance :
          (Pseudofunctor.CoGrothendieck.ι G U.unop).Faithful).map_injective h2
      haveI : (α.app ⟨U⟩).toFunctor.Full := by
        refine ⟨fun {x y} ψ => ?_⟩
        obtain ⟨θ, hθ⟩ := (Pseudofunctor.CoGrothendieck.map α).map_surjective
          (X := (Pseudofunctor.CoGrothendieck.ι G U.unop).obj x)
          (Y := (Pseudofunctor.CoGrothendieck.ι G U.unop).obj y)
          ((Pseudofunctor.CoGrothendieck.ι P' U.unop).map ψ)
        have hθbase : θ.base = 𝟙 U.unop :=
          congrArg Pseudofunctor.CoGrothendieck.Hom.base hθ
        set θ' : x ⟶ y := θ.fiber ≫ eqToHom (congrArg
            (fun b => (G.map b.op.toLoc).toFunctor.obj y) hθbase) ≫
          (G.mapId ⟨op U.unop⟩).hom.toNatTrans.app y with hθ'def
        refine ⟨θ', ?_⟩
        have hιθ : (Pseudofunctor.CoGrothendieck.ι G U.unop).map θ' = θ := by
          ext
          · exact congrArg Over.Hom.left hθbase.symm
          · simp only [hθ'def, Pseudofunctor.CoGrothendieck.ι_map_fiber]
            exact (Category.assoc _ _ _).trans
              ((congrArg _ (Category.assoc _ _ _)).trans
                ((congrArg _ (congrArg₂ _ rfl (congrArg (fun α => α.toNatTrans.app y)
                    (Iso.hom_inv_id (G.mapId ⟨op U.unop⟩))))).trans
                  ((Category.assoc _ _ _).symm.trans (Category.comp_id _))))
        have e1 : (Pseudofunctor.CoGrothendieck.ι P' U.unop).map
              ((α.app ⟨U⟩).toFunctor.map θ') =
            (Pseudofunctor.CoGrothendieck.ι P' U.unop).map ψ :=
          (hmapEq θ').symm.trans ((congrArg _ hιθ).trans hθ)
        have e2 := Pseudofunctor.CoGrothendieck.Hom.congr e1
        simp only [Pseudofunctor.CoGrothendieck.ι_map_fiber] at e2
        exact (cancel_mono ((P'.mapId ⟨op U.unop⟩).inv.toNatTrans.app
          ((α.app ⟨U⟩).toFunctor.obj y))).mp (e2.trans
          ((Category.comp_id _).symm.trans (congrArg _ (eqToHom_refl _ _).symm)).symm)
      haveI : (α.app ⟨U⟩).toFunctor.EssSurj := by
        refine ⟨fun y => ?_⟩
        let x := (Pseudofunctor.CoGrothendieck.map α).objPreimage
          ((Pseudofunctor.CoGrothendieck.ι P' U.unop).obj y)
        let φ := (Pseudofunctor.CoGrothendieck.map α).objObjPreimageIso
          ((Pseudofunctor.CoGrothendieck.ι P' U.unop).obj y)
        haveI : IsGroupoid (P'.obj ⟨op x.base⟩) := hP'grp (op x.base)
        haveI : IsGroupoid (G.obj ⟨op x.base⟩) := hG (op x.base)
        let jb : x.base ≅ U.unop := (Pseudofunctor.CoGrothendieck.forget P').mapIso φ
        have hjb : jb.hom = φ.hom.base := rfl
        show ∃ X, Nonempty (((α.app ⟨U⟩).toFunctor).obj X ≅ y)
        refine ⟨(G.map jb.inv.op.toLoc).toFunctor.obj x.fiber, ⟨?_⟩⟩
        haveI : IsGroupoid (P'.obj ⟨op U.unop⟩) := hP'grp _
        haveI : IsGroupoid
            (P'.obj ⟨op ((Pseudofunctor.CoGrothendieck.map α).obj x).base⟩) := hP'grp _
        have hnat : ((α.app ⟨U⟩).toFunctor).obj
              ((G.map jb.inv.op.toLoc).toFunctor.obj x.fiber) ≅
            (P'.map jb.inv.op.toLoc).toFunctor.obj
              (((Pseudofunctor.CoGrothendieck.map α).obj x).fiber) :=
          @asIso _ _ _ _
            ((α.naturality jb.inv.op.toLoc).hom.toNatTrans.app x.fiber)
            (IsGroupoid.all_isIso _)
        have hfib : (((Pseudofunctor.CoGrothendieck.map α).obj x).fiber) ≅
            (P'.map jb.hom.op.toLoc).toFunctor.obj y :=
          @asIso _ _ _ _ φ.hom.fiber (IsGroupoid.all_isIso _)
        have hcomp : (P'.map jb.inv.op.toLoc).toFunctor.obj
              ((P'.map jb.hom.op.toLoc).toFunctor.obj y) ≅ y := by
          have h1 : jb.hom.op.toLoc ≫ jb.inv.op.toLoc =
              𝟙 (LocallyDiscrete.mk (Opposite.op U.unop)) :=
            congrArg Quiver.Hom.toLoc (by
              rw [← CategoryTheory.op_comp, Iso.inv_hom_id, CategoryTheory.op_id] :
                jb.hom.op ≫ jb.inv.op = 𝟙 (Opposite.op U.unop))
          haveI : IsIso (((P'.mapComp' jb.hom.op.toLoc jb.inv.op.toLoc
                (𝟙 (LocallyDiscrete.mk (Opposite.op U.unop))) h1).inv.toNatTrans.app y) ≫
              (P'.mapId ⟨op U.unop⟩).hom.toNatTrans.app y) :=
            IsGroupoid.all_isIso _
          exact asIso (((P'.mapComp' jb.hom.op.toLoc jb.inv.op.toLoc
                (𝟙 (LocallyDiscrete.mk (Opposite.op U.unop))) h1).inv.toNatTrans.app y) ≫
              (P'.mapId ⟨op U.unop⟩).hom.toNatTrans.app y)
        exact hnat.trans ((P'.map jb.inv.op.toLoc).toFunctor.mapIso hfib |>.trans hcomp)
      exact {}
    let αext : (StackOver.ofSlice G hG hStack).X.toSchPseudofunctor ⟶
        (StackOver.ofSlice P' hP'grp hP'stk).X.toSchPseudofunctor :=
      (StackOver.ofSliceMap hG hP'grp hStack hP'stk α).left
    let πPext := (StackOver.ofSliceMap hP'grp hF hP'stk hStk πP').left
    let πGext := (StackOver.ofSliceMap hG hF hStack hStk π).left
    have hFibP : IsAlgebraicStack (twoFibreProductStack πPext wW) := by
      -- M3 setup: `P` unfolds to the abelian quotient of the good-truncation
      -- arrow of a cochain representative of the forgotten derived dual.
      -- Take the chart point `YW` of `wW` in the big flat site and restrict
      -- the quotient to the slice over `YW`. Remaining steps, in order:
      -- arrow identification with the FLF dual presentation over `W`
      -- (needs chartMap/beta data for the arbitrary ringed morphism `v`),
      -- site transport `Over YW` to `Over W`, fibre equivalence assembly
      -- along `e'`, and torsor representability identifying the result with
      -- `quotientSlice` of the total spaces (algebraic by
      -- `quotientStackByGroupScheme_isArtin`).
      set Jflat := FlatTopology(F, site) with hJflat
      set dualC := (DmStackDualComplex F hF hStk site hDM v
        (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E) with hdualC
      set Krep : CochainComplex (Sheaf Jflat AddCommGrpCat.{1}) ℤ :=
        cast (by congr 1 <;> exact Subsingleton.elim _ _)
          ((DerivedCategory.Q (C := Sheaf Jflat AddCommGrpCat.{1})).objPreimage
            ((SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))).mapDerivedCategory.obj
              dualC)) with hKrep
      set arr := (goodTruncationArrow _).obj Krep with harr
      set xW := (wW.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ with hxW
      obtain ⟨cW, yW, hyW⟩ : ∃ (c : W ⟶ S) (y : F.obj ⟨op (Over.mk c)⟩),
          Nonempty (xW ≅ (inclFibre (F := F) W c).obj y) :=
        ⟨HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g xW,
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq xW).symm ▸
            xW.1.fiber,
          ⟨eqToIso
            (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta xW).symm⟩⟩
      set YW : AsSmall.{1} F.CoGrothendieck :=
        AsSmall.up.obj ⟨Over.mk cW, yW⟩ with hYW
      obtain ⟨ηYW, hηYW⟩ := HodgeAtoms.Stack.abelianQuotientStack_sliceRestriction
        Jflat arr.left arr.right arr.hom YW
      obtain ⟨θ, hθbase, hθfiber, hθmu, QW, hQWgrp, hQWstk, hcoh, ⟨eC⟩⟩ :=
        chartFibreProduct_sliceQuotient_equivalence F hF hStk site hDM v E
          P' hP'grp hP'stk πP' e' he' eπ hπcond wW cW yW hyW Krep hKrep
      obtain ⟨G₀, G₁, hG₀, hG₁, d, ⟨_isoB⟩, _⟩ :=
        chartRestrictedDualArrow_realized F hF hStk site hDM v hv E wW hwW cW yW hyW hpresW
          Krep hKrep
      -- The restricted dual is now identified only at derived level (the truncation
      -- arrow of a representative is not a derived invariant), so the algebraicity
      -- of the quotient of the restricted truncation arrow must go through the
      -- equivalence of quotient stacks of quasi-isomorphic two-term complexes
      -- instead of the arrow isomorphism used here before.
      have hAlg : IsAlgebraicStack (StackOver.ofSlice QW hQWgrp hQWstk).X :=
        chartTruncationQuotient_isAlgebraicStack F hF hStk site cW yW θ hθbase hθfiber hθmu
          G₀ G₁ hG₀ hG₁ d QW hQWgrp hQWstk Krep _isoB
          (goodTruncationArrowMapIso
            (FlatTopology(F, site).overPullback AddCommGrpCat.{1} YW) Krep)
          hcoh
      exact (isArtinStack_equivalence_invariant eC).mpr hAlg
    haveI : ∀ a, ((liftStrongTrans αext).app a).toFunctor.IsEquivalence :=
      fun a => by
        haveI : (αext.app a).toFunctor.IsEquivalence :=
          (StackInGroupoids.Hom.isFiberwiseEquiv_iff αext).mp
            (StackOver.ofSliceMap_isFiberwiseEquiv hG hP'grp hStack hP'stk α
              (fun U => hαfib (op U))) a.as.unop
        rw [liftStrongTrans_app, catULift_map_toFunctor]
        exact ((ULiftHom.equiv.symm.trans
          (αext.app a).toFunctor.asEquivalence).trans
            ULiftHom.equiv).isEquivalence_functor
    have hliftcomp : ∀ {F₀ G₀ H₀ : SchPseudofunctor.{0}} (η : F₀ ⟶ G₀) (θ : G₀ ⟶ H₀),
        ∃ i : liftStrongTrans.{1} η ≫ liftStrongTrans.{1} θ ≅
            liftStrongTrans.{1} (η ≫ θ),
          ∀ (S : Scheme.{0}) (z : (F₀.comp catULift.{1}).obj ⟨op S⟩),
            (i.hom.as.app ⟨op S⟩).toNatTrans.app z = 𝟙 _ := by
      intro F₀ G₀ H₀ η θ
      let θ' : (liftStrongTrans.{1} η ≫ liftStrongTrans.{1} θ) ≫
            𝟙 (H₀.comp catULift.{1}) ≅
          liftStrongTrans.{1} (η ≫ θ) :=
        Classical.choose (liftStrongTrans_precompose_comparison η θ
          (liftStrongTrans.{1} θ) (𝟙 (H₀.comp catULift.{1})) (Bicategory.rightUnitor _))
      refine ⟨(Bicategory.rightUnitor _).symm.trans θ', fun S z => ?_⟩
      have hspec := Classical.choose_spec (liftStrongTrans_precompose_comparison η θ
        (liftStrongTrans.{1} θ) (𝟙 (H₀.comp catULift.{1})) (Bicategory.rightUnitor _)) ⟨op S⟩ z
      rw [Iso.trans_hom]
      show ((Bicategory.rightUnitor (liftStrongTrans.{1} η ≫
          liftStrongTrans.{1} θ)).symm.hom.as.app ⟨op S⟩).toNatTrans.app z ≫
          (θ'.hom.as.app ⟨op S⟩).toNatTrans.app z = 𝟙 _
      rw [hspec]
      simp only [Iso.symm_hom, Pseudofunctor.StrongTrans.rightUnitor_inv_as_app,
        Pseudofunctor.StrongTrans.rightUnitor_hom_as_app, Cat.Hom.toNatTrans_id,
        Cat.rightUnitor_hom_app, Cat.rightUnitor_inv_app, NatTrans.id_app, Category.id_comp,
        eqToHom_refl, Functor.id_obj]
      exact (Category.id_comp _).trans
        ((Cat.rightUnitor_hom_app _ _).trans (eqToHom_refl _ _))
    let eαext := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (liftStrongTrans αext)
    set eSlice : Pseudofunctor.CoGrothendieck.map α ⋙
        Pseudofunctor.CoGrothendieck.map πP' ≅
        Pseudofunctor.CoGrothendieck.map π :=
      (Functor.isoWhiskerRight eα _).trans
        ((Functor.isoWhiskerLeft _ eπ).trans
          ((Functor.associator e.functor e'.symm.functor
              (e'.functor ⋙ (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down))).trans
            ((Functor.isoWhiskerLeft e.functor
                (Functor.associator e'.symm.functor e'.functor
                  (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down)).symm).trans
              ((Functor.isoWhiskerLeft e.functor
                  (Functor.isoWhiskerRight e'.counitIso _)).trans
                ((Functor.isoWhiskerLeft e.functor (Functor.leftUnitor _)).trans
                  hProj'))))) with heSliceDef
    have heSlice : ∀ x : G.CoGrothendieck,
        (Pseudofunctor.CoGrothendieck.forget F).map (eSlice.hom.app x) = 𝟙 x.base := by
      intro x
      have hπ : (Pseudofunctor.CoGrothendieck.forget F).map
            (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
          eqToHom (Functor.congr_obj (show (e'.functor ⋙
              (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down)) ⋙
              Pseudofunctor.CoGrothendieck.forget F =
            Pseudofunctor.CoGrothendieck.forget P' from he')
            ((e.functor ⋙ e'.symm.functor).obj x)) =
          𝟙 ((e.functor ⋙ e'.symm.functor).obj x).base := by
        simpa only [CategoryTheory.eqToIso.hom, eqToHom_app] using
          hπcond ((e.functor ⋙ e'.symm.functor).obj x)
      have step1 : (Pseudofunctor.CoGrothendieck.forget F).map (eSlice.hom.app x) =
          (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                  (((e.functor ⋙ e'.symm.functor) ⋙ e'.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                  ((e'.symm.functor ⋙ e'.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj
                    (e.functor.obj x))) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                    ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj
                      (e.functor.obj x))) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) := by
            simp only [heSliceDef, NatTrans.comp_app, Iso.trans_hom, Functor.map_comp,
              Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
              Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
              Functor.associator_inv_app, Functor.leftUnitor_hom_app, Iso.symm_hom,
              ← Functor.comp_map, Pseudofunctor.CoGrothendieck.map_comp_forget,
              Category.assoc]
            rfl
      have step2 : (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                  (((e.functor ⋙ e'.symm.functor) ⋙ e'.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                  ((e'.symm.functor ⋙ e'.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj
                    (e.functor.obj x))) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (𝟙
                    ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down).obj
                      (e.functor.obj x))) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) =
          (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) := by
            exact congrArg₂ _ rfl (congrArg₂ _ rfl
              ((congrArg₂ _ (CategoryTheory.Functor.map_id _ _)
                ((congrArg₂ _ (CategoryTheory.Functor.map_id _ _)
                  (congrArg₂ _ rfl ((congrArg₂ _ (CategoryTheory.Functor.map_id _ _) rfl).trans
                    (Category.id_comp _)))).trans (Category.id_comp _))).trans
                (Category.id_comp _)))
      have step3 : (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) =
          (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                eqToHom (Functor.congr_obj (show (e'.functor ⋙
                    (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down)) ⋙
                    Pseudofunctor.CoGrothendieck.forget F =
                  Pseudofunctor.CoGrothendieck.forget P' from he')
                  ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                eqToHom (Functor.congr_obj (show e'.symm.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P' =
                  (e'.symm.functor ⋙ e'.functor) ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
                    Pseudofunctor.CoGrothendieck.forget F from by
                    rw [← he', Functor.assoc]) (e.functor.obj x)) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) ≫
                  eqToHom (Functor.congr_obj hmapπforget x) := by
            have heq2 : eqToHom (Functor.congr_obj hmapπforget x) =
                𝟙 ((Pseudofunctor.CoGrothendieck.map π ⋙
                  Pseudofunctor.CoGrothendieck.forget F).obj x) := eqToHom_refl _ _
            simp only [eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
              Category.comp_id, Pseudofunctor.CoGrothendieck.map_comp_forget, heq2]
            exact (Category.comp_id _).symm
      have step4 : (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              (Pseudofunctor.CoGrothendieck.forget F).map
                (eπ.hom.app ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                eqToHom (Functor.congr_obj (show (e'.functor ⋙
                    (Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down)) ⋙
                    Pseudofunctor.CoGrothendieck.forget F =
                  Pseudofunctor.CoGrothendieck.forget P' from he')
                  ((e.functor ⋙ e'.symm.functor).obj x)) ≫
                eqToHom (Functor.congr_obj (show e'.symm.functor ⋙
                    Pseudofunctor.CoGrothendieck.forget P' =
                  (e'.symm.functor ⋙ e'.functor) ⋙
                    Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
                    Pseudofunctor.CoGrothendieck.forget F from by
                    rw [← he', Functor.assoc]) (e.functor.obj x)) ≫
                ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                  Pseudofunctor.CoGrothendieck.forget F).map
                  (e'.counitIso.hom.app (e.functor.obj x)) ≫
                  (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) ≫
                  eqToHom (Functor.congr_obj hmapπforget x) =
          (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              eqToHom (Functor.congr_obj (show e'.symm.functor ⋙
                  Pseudofunctor.CoGrothendieck.forget P' =
                (e'.symm.functor ⋙ e'.functor) ⋙
                  Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
                  Pseudofunctor.CoGrothendieck.forget F from by
                  rw [← he', Functor.assoc]) (e.functor.obj x)) ≫
              ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                Pseudofunctor.CoGrothendieck.forget F).map
                (e'.counitIso.hom.app (e.functor.obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) ≫
                eqToHom (Functor.congr_obj hmapπforget x) := by
            exact congrArg _
              ((Category.assoc _ _ _).symm.trans
                ((congrArg₂ _ hπ rfl).trans (Category.id_comp _)))
      have step5 : (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              eqToHom (Functor.congr_obj (show e'.symm.functor ⋙
                  Pseudofunctor.CoGrothendieck.forget P' =
                (e'.symm.functor ⋙ e'.functor) ⋙
                  Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down ⋙
                  Pseudofunctor.CoGrothendieck.forget F from by
                  rw [← he', Functor.assoc]) (e.functor.obj x)) ≫
              ((Pseudofunctor.CoGrothendieck.forget P ⋙ AsSmall.down) ⋙
                Pseudofunctor.CoGrothendieck.forget F).map
                (e'.counitIso.hom.app (e.functor.obj x)) ≫
                (Pseudofunctor.CoGrothendieck.forget F).map (hProj'.hom.app x) ≫
                eqToHom (Functor.congr_obj hmapπforget x) =
          (Pseudofunctor.CoGrothendieck.forget P').map (eα.hom.app x) ≫
              ((eqToIso (Functor.assoc e.functor e'.symm.functor
                  (Pseudofunctor.CoGrothendieck.forget P'))).trans
                ((Functor.isoWhiskerLeft e.functor h1α).trans
                  ((Functor.isoWhiskerRight hProj'
                      (Pseudofunctor.CoGrothendieck.forget F)).trans
                    (eqToIso hmapπforget)))).hom.app x := by
            simp only [hh1αdef, NatTrans.comp_app, Iso.trans_hom,
              Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
              Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
              CategoryTheory.eqToIso.hom, eqToHom_app, ← Functor.comp_map, Category.assoc,
              NatTrans.id_app, Category.id_comp, eqToHom_refl, Functor.assoc]
      exact step1.trans (step2.trans (step3.trans (step4.trans
        (step5.trans (hαcond x)))))
    have hcomp : αext ≫ πPext ≅ πGext :=
      StackOver.ofSliceMapComp hG hP'grp hF hStack hP'stk hStk α πP' π eSlice heSlice
    obtain ⟨eqv⟩ := locallySmallModel_chartEquivalenceTransport
      (X := (StackOver.ofSlice F hF hStk).X)
      (I := Unit) (V := fun _ => W) (v := fun _ => wW)
      (E := (StackOver.ofSlice P' hP'grp hP'stk).X.toSchPseudofunctor.comp catULift.{1})
      (π := liftStrongTrans πPext)
      (A := fun _ => twoFibreProductStack πPext wW)
      (a := fun _ => liftStrongTrans (TauCeti.Stack.twoFiberProduct.fst πPext wW))
      (b := fun _ => liftStrongTrans (TauCeti.Stack.twoFiberProduct.snd πPext wW))
      (θ := fun _ => (Classical.choose (hliftcomp _ _)).trans ((liftStrongTransIso (TauCeti.Stack.twoFiberProduct.iso πPext wW)).trans (Classical.choose (hliftcomp _ _)).symm))
      (hcart := fun _ S => by
        have hl1spec := Classical.choose_spec
          (hliftcomp (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext) S
        have hl2spec := Classical.choose_spec
          (hliftcomp (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW) S
        set θ' : (liftStrongTrans (TauCeti.Stack.twoFiberProduct.fst πPext wW) ≫
              liftStrongTrans πPext) ≅
            (liftStrongTrans (TauCeti.Stack.twoFiberProduct.snd πPext wW) ≫
              liftStrongTrans wW) :=
          (Classical.choose (hliftcomp _ _)).trans
            ((liftStrongTransIso (TauCeti.Stack.twoFiberProduct.iso πPext wW)).trans
              (Classical.choose (hliftcomp _ _)).symm) with hθ'def
        have hθcomp : ∀ U : ((twoFibreProductStack πPext wW).toSchPseudofunctor.comp
              catULift.{1}).obj ⟨op S⟩,
            (θ'.hom.as.app ⟨op S⟩).toNatTrans.app U =
              ULift.up ((ULiftHom.objDown.{1, 0} U).iso.hom) := by
          intro U
          have hinv2 : ((Classical.choose (hliftcomp
                (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)).inv.as.app
                ⟨op S⟩).toNatTrans.app U = 𝟙 _ := by
            have h : ((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)).inv.as.app
                  ⟨op S⟩).toNatTrans.app U ≫
                ((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)).hom.as.app
                  ⟨op S⟩).toNatTrans.app U = 𝟙 _ :=
              congrArg (fun α => (α.as.app ⟨op S⟩).toNatTrans.app U)
                (Iso.inv_hom_id (Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)))
            simp only [hl2spec U] at h
            exact (Category.comp_id _).symm.trans h
          apply ULift.down_injective
          simp only [hθ'def, ULiftHom.down_map, Cat.Hom.toNatIso_hom,
            Pseudofunctor.StrongTrans.isoApp_hom, Iso.trans_hom, Iso.symm_hom,
            Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom.toNatTrans_comp]
          show (((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)).hom.as.app
                ⟨op S⟩).toNatTrans.app U).down ≫
              ((((liftStrongTransIso (TauCeti.Stack.twoFiberProduct.iso πPext wW)).hom.as.app
                ⟨op S⟩).toNatTrans.app U).down ≫
              (((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)).inv.as.app
                ⟨op S⟩).toNatTrans.app U).down) =
            ((ULiftHom.objDown.{1, 0} U).iso.hom)
          rw [hl1spec U, hinv2]
          exact ((Category.id_comp _).trans
            (congrArg₂ _ (liftStrongTransIso_hom_app_down
              (α := TauCeti.Stack.twoFiberProduct.iso πPext wW) (t := ⟨op S⟩)
              (x := ULiftHom.objDown.{1, 0} U)) rfl)).trans (Category.comp_id _)
        have hθcompInv : ∀ U : ((twoFibreProductStack πPext wW).toSchPseudofunctor.comp
              catULift.{1}).obj ⟨op S⟩,
            (θ'.inv.as.app ⟨op S⟩).toNatTrans.app U =
              ULift.up ((ULiftHom.objDown.{1, 0} U).iso.inv) := by
          intro U
          have hinv1 : ((Classical.choose (hliftcomp
                (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)).inv.as.app
                ⟨op S⟩).toNatTrans.app U = 𝟙 _ := by
            have h : ((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)).inv.as.app
                  ⟨op S⟩).toNatTrans.app U ≫
                ((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)).hom.as.app
                  ⟨op S⟩).toNatTrans.app U = 𝟙 _ :=
              congrArg (fun α => (α.as.app ⟨op S⟩).toNatTrans.app U)
                (Iso.inv_hom_id (Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)))
            simp only [hl1spec U] at h
            exact (Category.comp_id _).symm.trans h
          apply ULift.down_injective
          simp only [hθ'def, ULiftHom.down_map, Cat.Hom.toNatIso_inv,
            Pseudofunctor.StrongTrans.isoApp_inv, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
            Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom.toNatTrans_comp]
          show ((((Classical.choose (hliftcomp
                  (TauCeti.Stack.twoFiberProduct.snd πPext wW) wW)).hom.as.app
                ⟨op S⟩).toNatTrans.app U).down ≫
              (((liftStrongTransIso (TauCeti.Stack.twoFiberProduct.iso πPext wW)).inv.as.app
                ⟨op S⟩).toNatTrans.app U).down) ≫
            (((Classical.choose (hliftcomp
                (TauCeti.Stack.twoFiberProduct.fst πPext wW) πPext)).inv.as.app
              ⟨op S⟩).toNatTrans.app U).down = ((ULiftHom.objDown.{1, 0} U).iso.inv)
          rw [hl2spec U, hinv1]
          exact ((congrArg₂ _ (Category.id_comp _) rfl).trans
            (congrArg₂ _ (liftStrongTransIso_inv_app_down
              (α := TauCeti.Stack.twoFiberProduct.iso πPext wW) (t := ⟨op S⟩)
              (x := ULiftHom.objDown.{1, 0} U)) rfl)).trans (Category.comp_id _)
        refine ⟨⟨fun {U₁ U₂ ψ₁ ψ₂} h => ?_⟩, ⟨fun {U₁ U₂} ψ => ?_⟩, ⟨fun Y => ?_⟩⟩
        · have hψ : ψ₁.down = ψ₂.down := by
            apply Limits.CategoricalPullback.hom_ext
            · have hf := congrArg (fun μ => μ.fst) h
              simp only [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst] at hf
              have e1 : ((liftStrongTrans (TauCeti.Stack.twoFiberProduct.fst πPext wW)).app
                    ⟨op S⟩).toFunctor.map ψ₁ =
                  ULift.up (((TauCeti.Stack.twoFiberProduct.fst πPext wW).app
                    ⟨op S⟩).toFunctor.map ψ₁.down) := by
                exact catULift_map_map _ _
              have e2 : ((liftStrongTrans (TauCeti.Stack.twoFiberProduct.fst πPext wW)).app
                    ⟨op S⟩).toFunctor.map ψ₂ =
                  ULift.up (((TauCeti.Stack.twoFiberProduct.fst πPext wW).app
                    ⟨op S⟩).toFunctor.map ψ₂.down) := by
                exact catULift_map_map _ _
              exact (congrArg ULift.down e1).symm.trans
                ((congrArg ULift.down hf).trans (congrArg ULift.down e2))
            · have hs := congrArg (fun μ => μ.snd) h
              simp only [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd] at hs
              have e1 : ((liftStrongTrans (TauCeti.Stack.twoFiberProduct.snd πPext wW)).app
                    ⟨op S⟩).toFunctor.map ψ₁ =
                  ULift.up (((TauCeti.Stack.twoFiberProduct.snd πPext wW).app
                    ⟨op S⟩).toFunctor.map ψ₁.down) := by
                exact catULift_map_map _ _
              have e2 : ((liftStrongTrans (TauCeti.Stack.twoFiberProduct.snd πPext wW)).app
                    ⟨op S⟩).toFunctor.map ψ₂ =
                  ULift.up (((TauCeti.Stack.twoFiberProduct.snd πPext wW).app
                    ⟨op S⟩).toFunctor.map ψ₂.down) := by
                exact catULift_map_map _ _
              exact (congrArg ULift.down e1).symm.trans
                ((congrArg ULift.down hs).trans (congrArg ULift.down e2))
          exact ULift.down_injective hψ
        · obtain ⟨p, q, hψeq⟩ := ψ
          refine ⟨ULift.up ⟨p.down, q.down, ?_⟩, ?_⟩
          · have e1 : ((liftStrongTrans πPext).app ⟨op S⟩).toFunctor.map p =
                ULift.up ((πPext.app ⟨op S⟩).toFunctor.map p.down) := by
              exact catULift_map_map _ _
            have e2 : ((liftStrongTrans wW).app ⟨op S⟩).toFunctor.map q =
                ULift.up ((wW.app ⟨op S⟩).toFunctor.map q.down) := by
              exact catULift_map_map _ _
            rw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
              Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom] at hψeq
            dsimp only at hψeq
            have hψeq2 : ((liftStrongTrans πPext).app ⟨op S⟩).toFunctor.map p ≫
                  (θ'.hom.as.app ⟨op S⟩).toNatTrans.app U₂ =
                (θ'.hom.as.app ⟨op S⟩).toNatTrans.app U₁ ≫
                  ((liftStrongTrans wW).app ⟨op S⟩).toFunctor.map q := by
              rw [← Pseudofunctor.StrongTrans.isoApp_hom, ← Cat.Hom.toNatIso_hom]
              exact hψeq
            exact ((congrArg₂ _ (congrArg ULift.down e1) (congrArg ULift.down (hθcomp U₂))).symm.trans
              ((congrArg ULift.down hψeq2).trans
                (congrArg₂ CategoryTheory.CategoryStruct.comp (congrArg ULift.down (hθcomp U₁)) (congrArg ULift.down e2))))
          · apply Limits.CategoricalPullback.hom_ext <;>
              simp only [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
                Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd,
                liftStrongTrans_app, catULift_map_map] <;> rfl
        · refine ⟨?_, ?_⟩
          · exact ULiftHom.objUp.{1, 0} (⟨ULiftHom.objDown.{1, 0} Y.fst, ULiftHom.objDown.{1, 0} Y.snd,
              ⟨(Y.iso.hom).down, (Y.iso.inv).down, congrArg ULift.down Y.iso.hom_inv_id, congrArg ULift.down Y.iso.inv_hom_id⟩⟩ : ↥((twoFibreProductStack πPext wW).toSchPseudofunctor.obj ⟨op S⟩))
          · refine ⟨?_⟩
            refine { hom := Limits.CategoricalPullback.Hom.mk (𝟙 _) (𝟙 _) ?_, inv := Limits.CategoricalPullback.Hom.mk (𝟙 _) (𝟙 _) ?_, hom_inv_id := ?_, inv_hom_id := ?_ }
            · simp only [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
                Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, hθcomp,
                CategoryTheory.objDown_objUp, ULift.up_down]
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]
              erw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
                Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, hθcomp]
              rfl
            · simp only [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_inv,
                Pseudofunctor.StrongTrans.isoApp_inv, Cat.Hom.toNatIso_inv, hθcompInv,
                CategoryTheory.objDown_objUp, ULift.up_down]
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.comp_id, Category.id_comp]
              erw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_obj_iso_hom,
                Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom, hθcomp]
              rfl
            · apply Limits.CategoricalPullback.hom_ext <;> exact Category.id_comp _
            · apply Limits.CategoricalPullback.hom_ext <;> exact Category.comp_id _)
      (E' := (StackOver.ofSlice G hG hStack).X)
      (π' := πGext)
      (e := eαext)
      (he := ⟨(Classical.choose (hliftcomp αext πPext)).trans (liftStrongTransIso hcomp)⟩) ()
    exact (isArtinStack_equivalence_invariant eqv).mpr hFibP
  obtain ⟨ι, Vc, vc, hvEtale, hvJoint, hpresc⟩ := hE
  have hfib : ∀ i, IsAlgebraicStack (twoFibreProductStack
      (StackOver.ofSliceMap hG hF hStack hStk π).left (vc i)) :=
    fun i => hetale (vc i) (hvEtale i) (hpresc i)
  have hGalg : IsAlgebraicStack (StackOver.ofSlice G hG hStack).X :=
    ⟨representable_of_etale_local hDM.isAlgebraicStack Vc vc hvEtale hvJoint
        (StackOver.ofSliceMap hG hF hStack hStk π).left hfib,
     smoothAtlas_from_local_fiber_atlases hDM.isAlgebraicStack Vc vc hvEtale hvJoint
        (StackOver.ofSliceMap hG hF hStack hStk π).left
        (fun i => Classical.choice (hfib i).nonempty_smoothAtlas)⟩
  exact twoFibreProduct_isAlgebraicStack
    (StackOver.ofSliceMap hG hF hStack hStk π).left vV hGalg hDM.isAlgebraicStack
    (schemeStack_isDeligneMumford V).isAlgebraicStack

end HodgeAtoms