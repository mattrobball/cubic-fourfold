module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.opens_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.lift_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_identity_chart_open_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_comp_id_identity_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_chain_left_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.etale_model.liftQC
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.differential_chart.quasicoherent
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.stack_flf_chart_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.structure_agree
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the identity scheme chart of a scheme `W`, the chart-to-base map of an open subscheme
`U ⊆ W` is the open immersion `U.ι : U.toScheme ⟶ W`. -/
theorem identityChart_schemeChartToBase_eq (W : Scheme.{u}) (U : W.Opens) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let TU : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let eSrc : src.object.V ≅ AlgSpace.ofScheme.obj W := src.chart
    schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom) = U.ι := by
  intro src TU eSrc
  have h := HodgeAtoms.schemeChartToBase_iso_chart_inv src.object.V W eSrc TU
    (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom) rfl
  have h2 : TU.chart.inv.hom ≫
      HodgeAtoms.homOfStrongTransAlg (A := TU.object.V) (B := src.object.V) TU.object.v =
      (AlgSpace.ofScheme.map U.ι).hom ≫ eSrc.inv.hom := by
    ext B x
    exact (Category.comp_id (x ≫ U.ι)).symm
  have h3 : (AlgSpace.ofScheme.map (schemeChartToBase TU
        (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom))).hom ≫ eSrc.inv.hom =
      (AlgSpace.ofScheme.map U.ι).hom ≫ eSrc.inv.hom :=
    h.symm.trans h2
  have h4 : AlgSpace.ofScheme.map (schemeChartToBase TU
        (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)) ≫ eSrc.inv =
      AlgSpace.ofScheme.map U.ι ≫ eSrc.inv :=
    ObjectProperty.hom_ext _ h3
  exact AlgSpace.ofScheme.map_injective ((Iso.cancel_iso_hom_right _ _ eSrc.symm).mp h4)

/-- On the identity scheme chart of a scheme `W`, sections of a quasi-coherent `𝒪_W`-module `M`
over each Zariski open `U` identify with global sections of the pullback of `M` along the
chart-to-base map of `U`, via `pullbackSectionsLE`. -/
theorem identityChart_openEquiv_exists (W : Scheme.{u}) (M : W.Modules) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let eSrc : src.object.V ≅ AlgSpace.ofScheme.obj W := src.chart
    ∃ openEquiv : ∀ U : W.Opens,
        Γ(M, U) ≃ Γ((Scheme.Modules.pullback
          (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom))).obj M, ⊤),
      (∀ (U : W.Opens) (s : Γ(M, U)),
        openEquiv U s =
          (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)).pullbackSectionsLE
            M U ⊤ (by rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2) s) ∧
      (∀ (U : W.Opens) (s₁ s₂ : Γ(M, U)),
        openEquiv U (s₁ + s₂) = openEquiv U s₁ + openEquiv U s₂) := by
  intro src T eSrc
  have hgU : ∀ U : W.Opens,
      schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom) = U.ι :=
    fun U => identityChart_schemeChartToBase_eq W U
  let oe (U : W.Opens) :
      Γ(M, U) ≃ Γ((Scheme.Modules.pullback
        (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom))).obj M, ⊤) :=
    (Equiv.ofBijective (U.ι.pullbackSectionsLE M U ⊤ (fun x _ => x.2))
      (Scheme.Modules.bijective_pullbackSectionsLE_ι M U ⊤ rfl)).trans
      { toFun := fun x => ((Scheme.Modules.pullbackCongr (hgU U)).inv.app M).app ⊤ x
        invFun := fun y => ((Scheme.Modules.pullbackCongr (hgU U)).hom.app M).app ⊤ y
        left_inv := fun x => by
          change (((Scheme.Modules.pullbackCongr (hgU U)).inv.app M).app ⊤ ≫
            ((Scheme.Modules.pullbackCongr (hgU U)).hom.app M).app ⊤) x = x
          rw [← Scheme.Modules.Hom.comp_app,
            (Scheme.Modules.pullbackCongr (hgU U)).inv_hom_id_app M,
            Scheme.Modules.Hom.id_app]
          rfl
        right_inv := fun y => by
          change (((Scheme.Modules.pullbackCongr (hgU U)).hom.app M).app ⊤ ≫
            ((Scheme.Modules.pullbackCongr (hgU U)).inv.app M).app ⊤) y = y
          rw [← Scheme.Modules.Hom.comp_app,
            (Scheme.Modules.pullbackCongr (hgU U)).hom_inv_id_app M,
            Scheme.Modules.Hom.id_app]
          rfl }
  have hoe_apply : ∀ (U : W.Opens) (s : Γ(M, U)),
      oe U s =
        (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)).pullbackSectionsLE
          M U ⊤ (by rw [hgU U]; exact fun x _ => x.2) s := fun U s =>
    HodgeAtoms.Stack.pullbackCongr_inv_app_pullbackSectionsLE
      (hgU U) M U ⊤ (fun x _ => x.2) (by rw [hgU U]; exact fun x _ => x.2) s
  refine ⟨oe, hoe_apply, fun U s₁ s₂ => ?_⟩
  rw [hoe_apply, hoe_apply, hoe_apply]
  exact map_add _ s₁ s₂

/-- For an inclusion `i : U ⟶ V` of Zariski opens of a scheme `W`, there is a morphism between
the corresponding open charts over the identity scheme chart whose underlying map of algebraic
spaces is `AlgSpace.ofScheme.map (W.homOfLE i.le)`. -/
theorem identityChart_openMorphism_exists (W : Scheme.{u}) {U V : W.Opens} (i : U ⟶ V) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun O => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk O.ι)
    ∃ fT : T U ⟶ T V, fT.hom.φ = AlgSpace.ofScheme.map (W.homOfLE i.le) := by
  intro src T
  refine ⟨InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (W.homOfLE i.le))
      (fun R x => eqToIso (by
        have h1 := schemeEtaleComparisonFunctor_obj_v_app_obj W (Scheme.Etale.mk U.ι) R x
        have h2 := schemeEtaleComparisonFunctor_obj_v_app_obj W (Scheme.Etale.mk V.ι) R
          ((AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x)
        have h3 : (show R.unop ⟶ U.toScheme from x) ≫ U.ι =
            ((show R.unop ⟶ U.toScheme from x) ≫ W.homOfLE i.le) ≫ V.ι := by
          rw [Category.assoc, W.homOfLE_ι i.le]
        exact h1.trans ((congrArg (fun y => ULift.up (Discrete.mk y)) h3).trans h2.symm)))
      (fun _ _ => Discrete.hom_eq)), rfl⟩

/-- Restriction compatibility for sections pulled back via `pullbackSectionsLE` in the étale
module realization of a quasi-coherent module `M` on `W`. -/
theorem identityChart_openEquiv_res (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent)
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj W)
    {TU TV : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (fT : TU ⟶ TV) {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V))
    (htopU : (⊤ : TU.U.Opens) ≤
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ U)
    (htopV : (⊤ : TV.U.Opens) ≤
      (schemeChartToBase TV (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ V)
    (htopUV : (⊤ : TU.U.Opens) ≤
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ V)
    (mV : Γ((Scheme.Modules.pullback
      (schemeChartToBase TV (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj M, ⊤))
    (mU : Γ((Scheme.Modules.pullback
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj M, ⊤))
    (hmV : mV = (schemeChartToBase TV (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
      M V ⊤ htopV s)
    (hmU : mU = (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
      M U ⊤ htopU (M.presheaf.map i.op s)) :
    ((etaleModuleRealization X W g M hM).val.map fT.op (ULift.up mV)) = ULift.up mU := by
  apply ULift.ext
  let fOver : Over.mk (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⟶
      Over.mk (schemeChartToBase TV (HodgeAtoms.Stack.ofPresheafHom g.hom)) :=
    Over.homMk
      (dmEtaleChartMap (Z := ofAlgSpace X) (W := TV) (W' := TU) fT.hom)
      (dmEtaleChartMap_comp_schemeChartToBase fT (HodgeAtoms.Stack.ofPresheafHom g.hom))
  have hstep := HodgeAtoms.etaleModuleRealization_map_down_eq X W g M hM fT (ULift.up mV)
  have hbig := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE M fOver V htopV htopUV s
  exact hstep.trans ((congrArg (Scheme.Modules.bigSectionsRestrict M fOver) hmV).trans
    (hbig.trans ((Scheme.Hom.pullbackSectionsLE_map
      (g := schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom))
      (M := M) (U := V) (U' := U) (V := ⊤) (hV := htopUV) i htopU s).symm.trans hmU.symm)))

/-- Scalar multiplication compatibility for sections pulled back via `pullbackSectionsLE` in the
étale module realization of a quasi-coherent module `M` on `W`. -/
theorem identityChart_openEquiv_smul (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent)
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj W)
    (U : W.Opens)
    (TU : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hTU : TU.U = U.toScheme)
    (hgU : schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom) = eqToHom hTU ≫ U.ι)
    (r : Γ(W, U)) (s : Γ(M, U))
    (a : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (op TU))
    (ha_eval : representedGlobalSectionsEvaluation TU.U
        (globalFunctionsMap TU.chart.inv.hom a) =
      (eqToHom hTU).appTop.hom (W.restrictFunctorΓ.inv.app (op U) r))
    (htopU : (⊤ : TU.U.Opens) ≤
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ U)
    (mRs mS : Γ((Scheme.Modules.pullback
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj M, ⊤))
    (hmRs : mRs = (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
      M U ⊤ htopU (r • s))
    (hmS : mS = (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
      M U ⊤ htopU s) :
    (ULift.up mRs : (etaleModuleRealization X W g M hM).val.obj (op TU)) =
      a • (ULift.up mS : (etaleModuleRealization X W g M hM).val.obj (op TU)) := by
  have hsm := HodgeAtoms.etaleModuleRealization_smul_down X W g M hM TU a (ULift.up mS)
  have hsmul_pull :
      (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
        M U ⊤ htopU (r • s) =
      (eqToHom hTU).appTop.hom (W.restrictFunctorΓ.inv.app (op U) r) •
        (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
          M U ⊤ htopU s := by
    have h1 := map_smulₛₗ
      ((schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
        M U ⊤ htopU) r s
    have h2 : (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).appLE U ⊤ htopU =
        W.restrictFunctorΓ.inv.app (op U) ≫ (eqToHom hTU).appTop := by
      have h3 : ∀ (A : Scheme.{u}) (hA : A = U.toScheme) (f₁ : A ⟶ W)
          (hf : f₁ = eqToHom hA ≫ U.ι) (h₁ : (⊤ : A.Opens) ≤ f₁ ⁻¹ᵁ U),
          f₁.appLE U ⊤ h₁ = W.restrictFunctorΓ.inv.app (op U) ≫ (eqToHom hA).appTop := by
        rintro A rfl f₁ hf h₁
        rw [eqToHom_refl, Category.id_comp] at hf
        subst hf
        rw [eqToHom_refl, Scheme.Hom.appTop, Scheme.Hom.id_app]
        exact (Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top U (fun x _ => x.2)).trans
          (Category.comp_id _).symm
      exact h3 TU.U hTU _ hgU htopU
    exact h1.trans (congrArg (fun f : Γ(W, U) ⟶ Γ(TU.U, ⊤) =>
      f.hom r • (schemeChartToBase TU (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
        M U ⊤ htopU s) h2)
  apply ULift.ext
  exact hmRs.trans (hsmul_pull.trans ((congrArg (_ • ·) hmS.symm).trans
    ((congrArg (· • mS) ha_eval.symm).trans hsm.symm)))

/-- Restriction compatibility for additive comparisons on an arbitrary family of charts
over the opens, when given by pullback of sections. -/
theorem identityChart_openEquiv_natural (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent)
    (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj W)
    (T : W.Opens → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (htop : ∀ U : W.Opens, (⊤ : (T U).U.Opens) ≤
      (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⁻¹ᵁ U)
    (o : ∀ U : W.Opens, Γ(M, U) ≃ Γ((Scheme.Modules.pullback
      (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj M, ⊤))
    (ho : ∀ (U : W.Opens) (s : Γ(M, U)), o U s =
      (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom g.hom)).pullbackSectionsLE
        M U ⊤ (htop U) s)
    (φ : ∀ U : W.Opens, Γ(M, U) ≃+ (etaleModuleRealization X W g M hM).val.obj (op (T U)))
    (hφ : ∀ (U : W.Opens) (s : Γ(M, U)), φ U s = ULift.up (o U s)) :
    ∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
      (etaleModuleRealization X W g M hM).val.map fT.op (φ V s) = φ U (M.presheaf.map i.op s) := by
  intro U V i fT s
  rw [hφ, hφ]
  exact identityChart_openEquiv_res W M hM X g (TU := T U) (TV := T V)
    fT i s (htop U) (htop V) (fun x hx => i.le (htop U hx))
    _ _ (ho V s) (ho U (M.presheaf.map i.op s))

/-- On the identity scheme chart of a scheme `W`, sections of a quasi-coherent `𝒪_W`-module `M`
over Zariski opens `U` identify additively with sections of the étale module realization of `M`
on the corresponding open étale charts, compatibly with restriction and scalar multiplication by
global functions on `U`. -/
theorem identityChart_openSections_equiv (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let eSrc : src.object.V ≅ AlgSpace.ofScheme.obj W := src.chart
    ∀ F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf src.object.V⟩,
      etaleModuleRealization src.object.V W eSrc.hom M hM = F →
    ∃ φ : ∀ U : W.Opens,
        Γ(M, U) ≃+ F.val.obj (op (T U)),
      (∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
        F.val.map fT.op (φ V s) =
          φ U (M.presheaf.map i.op s)) ∧
      (∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
        let a : (chartRealizationStructureRingPresheaf
            (ofAlgSpace src.object.V).toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).obj (op (T U)) :=
          (representedGlobalSectionsEvaluation U.toScheme).symm
            (W.restrictFunctorΓ.inv.app (op U) r)
        φ U (r • s) = a • φ U s) := by
  intro src T eSrc F hF
  subst F
  obtain ⟨openEquiv, hopenEquiv_apply, hopenEquiv_add⟩ := identityChart_openEquiv_exists W M
  let φ (U : W.Opens) :
      Γ(M, U) ≃+ (etaleModuleRealization src.object.V W eSrc.hom M hM).val.obj (op (T U)) :=
    { toFun := fun s => ULift.up (openEquiv U s)
      invFun := fun z => (openEquiv U).symm z.down
      left_inv := fun s => (openEquiv U).symm_apply_apply s
      right_inv := fun z => ULift.ext ((openEquiv U).apply_symm_apply z.down)
      map_add' := fun s₁ s₂ => ULift.ext (hopenEquiv_add U s₁ s₂) }
  have hφ (U : W.Opens) (s : Γ(M, U)) : φ U s = ULift.up (openEquiv U s) := rfl
  clear_value φ
  refine ⟨φ, ?_, ?_⟩
  · exact identityChart_openEquiv_natural W M hM src.object.V eSrc.hom T
      (fun U => by rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2)
      openEquiv hopenEquiv_apply φ hφ
  · intro U r s a
    as_aux_lemma =>
    rw [hφ, hφ]
    have htopU : (⊤ : (T U).U.Opens) ≤
        (schemeChartToBase (T U) (HodgeAtoms.Stack.ofPresheafHom eSrc.hom.hom)) ⁻¹ᵁ U := by
      rw [identityChart_schemeChartToBase_eq W U]; exact fun x _ => x.2
    have ha_eval : representedGlobalSectionsEvaluation (T U).U
        (globalFunctionsMap (T U).chart.inv.hom a) =
        (eqToHom (schemeEtaleComparisonFunctor_obj_U W (Scheme.Etale.mk U.ι))).appTop.hom
          (W.restrictFunctorΓ.inv.app (op U) r) := by
      have hid : globalFunctionsMap (T U).chart.inv.hom a = a :=
        HodgeAtoms.Stack.globalFunctionsMap_id_apply a
      rw [hid]
      exact (representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _
    exact identityChart_openEquiv_smul W M hM src.object.V eSrc.hom U (T U)
      (schemeEtaleComparisonFunctor_obj_U W (Scheme.Etale.mk U.ι))
      ((identityChart_schemeChartToBase_eq W U).trans (Category.id_comp _).symm)
      r s a ha_eval htopU (openEquiv U (r • s)) (openEquiv U s)
      (hopenEquiv_apply U (r • s)) (hopenEquiv_apply U s)

/-- Transport a relation between two chart sections to the stack along a
commuting square of site morphisms. -/
theorem identityChart_restriction_transport {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩}
    (e : (relativeChartRestriction V).obj E ≅ F)
    {A B : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun T : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => T.object)}
    (t : A ⟶ B) {P Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (a : P ⟶ (relativeChartSiteFunctor V).obj A)
    (b : Q ⟶ (relativeChartSiteFunctor V).obj B) (i : P ⟶ Q)
    (h : a ≫ (relativeChartSiteFunctor V).map t = i ≫ b)
    (x : F.val.obj (op B)) (y : F.val.obj (op A)) (hy : F.val.map t.op x = y) :
    E.val.map i.op (E.val.map b.op (e.inv.val.app (op B) x)) =
      E.val.map a.op (e.inv.val.app (op A) y) := by
  have hnat := PresheafOfModules.naturality_apply e.inv.val t.op x
  have h1 := congrArg (fun f => f (e.inv.val.app (op B) x)) (E.val.map_comp b.op i.op).symm
  have h2 := congrArg (fun f => f (e.inv.val.app (op B) x))
    (E.val.map_comp ((relativeChartSiteFunctor V).map t).op a.op)
  refine h1.trans ?_
  rw [← op_comp, ← h, op_comp]
  refine h2.trans ?_
  change E.val.map a.op (((relativeChartRestriction V).obj E).val.map t.op
    (e.inv.val.app (op B) x)) = _
  rw [← hnat, hy]

/-- The identifications of opens with their images in the identity chart
respect the maps induced by inclusions of opens. -/
theorem identityChart_sites (W : Scheme.{u}) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T : W.Opens → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
      fun O => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk O.ι)
    ∃ siteIso : ∀ U : W.Opens,
        (relativeChartSiteFunctor src.object).obj (T U) ≅ (opensEtaleObjects W).obj U,
      (∀ U : W.Opens, (siteIso U).inv.φ = 𝟙 ((opensEtaleObjects W).obj U).V) ∧
      ∀ (U V : W.Opens) (i : U ⟶ V),
        ∃ fT : T U ⟶ T V, (siteIso U).inv ≫ (relativeChartSiteFunctor src.object).map fT =
          (opensEtaleObjects W).map i ≫ (siteIso V).inv := by
  intro src T
  have hsite_ext : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor}
      (f g : A ⟶ B), f.φ = g.φ → f = g := by
    intro A B f g hφ
    change EtaleSiteHom A B at f g
    refine EtaleSiteHom.ext_α hφ (fun R x => ?_)
    cases f; cases g
    dsimp at hφ
    subst hφ
    exact heq_of_eq Discrete.hom_eq
  choose siteIso hsite_hom_φ using fun U : W.Opens => ordinarySchemeEtaleIdentityChartOpenIso W U
  have hsite_inv_φ : ∀ U : W.Opens, (siteIso U).inv.φ = 𝟙 ((opensEtaleObjects W).obj U).V := by
    intro U
    apply ObjectProperty.hom_ext
    ext R x
    have h1 : (siteIso U).hom.φ.hom.app R ((siteIso U).inv.φ.hom.app R x) = x :=
      congrArg (fun φ => φ.hom.app R x) (congrArg EtaleSiteHom.φ (siteIso U).inv_hom_id)
    have h2 : (siteIso U).hom.φ.hom.app R ((siteIso U).inv.φ.hom.app R x) =
        (siteIso U).inv.φ.hom.app R x :=
      congrArg (fun φ => φ.hom.app R ((siteIso U).inv.φ.hom.app R x)) (hsite_hom_φ U)
    exact h2.symm.trans h1
  have Hsite (U V : W.Opens) (i : U ⟶ V) :
      ∃ fT : T U ⟶ T V, (siteIso U).inv ≫ (relativeChartSiteFunctor src.object).map fT =
          (opensEtaleObjects W).map i ≫ (siteIso V).inv := by
    as_aux_lemma =>
    obtain ⟨fT, hfT_φ⟩ := identityChart_openMorphism_exists W i
    have hsite_nat : (siteIso U).inv ≫ (relativeChartSiteFunctor src.object).map fT =
        (opensEtaleObjects W).map i ≫ (siteIso V).inv := by
      apply hsite_ext
      apply ObjectProperty.hom_ext
      ext R x
      have h1 : (siteIso U).inv.φ.hom.app R x = x :=
        congrArg (fun φ => φ.hom.app R x) (hsite_inv_φ U)
      have h2 : (siteIso V).inv.φ.hom.app R
            ((AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x) =
          (AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x :=
        congrArg (fun φ => φ.hom.app R ((AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x))
          (hsite_inv_φ V)
      have h3 : ((relativeChartSiteFunctor src.object).map fT).φ.hom.app R x =
          (AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x :=
        congrArg (fun φ => φ.hom.app R x) hfT_φ
      change ((relativeChartSiteFunctor src.object).map fT).φ.hom.app R
          ((siteIso U).inv.φ.hom.app R x) =
        (siteIso V).inv.φ.hom.app R ((AlgSpace.ofScheme.map (W.homOfLE i.le)).hom.app R x)
      rw [h1, h2, h3]
    exact ⟨fT, hsite_nat⟩
  exact ⟨siteIso, hsite_inv_φ, Hsite⟩

/-- An isomorphism of chart modules induces additive equivalences of sections
after transport along isomorphisms in the site. -/
theorem identityChart_section_transport {X : StackInGroupoids.{u}}
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (E : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩}
    (e : (relativeChartRestriction V).obj E ≅ F)
    (A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun T : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => T.object))
    {P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (j : (relativeChartSiteFunctor V).obj A ≅ P) :
    ∃ a : F.val.obj (op A) ≃+ E.val.obj (op P),
      ∀ x, a x = E.val.map j.inv.op (e.inv.val.app (op A) x) := by
    exact ⟨{
      toFun := fun x => E.val.map j.inv.op (e.inv.val.app (op A) x)
      invFun := fun y => e.hom.val.app (op A) (E.val.map j.hom.op y)
      left_inv := fun x => by
        dsimp only
        have h1 : E.val.map j.hom.op
            (E.val.map j.inv.op (e.inv.val.app (op A) x)) =
            e.inv.val.app (op A) x := by
          have hc := congrArg (fun f => f (e.inv.val.app (op A) x))
            (E.val.map_comp j.inv.op j.hom.op).symm
          refine hc.trans ?_
          rw [← op_comp, Iso.hom_inv_id, op_id]
          exact congrArg (fun f => f (e.inv.val.app (op A) x)) (E.val.map_id _)
        rw [h1]
        exact congrArg (fun f => f.val.app (op A) x) e.inv_hom_id
      right_inv := fun y => by
        dsimp only
        have h1 : e.inv.val.app (op A)
            (e.hom.val.app (op A) (E.val.map j.hom.op y)) =
            E.val.map j.hom.op y :=
          congrArg (fun f => f.val.app (op A) (E.val.map j.hom.op y)) e.hom_inv_id
        rw [h1]
        have hc := congrArg (fun f => f y)
          (E.val.map_comp j.hom.op j.inv.op).symm
        refine hc.trans ?_
        rw [← op_comp, Iso.inv_hom_id, op_id]
        exact congrArg (fun f => f y) (E.val.map_id _)
      map_add' := fun x y => by
        dsimp only
        exact (congrArg (E.val.map j.inv.op)
          (map_add (e.inv.val.app (op A)).hom x y)).trans
          (map_add (E.val.map j.inv.op).hom _ _) }, fun _ => rfl⟩

/-- A natural family of section identifications on charts induces a natural family
on the Zariski opens using compatible identifications of their site objects. -/
theorem identityChart_transport_natural (W : Scheme.{u}) (M : W.Modules)
    (J : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
    (T : W.Opens → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace J.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace J.V).toSchPseudofunctor => A.object))
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf J.V⟩}
    (e : (relativeChartRestriction J).obj E ≅ F)
    (siteIso : ∀ U : W.Opens, (relativeChartSiteFunctor J).obj (T U) ≅ (opensEtaleObjects W).obj U)
    (Hsite : ∀ (U V : W.Opens) (i : U ⟶ V),
        ∃ fT : T U ⟶ T V, (siteIso U).inv ≫ (relativeChartSiteFunctor J).map fT =
          (opensEtaleObjects W).map i ≫ (siteIso V).inv)
    (φ : ∀ U : W.Opens, Γ(M, U) ≃+ F.val.obj (op (T U)))
    (hφ_res : ∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
      F.val.map fT.op (φ V s) = φ U (M.presheaf.map i.op s)) :
    ∃ k : ∀ U : W.Opens, Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)),
      (∀ (U : W.Opens) (s : Γ(M, U)),
        k U s = E.val.map (siteIso U).inv.op (e.inv.val.app (op (T U)) (φ U s))) ∧
      ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
        E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s) := by
  choose eApp heApp_eq using fun U : W.Opens =>
    identityChart_section_transport J E e (T U) (siteIso U)
  let k (U : W.Opens) : Γ(M, U) ≃+ E.val.obj (op ((opensEtaleObjects W).obj U)) :=
    (φ U).trans (eApp U)
  have hk (U : W.Opens) (s : Γ(M, U)) :
      k U s = E.val.map (siteIso U).inv.op (e.inv.val.app (op (T U)) (φ U s)) := heApp_eq U _
  clear_value k
  clear heApp_eq eApp
  have hk_res : ∀ {U V : W.Opens} (i : U ⟶ V) (s : Γ(M, V)),
      E.val.map ((opensEtaleObjects W).map i).op (k V s) = k U (M.presheaf.map i.op s) := by
    intro U V i s
    rw [hk, hk]
    obtain ⟨fT, hsite_nat⟩ := Hsite U V i
    exact identityChart_restriction_transport J E e fT
      (siteIso U).inv (siteIso V).inv ((opensEtaleObjects W).map i)
      hsite_nat (φ V s) (φ U (M.presheaf.map i.op s)) (hφ_res i fT s)
  exact ⟨k, hk, hk_res⟩

/-- Linear comparisons on a collection of charts which cover the Zariski opens
identify the étale module, by the quasi-coherent counit. -/
theorem identityChart_linearSections (W : Scheme.{u}) (M : W.Modules)
    (J : AlgebraicSpaceEtaleObject (schemeStack W).toSchPseudofunctor)
    (T : W.Opens → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace J.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace J.V).toSchPseudofunctor => A.object))
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    {F : SheafOfModules.{u + 1} ⟨_, chartRealizationStructureRingPresheaf_isSheaf J.V⟩}
    (e : (relativeChartRestriction J).obj E ≅ F)
    (siteIso : ∀ U : W.Opens, (relativeChartSiteFunctor J).obj (T U) ≅ (opensEtaleObjects W).obj U)
    (Hsite : ∀ (U V : W.Opens) (i : U ⟶ V),
        ∃ fT : T U ⟶ T V, (siteIso U).inv ≫ (relativeChartSiteFunctor J).map fT =
          (opensEtaleObjects W).map i ≫ (siteIso V).inv)
    (φ : ∀ U : W.Opens, Γ(M, U) ≃+ F.val.obj (op (T U)))
    (hφ_res : ∀ {U V : W.Opens} (i : U ⟶ V) (fT : T U ⟶ T V) (s : Γ(M, V)),
      F.val.map fT.op (φ V s) = φ U (M.presheaf.map i.op s))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) E)
    (scalar : ∀ U : W.Opens, Γ(W, U) →
      (chartRealizationStructureRingPresheaf (ofAlgSpace J.V).toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat).obj (op (T U)))
    (hφ_smul : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      φ U (r • s) = scalar U r • φ U s)
    (hs : ∀ (U : W.Opens) (r : Γ(W, U)),
      globalFunctionsMap (siteIso U).inv.φ.hom (scalar U r) =
        (representedGlobalSectionsEvaluation U.toScheme).symm
          (W.restrictFunctorΓ.inv.app (op U) r)) :
    Nonempty ((normalChartEtaleModule W).obj M ≅ E) := by
  obtain ⟨k, hk, hk_res⟩ := identityChart_transport_natural W M J T E e
    siteIso Hsite φ hφ_res
  have hk_smul : ∀ (U : W.Opens) (r : Γ(W, U)) (s : Γ(M, U)),
      k U (r • s) =
        (show (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)).obj.obj
            (op ((opensEtaleObjects W).obj U)) from
          (toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
            (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
              (op ((opensEtaleObjects W).obj U))
            ((representedGlobalSectionsEvaluation U.toScheme).symm
              (W.restrictFunctorΓ.inv.app (op U) r))) • k U s := by
    intro U r s
    as_aux_lemma =>
    rw [hk, hk]
    let a := scalar U r
    have hmap_smul := (e.inv.val.app (op (T U))).hom.map_smul a (φ U s)
    have hrel := relativeChartRestriction_smul J E (T U) a
      (e.inv.val.app (op (T U)) (φ U s))
    rw [hφ_smul U r s, hmap_smul, hrel]
    refine (PresheafOfModules.map_smul E.val (siteIso U).inv.op _ _).trans ?_
    congr 1
    have hnat_sh := ConcreteCategory.congr_hom
      ((toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
        (structurePresheaf (schemeStack W).toSchPseudofunctor)).naturality (siteIso U).inv.op) a
    refine hnat_sh.symm.trans ?_
    apply congrArg ((toSheafify (etaleTopology (schemeStack W).toSchPseudofunctor)
      (structurePresheaf (schemeStack W).toSchPseudofunctor)).app
        (op ((opensEtaleObjects W).obj U)))
    exact hs U r
  obtain ⟨eLift⟩ := nonempty_nativeZariskiModuleLift_iso_directImage (W := W)
    (D := Discrete PUnit.{u + 1}) ((Functor.const _).obj M) ((Functor.const _).obj E)
    (fun _ U => k U) (fun _ _ _ => rfl) (fun _ _ _ i s => hk_res i s)
    (fun _ U r s => hk_smul U r s)
  have := etaleZariskiQcCounitIsIso W E hE
  exact ⟨(Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism W)).mapIso
      (eLift.app ⟨PUnit.unit⟩) ≪≫
    asIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism W)).counit.app E)⟩

/-- A quasi-coherent module `E` on the small étale site of a scheme `W` whose restriction to the
identity scheme chart is isomorphic to the étale module realization of a quasi-coherent
`𝒪_W`-module `M` is isomorphic to `(normalChartEtaleModule W).obj M`. -/
theorem normalChartEtaleModule_iso_of_relativeChartRestriction_iso
    (W : Scheme.{u}) (M : W.Modules) (hM : M.IsQuasicoherent)
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) E)
    (e : (relativeChartRestriction
          ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object).obj E ≅
        etaleModuleRealization
          ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).object.V W
          ((schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))).chart.hom M hM) :
    Nonempty ((normalChartEtaleModule W).obj M ≅ E) := by
  let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
  let T : W.Opens → InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace src.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace src.object.V).toSchPseudofunctor => A.object) :=
    fun U => (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
  have he : (relativeChartRestriction src.object).obj E ≅
      etaleModuleRealization src.object.V W src.chart.hom M hM := e
  clear e
  generalize hF : etaleModuleRealization src.object.V W src.chart.hom M hM = F at he
  refine (identityChart_openSections_equiv W M hM F hF).elim ?_
  intro φ hφ
  as_aux_lemma =>
  refine (identityChart_sites W).elim ?_
  intro siteIso hsite
  as_aux_lemma =>
  refine identityChart_linearSections W M src.object T E
    (F := F) he siteIso ?_ φ ?_ hE
    (fun U r => (representedGlobalSectionsEvaluation U.toScheme).symm
      (W.restrictFunctorΓ.inv.app (op U) r)) ?_ ?_
  · as_aux_lemma => exact hsite.2
  · as_aux_lemma => exact hφ.1
  · as_aux_lemma => exact hφ.2
  · intro U r
    as_aux_lemma =>
    rw [hsite.1 U]
    exact HodgeAtoms.Stack.globalFunctionsMap_id_apply _

/-- For any scheme morphism `π : P ⟶ S` and morphism `σ : S ⟶ P`, the stack section cotangent
module `stackSectionCotangentModule` on `schemeStack S` is isomorphic to the étale realization
`(normalChartEtaleModule S).obj (gwMarkedSectionCotangentLine π σ)`. -/
theorem stackSectionCotangent_iso_normalChartEtaleModule
    {S P : Scheme.{u}} (π : P ⟶ S) (σ : S ⟶ P) :
    Nonempty (stackSectionCotangentModule
        (schemeStack_isDeligneMumford S) (schemeStack_isDeligneMumford P)
        (schemeStackMap π) (schemeStackMap σ) ≅
      (normalChartEtaleModule S).obj (HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine π σ)) := by
  let hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  let hP : IsDeligneMumford (schemeStack P) := schemeStack_isDeligneMumford P
  let src := (schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))
  let tgt := (schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))
  obtain ⟨sq, hsq⟩ := ordinarySchemeEtaleDegreeZeroComparisonIdChartSquare π
  let relChart : RelativeDifferentialChart (f := schemeStackMap π) (hX := hP) (hY := hS) :=
    { source := src, target := tgt, square := sq }
  have hMapEq : relChart.schemeMap = π := by
    apply yoneda.map_injective
    rw [RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap, hsq]
    change 𝟙 (yoneda.obj P) ≫ yoneda.map π ≫ 𝟙 (yoneda.obj S) = yoneda.map π
    rw [Category.id_comp, Category.comp_id]
  obtain ⟨eDiff, _⟩ :=
    etaleDifferentialPair_chartComparison_exists (f := schemeStackMap π) (hX := hP) (hY := hS)
      relChart
  have eDiff' : (relativeChartRestriction src.object).obj
        (HodgeAtoms.sheafDifferentialPair
          (inducedEtaleRingedToposMorphism (schemeStackMap π) hS hP).structureMap).1 ≅
      etaleModuleRealization src.object.V P src.chart.hom
        (HodgeAtoms.schemeDifferentialPair π).1
        (HodgeAtoms.schemeDifferentialPair_isQuasicoherent π) := by
    refine eDiff ≪≫ eqToIso ?_
    have hcongr : ∀ {f g : P ⟶ S} (h : f = g),
        etaleModuleRealization src.object.V P src.chart.hom
          (HodgeAtoms.schemeDifferentialPair f).1
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent f) =
        etaleModuleRealization src.object.V P src.chart.hom
          (HodgeAtoms.schemeDifferentialPair g).1
          (HodgeAtoms.schemeDifferentialPair_isQuasicoherent g) := by
      intro f g h
      subst h
      rfl
    exact hcongr hMapEq
  have hΩqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor))
      (HodgeAtoms.sheafDifferentialPair
        (inducedEtaleRingedToposMorphism (schemeStackMap π) hS hP).structureMap).1 :=
    HodgeAtoms.dmDifferentialPair_isQuasicoherent (schemeStackMap π) hP hS
  obtain ⟨eP⟩ := normalChartEtaleModule_iso_of_relativeChartRestriction_iso P
    (HodgeAtoms.schemeDifferentialPair π).1
    (HodgeAtoms.schemeDifferentialPair_isQuasicoherent π)
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap π) hS hP).structureMap).1
    hΩqc eDiff'
  have hgw : HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine π σ =
      (Scheme.Modules.pullback σ).obj (HodgeAtoms.schemeDifferentialPair π).1 := by
    rw [HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine_eq]
    rfl
  rw [hgw, stackSectionCotangentModule_eq hS hP (schemeStackMap π) (schemeStackMap σ),
    HodgeAtoms.dmModulePullback_def]
  exact ⟨((Sheaf.modulePullback.{u + 1} _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap σ) hP hS)).mapIso eP).symm ≪≫
    ((normalChartEtaleModulePullbackComparison σ).app
      (HodgeAtoms.schemeDifferentialPair π).1).symm⟩

/-- If the small étale realization of a Cartesian finite locally free module `B` on `schemeStack S`
(with scalars transported to the commutative-ring structure sheaf) is isomorphic to
`(normalChartEtaleModule S).obj N` for a finite locally free `𝒪_S`-module `N`, then the value of
`B` at the identity point `⟨S, ⟨⟨𝟙 S⟩⟩⟩` is isomorphic to `N`. -/
theorem stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule
    (S : Scheme.{u}) (hS : IsDeligneMumford (schemeStack S))
    (B : StackFiniteLocallyFreeModule (schemeStack S))
    (N : S.Modules) (hN : SheafOfModules.isFiniteLocallyFree S.ringCatSheaf N)
    (e : (SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison (schemeStack S)).hom).obj (stackFiniteLocallyFree_toEtale B) ≅
      (normalChartEtaleModule S).obj N) :
    Nonempty ((B.pullback ⟨S, ⟨⟨𝟙 S⟩⟩⟩).obj ≅ N) := by
  let src := (schemeEtaleComparisonFunctor S).obj (Scheme.Etale.mk (𝟙 S))
  let E := (SheafOfModules.restrictScalars.{u + 1}
    (structureSheafComparison_gen (schemeStack S).toSchPseudofunctor).hom).obj
    (stackFiniteLocallyFree_toEtale B)
  have hEq : (structureSheafComparison_gen (schemeStack S).toSchPseudofunctor).hom =
      (structureSheafComparison (schemeStack S)).hom :=
    splitEtale_structureSheafComparison_eq (schemeStack S) hS
  have eE : E ≅ (normalChartEtaleModule S).obj N :=
    eqToIso (by dsimp only [E]; rw [hEq]) ≪≫ e
  let u₀ : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
  let u : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
    etaleElemToCoGroth src.object
      (Functor.elementsMk src.object.V.obj (op src.U) (src.chart.inv.hom.app (op src.U) (𝟙 src.U)))
  have hu : u = u₀ := by
    apply Pseudofunctor.CoGrothendieck.ext
    · rfl
    · change HEq (ULift.up (Discrete.mk (𝟙 S ≫ 𝟙 S))) (ULift.up (Discrete.mk (𝟙 S)))
      rw [Category.comp_id]
  have hEchart : (relativeChartRestriction src.object).obj E ≅
      etaleModuleRealization src.object.V S src.chart.hom
        (B.pullback u).obj
        ((B.pullback u).obj.isQuasicoherent_of_isFiniteLocallyFree (B.pullback u).property) :=
    stackFLF_chartRealizationIso hS B src
  have hNqc : SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))
      ((normalChartEtaleModule S).obj N) := by
    have hLiftQc : SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
        ((nativeZariskiModuleLift S).obj N) :=
      nativeZariskiLift_qc_of_qc S N (N.isQuasicoherent_of_isFiniteLocallyFree hN)
    have : ((nativeZariskiModuleLift S).obj N).IsQuasicoherent := hLiftQc
    exact HodgeAtoms.modulePullback_isQuasicoherent
      (R := (zariskiLiftedCommRingSheaf.{u, u + 1} S).1)
      (S := structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (φ := etaleZariskiRingedToposMorphism S)
      ((nativeZariskiModuleLift S).obj N)
  have hEqc : SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)) E :=
    (SheafOfModules.isQuasicoherent.{u + 1, u + 1, u + 1} _).prop_of_iso eE.symm hNqc
  let M₀ : S.Modules := (B.pullback u).obj
  have hM₀ : SheafOfModules.isFiniteLocallyFree S.ringCatSheaf M₀ := (B.pullback u).property
  obtain ⟨eB⟩ := normalChartEtaleModule_iso_of_relativeChartRestriction_iso S
    M₀ (M₀.isQuasicoherent_of_isFiniteLocallyFree hM₀) E hEqc hEchart
  let θ : (normalChartEtaleModule S).obj M₀ ≅ (normalChartEtaleModule S).obj N :=
    eB ≪≫ eE
  have hbij₁ := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S hM₀ hN
  have hbij₂ := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S hN hM₀
  have hbij₃ := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S hM₀ hM₀
  have hbij₄ := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree S hN hN
  obtain ⟨f, hf⟩ := hbij₁.2 θ.hom
  obtain ⟨g, hg⟩ := hbij₂.2 θ.inv
  have hfg : f ≫ g = 𝟙 M₀ := hbij₃.1 (by
    rw [(normalChartEtaleModule S).map_comp f g, hf, hg, θ.hom_inv_id,
      (normalChartEtaleModule S).map_id])
  have hgf : g ≫ f = 𝟙 N := hbij₄.1 (by
    rw [(normalChartEtaleModule S).map_comp g f, hg, hf, θ.inv_hom_id,
      (normalChartEtaleModule S).map_id])
  have hpull : ∀ (x : (schemeStack S).toSchPseudofunctor.CoGrothendieck) (hx : x = u₀),
      (B.pullback u₀).obj ≅
        (Scheme.Modules.pullback (eqToHom (congrArg Pseudofunctor.CoGrothendieck.base hx.symm))).obj
          (B.pullback x).obj := by
    intro x hx
    subst hx
    exact (Scheme.Modules.pullbackId S).symm.app (B.pullback u₀).obj
  have hu_iso : (B.pullback u₀).obj ≅ M₀ :=
    hpull u hu ≪≫ (Scheme.Modules.pullbackId S).app M₀
  exact ⟨hu_iso ≪≫ ⟨f, g, hfg, hgf⟩⟩

end HodgeAtoms.Stack
