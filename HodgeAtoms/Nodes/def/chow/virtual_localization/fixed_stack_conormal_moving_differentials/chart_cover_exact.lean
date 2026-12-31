module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.flat_base_change_exact
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms

universe u

set_option linter.style.haveILetI false

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- A ring equivalence between the sections of `chartRealizationStructureRingPresheaf` on a scheme
chart `T` and the global sections `Γ(T.U, ⊤)`. -/
private def chartRingEquiv {X : AlgSpace.{u}}
    (T : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor) :
    (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (op T) ≃+* Γ(T.U, ⊤) :=
  let e1 : globalFunctions T.object.V.obj ≃+* globalFunctions (yoneda.obj T.U) :=
    { toFun := globalFunctionsMap T.chart.inv.hom
      invFun := globalFunctionsMap T.chart.hom.hom
      left_inv := fun s => by
        rw [globalFunctionsMap_comp_apply,
          show T.chart.hom.hom ≫ T.chart.inv.hom = 𝟙 _ from congrArg (·.hom) T.chart.hom_inv_id,
          globalFunctionsMap_id_apply]
      right_inv := fun s => by
        rw [globalFunctionsMap_comp_apply,
          show T.chart.inv.hom ≫ T.chart.hom.hom = 𝟙 _ from congrArg (·.hom) T.chart.inv_hom_id,
          globalFunctionsMap_id_apply]
      map_mul' := map_mul _
      map_add' := map_add _ }
  e1.trans (representedGlobalSectionsEvaluation T.U)

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of `chartRingEquiv` with restriction along a morphism of scheme charts. -/
private theorem chartRingEquiv_map {X : AlgSpace.{u}}
    {T₀ T₁ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (g : T₁ ⟶ T₀)
    (r : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj (op T₀)) :
    chartRingEquiv T₁
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).map g.op r) =
      (dmEtaleChartMap (Z := ofAlgSpace X) (W := T₀) (W' := T₁) g.hom).appTop.hom
        (chartRingEquiv T₀ r) := by
  let f := dmEtaleChartMap (Z := ofAlgSpace X) (W := T₀) (W' := T₁) g.hom
  have hf : yoneda.map f = T₁.chart.inv.hom ≫ g.hom.φ.hom ≫ T₀.chart.hom.hom := by
    show yoneda.map (dmEtaleChartMap g.hom) = _
    rw [dmEtaleChartMap_def, ← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
    rfl
  have htr := representedGlobalSectionsEvaluation_transport T₀.U T₁.U f (chartRingEquiv T₀ r)
  let r' : globalFunctions T₀.object.V.obj := r
  let yf : (AlgSpace.ofScheme.obj T₁.U).obj ⟶ (AlgSpace.ofScheme.obj T₀.U).obj := yoneda.map f
  have hback : (representedGlobalSectionsEvaluation T₀.U).symm (chartRingEquiv T₀ r) =
      globalFunctionsMap T₀.chart.inv.hom r' :=
    (representedGlobalSectionsEvaluation T₀.U).symm_apply_apply
      (globalFunctionsMap T₀.chart.inv.hom r')
  rw [hback] at htr
  have htr' : globalFunctionsMap yf (globalFunctionsMap T₀.chart.inv.hom r') =
      globalFunctionsMap T₁.chart.inv.hom (globalFunctionsMap g.hom.φ.hom r') := by
    rw [globalFunctionsMap_comp_apply yf T₀.chart.inv.hom r']
    have hcomp : yf ≫ T₀.chart.inv.hom = T₁.chart.inv.hom ≫ g.hom.φ.hom := by
      change (yoneda.map f : (AlgSpace.ofScheme.obj T₁.U).obj ⟶ (AlgSpace.ofScheme.obj T₀.U).obj) ≫
        T₀.chart.inv.hom = _
      rw [hf, Category.assoc, Category.assoc,
        show T₀.chart.hom.hom ≫ T₀.chart.inv.hom = 𝟙 _ from congrArg (·.hom) T₀.chart.hom_inv_id,
        Category.comp_id]
    rw [hcomp, ← globalFunctionsMap_comp_apply]
  apply (representedGlobalSectionsEvaluation T₁.U).symm.injective
  have htr2 : globalFunctionsMap yf (globalFunctionsMap T₀.chart.inv.hom r') =
      (representedGlobalSectionsEvaluation T₁.U).symm (f.appTop.hom (chartRingEquiv T₀ r)) := htr
  rw [← htr2, htr']
  exact (representedGlobalSectionsEvaluation T₁.U).symm_apply_apply _

set_option backward.isDefEq.respectTransparency false in
/-- The `ULift.down` linear equivalence between sections of `etaleModuleRealization` on a scheme
chart `T` and global sections of the pulled-back quasi-coherent module on `T.U`. -/
private def etaleModuleRealization_downEquiv {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (gX : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (T : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)) :
    letI : Module Γ(T.U, ⊤) ((etaleModuleRealization X Z gX N hN).val.obj (op T)) :=
      Module.compHom _ (chartRingEquiv T).symm.toRingHom
    ((etaleModuleRealization X Z gX N hN).val.obj (op T)) ≃ₗ[Γ(T.U, ⊤)]
      Γ((Scheme.Modules.pullback (schemeChartToBase T (ofPresheafHom gX.hom))).obj N, ⊤) :=
  letI : Module Γ(T.U, ⊤) ((etaleModuleRealization X Z gX N hN).val.obj (op T)) :=
    Module.compHom _ (chartRingEquiv T).symm.toRingHom
  { toFun := fun m => m.down
    invFun := fun s => ULift.up s
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun a m => by
      have h := etaleModuleRealization_smul_down X Z gX N hN T ((chartRingEquiv T).symm a) m
      have ha : representedGlobalSectionsEvaluation T.U
          (globalFunctionsMap T.chart.inv.hom ((chartRingEquiv T).symm a)) = a := by
        simpa [chartRingEquiv] using (chartRingEquiv T).apply_symm_apply a
      rw [ha] at h
      exact h }

/-- On affine schemes `U₁ ⟶ U₀` over `Z`, global sections of the pullback of a quasi-coherent
module `N` on `Z` satisfy base change along `Γ(U₀, ⊤) → Γ(U₁, ⊤)` compatibly with
`Scheme.Modules.bigSectionsRestrict`. -/
private theorem pullback_top_baseChange_equiv {Z U₀ U₁ : Scheme.{u}}
    [IsAffine U₀] [IsAffine U₁] (f : U₁ ⟶ U₀) (q₀ : U₀ ⟶ Z) (q₁ : U₁ ⟶ Z) (hq : f ≫ q₀ = q₁)
    (N : Z.Modules) [N.IsQuasicoherent] :
    letI : Algebra Γ(U₀, ⊤) Γ(U₁, ⊤) := f.appTop.hom.toAlgebra
    ∃ e : Γ(U₁, ⊤) ⊗[Γ(U₀, ⊤)] Γ((Scheme.Modules.pullback q₀).obj N, ⊤) ≃ₗ[Γ(U₁, ⊤)]
        Γ((Scheme.Modules.pullback q₁).obj N, ⊤),
      ∀ (a : Γ(U₁, ⊤)) (s : Γ((Scheme.Modules.pullback q₀).obj N, ⊤)),
        e (a ⊗ₜ[Γ(U₀, ⊤)] s) =
          a • (Scheme.Modules.bigSectionsRestrict N
            (Over.homMk (U := Over.mk q₁) (V := Over.mk q₀) f hq) s) := by
  letI : Algebra Γ(U₀, ⊤) Γ(U₁, ⊤) := f.appTop.hom.toAlgebra
  let N₀ : U₀.Modules := (Scheme.Modules.pullback q₀).obj N
  have : N₀.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback q₀ N
  let N₁ : U₁.Modules := (Scheme.Modules.pullback q₁).obj N
  let isoPull : (Scheme.Modules.pullback f).obj N₀ ≅ N₁ :=
    (Scheme.Modules.pullbackComp f q₀).app N ≪≫ (Scheme.Modules.pullbackCongr hq).app N
  let ePull : Γ((Scheme.Modules.pullback f).obj N₀, ⊤) ≃ₗ[Γ(U₁, ⊤)] Γ(N₁, ⊤) :=
    LinearEquiv.ofLinearMap (Scheme.Modules.Hom.appₗ isoPull.hom ⊤)
      (Scheme.Modules.Hom.appₗ isoPull.inv ⊤)
      (by rw [← Scheme.Modules.Hom.appₗ_comp, Iso.inv_hom_id, Scheme.Modules.Hom.appₗ_id])
      (by rw [← Scheme.Modules.Hom.appₗ_comp, Iso.hom_inv_id, Scheme.Modules.Hom.appₗ_id])
  letI : Module Γ(U₀, ⊤) Γ((Scheme.Modules.pullback f).obj N₀, ⊤) :=
    Module.compHom _ (algebraMap Γ(U₀, ⊤) Γ(U₁, ⊤))
  haveI : IsScalarTower Γ(U₀, ⊤) Γ(U₁, ⊤) Γ((Scheme.Modules.pullback f).obj N₀, ⊤) :=
    IsScalarTower.of_compHom _ _ _
  have halg : ∀ r : Γ(U₀, ⊤), algebraMap Γ(U₀, ⊤) Γ(U₁, ⊤) r =
      f.appLE ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) r := fun r => by
    change f.appTop.hom r = _
    have h := congrArg (fun k : Γ(U₀, ⊤) ⟶ Γ(U₁, ⊤) => k r)
      (Scheme.Hom.appLE_eq_app (f := f) (U := (⊤ : U₀.Opens)))
    simpa [Scheme.Hom.appTop, Scheme.Hom.preimage_top] using h.symm
  let pb : Γ(N₀, ⊤) →ₗ[Γ(U₀, ⊤)] Γ((Scheme.Modules.pullback f).obj N₀, ⊤) :=
    { toFun := f.pullbackSectionsLE N₀ ⊤ ⊤ (by rw [Scheme.Hom.preimage_top])
      map_add' := map_add _
      map_smul' := fun r s => by
        change f.pullbackSectionsLE N₀ ⊤ ⊤ _ (r • s) =
          algebraMap Γ(U₀, ⊤) Γ(U₁, ⊤) r • f.pullbackSectionsLE N₀ ⊤ ⊤ _ s
        rw [map_smulₛₗ, halg r] }
  have hBC : IsBaseChange Γ(U₁, ⊤) pb :=
    f.isBaseChange_pullbackSectionsLE N₀ (isAffineOpen_top U₀) (isAffineOpen_top U₁)
      (by rw [Scheme.Hom.preimage_top]) halg pb (fun _ => rfl)
  refine ⟨hBC.equiv.trans ePull, fun a s => ?_⟩
  change ePull (hBC.equiv (a ⊗ₜ[Γ(U₀, ⊤)] s)) = _
  rw [hBC.equiv_tmul, map_smul]
  congr 1
  have hbig := Scheme.Modules.bigSectionsRestrict_apply (F := N)
    (Over.homMk (U := Over.mk q₁) (V := Over.mk q₀) f hq) s
  have hpb : f.pullbackSectionsLE N₀ ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) s =
      f.pullbackSections N₀ ⊤ s := by
    simp
  change Scheme.Modules.Hom.appₗ isoPull.hom ⊤
      (f.pullbackSectionsLE N₀ ⊤ ⊤ (by rw [Scheme.Hom.preimage_top]) s) = _
  rw [Scheme.Modules.Hom.appₗ_apply, hpb]
  exact hbig.symm

/-- On affine scheme charts of an algebraic space, restriction in `etaleModuleRealization` of a
quasi-coherent module is base change along `dmEtaleChartMap`. -/
private theorem etaleModuleRealization_isBaseChange {X : AlgSpace.{u}} {Z : Scheme.{u}}
    (gX : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    {T₀ T₁ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    [IsAffine T₀.U] [IsAffine T₁.U] (g : T₁ ⟶ T₀) :
    let f := dmEtaleChartMap (Z := ofAlgSpace X) (W := T₀) (W' := T₁) g.hom
    letI : Algebra Γ(T₀.U, ⊤) Γ(T₁.U, ⊤) := f.appTop.hom.toAlgebra
    letI : Module Γ(T₀.U, ⊤) ((etaleModuleRealization X Z gX N hN).val.obj (op T₀)) :=
      Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
    letI : Module Γ(T₁.U, ⊤) ((etaleModuleRealization X Z gX N hN).val.obj (op T₁)) :=
      Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
    let res : ((etaleModuleRealization X Z gX N hN).val.obj (op T₀)) →
        ((etaleModuleRealization X Z gX N hN).val.obj (op T₁)) :=
      fun m => (etaleModuleRealization X Z gX N hN).val.map g.op m
    ∃ e : Γ(T₁.U, ⊤) ⊗[Γ(T₀.U, ⊤)] ((etaleModuleRealization X Z gX N hN).val.obj (op T₀)) ≃ₗ[Γ(T₁.U, ⊤)]
        ((etaleModuleRealization X Z gX N hN).val.obj (op T₁)),
      ∀ (a : Γ(T₁.U, ⊤)) (m : (etaleModuleRealization X Z gX N hN).val.obj (op T₀)),
        e (a ⊗ₜ[Γ(T₀.U, ⊤)] m) = a • res m := by
  intro f res
  letI : Algebra Γ(T₀.U, ⊤) Γ(T₁.U, ⊤) := f.appTop.hom.toAlgebra
  let M₀ := (etaleModuleRealization X Z gX N hN).val.obj (op T₀)
  let M₁ := (etaleModuleRealization X Z gX N hN).val.obj (op T₁)
  letI : Module Γ(T₀.U, ⊤) M₀ := Module.compHom M₀ (chartRingEquiv T₀).symm.toRingHom
  letI : Module Γ(T₁.U, ⊤) M₁ := Module.compHom M₁ (chartRingEquiv T₁).symm.toRingHom
  let q₀ : T₀.U ⟶ Z := schemeChartToBase T₀ (ofPresheafHom gX.hom)
  let q₁ : T₁.U ⟶ Z := schemeChartToBase T₁ (ofPresheafHom gX.hom)
  have hq : f ≫ q₀ = q₁ := dmEtaleChartMap_comp_schemeChartToBase g (ofPresheafHom gX.hom)
  haveI : N.IsQuasicoherent := hN
  obtain ⟨eScheme, hScheme⟩ := pullback_top_baseChange_equiv f q₀ q₁ hq N
  let eDown₀ : M₀ ≃ₗ[Γ(T₀.U, ⊤)] Γ((Scheme.Modules.pullback q₀).obj N, ⊤) :=
    etaleModuleRealization_downEquiv gX N hN T₀
  let eDown₁ : M₁ ≃ₗ[Γ(T₁.U, ⊤)] Γ((Scheme.Modules.pullback q₁).obj N, ⊤) :=
    etaleModuleRealization_downEquiv gX N hN T₁
  let equiv : Γ(T₁.U, ⊤) ⊗[Γ(T₀.U, ⊤)] M₀ ≃ₗ[Γ(T₁.U, ⊤)] M₁ :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(T₁.U, ⊤) Γ(T₁.U, ⊤)) eDown₀).trans
      (eScheme.trans eDown₁.symm)
  refine ⟨equiv, fun a m => ?_⟩
  apply eDown₁.injective
  rw [map_smul]
  change eDown₁ (eDown₁.symm (eScheme (a ⊗ₜ[Γ(T₀.U, ⊤)] eDown₀ m))) = a • eDown₁ (res m)
  rw [eDown₁.apply_symm_apply, hScheme a (eDown₀ m)]
  congr 1
  exact (etaleModuleRealization_map_down_eq X Z gX N hN g m).symm

/-- Given an isomorphism of `(relativeChartRestriction V).obj H` with an étale module realization,
construct the `Γ(T₁.U, ⊤)`-linear base-change equivalence along a morphism `g : T₁ ⟶ T₀` of
affine scheme charts over `V.V`. -/
private theorem realization_baseChange_equiv
    {X : StackInGroupoids.{u}}
    (Vchart : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (H : DifferentialStackModules X)
    (N : Vchart.U.Modules) (hN : N.IsQuasicoherent)
    (eH : (relativeChartRestriction Vchart.object).obj H ≅
      etaleModuleRealization Vchart.object.V Vchart.U Vchart.chart.hom N hN)
    {T₀ T₁ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace Vchart.object.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace Vchart.object.V).toSchPseudofunctor => A.object)}
    [IsAffine T₀.U] [IsAffine T₁.U] (g : T₁ ⟶ T₀) :
    let f := dmEtaleChartMap (Z := ofAlgSpace Vchart.object.V) (W := T₀) (W' := T₁) g.hom
    letI : Algebra Γ(T₀.U, ⊤) Γ(T₁.U, ⊤) := f.appTop.hom.toAlgebra
    letI : Module Γ(T₀.U, ⊤) (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₀)) :=
      Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
    letI : Module Γ(T₁.U, ⊤) (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₁)) :=
      Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
    let res : (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₀)) →
        (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₁)) :=
      fun s => ((relativeChartRestriction Vchart.object).obj H).val.map g.op s
    ∃ eqH : Γ(T₁.U, ⊤) ⊗[Γ(T₀.U, ⊤)]
        (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₀)) ≃ₗ[Γ(T₁.U, ⊤)]
        (((relativeChartRestriction Vchart.object).obj H).val.obj (op T₁)),
      ∀ (a : Γ(T₁.U, ⊤)) (s : ((relativeChartRestriction Vchart.object).obj H).val.obj (op T₀)),
        eqH (a ⊗ₜ[Γ(T₀.U, ⊤)] s) = a • res s := by
  intro f res
  letI : Algebra Γ(T₀.U, ⊤) Γ(T₁.U, ⊤) := f.appTop.hom.toAlgebra
  let V := Vchart.object
  letI : Module Γ(T₀.U, ⊤) ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₀)) :=
    Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
  letI : Module Γ(T₁.U, ⊤) ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₁)) :=
    Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
  letI : Module Γ(T₀.U, ⊤) ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₁)) :=
    Module.compHom _ (algebraMap Γ(T₀.U, ⊤) Γ(T₁.U, ⊤))
  haveI : IsScalarTower Γ(T₀.U, ⊤) Γ(T₁.U, ⊤)
      ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₁)) :=
    IsScalarTower.of_compHom _ _ _
  letI : Module Γ(T₀.U, ⊤) (((relativeChartRestriction V).obj H).val.obj (op T₀)) :=
    Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
  letI : Module Γ(T₁.U, ⊤) (((relativeChartRestriction V).obj H).val.obj (op T₁)) :=
    Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
  obtain ⟨eBC, hBC_tmul⟩ := etaleModuleRealization_isBaseChange Vchart.chart.hom N hN g
  let eH₀ : (((relativeChartRestriction V).obj H).val.obj (op T₀)) ≃ₗ[Γ(T₀.U, ⊤)]
      ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₀)) :=
    LinearEquiv.ofLinearMap
      { toFun := eH.hom.val.app (op T₀), map_add' := map_add _,
        map_smul' := fun a x => (eH.hom.val.app (op T₀)).hom.map_smul ((chartRingEquiv T₀).symm a) x }
      { toFun := eH.inv.val.app (op T₀), map_add' := map_add _,
        map_smul' := fun a x => (eH.inv.val.app (op T₀)).hom.map_smul ((chartRingEquiv T₀).symm a) x }
      (by ext x; exact congrArg (fun φ : (etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN) ⟶ _ => φ.val.app (op T₀) x) eH.inv_hom_id)
      (by ext x; exact congrArg (fun φ : (relativeChartRestriction V).obj H ⟶ _ => φ.val.app (op T₀) x) eH.hom_inv_id)
  let eH₁ : (((relativeChartRestriction V).obj H).val.obj (op T₁)) ≃ₗ[Γ(T₁.U, ⊤)]
      ((etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN).val.obj (op T₁)) :=
    LinearEquiv.ofLinearMap
      { toFun := eH.hom.val.app (op T₁), map_add' := map_add _,
        map_smul' := fun a x => (eH.hom.val.app (op T₁)).hom.map_smul ((chartRingEquiv T₁).symm a) x }
      { toFun := eH.inv.val.app (op T₁), map_add' := map_add _,
        map_smul' := fun a x => (eH.inv.val.app (op T₁)).hom.map_smul ((chartRingEquiv T₁).symm a) x }
      (by ext x; exact congrArg (fun φ : (etaleModuleRealization V.V Vchart.U Vchart.chart.hom N hN) ⟶ _ => φ.val.app (op T₁) x) eH.inv_hom_id)
      (by ext x; exact congrArg (fun φ : (relativeChartRestriction V).obj H ⟶ _ => φ.val.app (op T₁) x) eH.hom_inv_id)
  let eqH : Γ(T₁.U, ⊤) ⊗[Γ(T₀.U, ⊤)] (((relativeChartRestriction V).obj H).val.obj (op T₀)) ≃ₗ[Γ(T₁.U, ⊤)]
      (((relativeChartRestriction V).obj H).val.obj (op T₁)) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl Γ(T₁.U, ⊤) Γ(T₁.U, ⊤)) eH₀).trans
      (eBC.trans eH₁.symm)
  refine ⟨eqH, fun a s => ?_⟩
  apply eH₁.injective
  change eH₁ (eH₁.symm (eBC (a ⊗ₜ[Γ(T₀.U, ⊤)] eH₀ s))) = eH₁ (a • res s)
  rw [eH₁.apply_symm_apply, hBC_tmul, map_smul]
  congr 1
  exact (ConcreteCategory.congr_hom (eH.hom.val.naturality g.op) s).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport exactness `(pC = 0, d injective, ker pM ⊆ range d)` along a morphism `h : W ⟶ V`
from an affine étale chart `W` into an affine scheme chart `V` on which `C` and `M` are étale
realizations of quasi-coherent modules. -/
private theorem exact_of_realization_map
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (C M : DifferentialStackModules X) (d : C ⟶ M) (pC : C ⟶ C) (pM : M ⟶ M)
    (hComm : d ≫ pM = pC ≫ d)
    (Vchart : SchemeChartEtaleObjectData X.toSchPseudofunctor) [IsAffine Vchart.U]
    (Wobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U₁ : Scheme.{u}) [IsAffine U₁] (eW : Wobj.V ≅ AlgSpace.ofScheme.obj U₁)
    (h : Wobj ⟶ Vchart.object)
    (NC NM : Vchart.U.Modules) (hNC : NC.IsQuasicoherent) (hNM : NM.IsQuasicoherent)
    (eC : (relativeChartRestriction Vchart.object).obj C ≅
      etaleModuleRealization Vchart.object.V Vchart.U Vchart.chart.hom NC hNC)
    (eM : (relativeChartRestriction Vchart.object).obj M ≅
      etaleModuleRealization Vchart.object.V Vchart.U Vchart.chart.hom NM hNM)
    (hpC₀ : ∀ s : C.val.obj (op Vchart.object), pC.val.app (op Vchart.object) s = 0)
    (hdInj₀ : Function.Injective (d.val.app (op Vchart.object)))
    (hKer₀ : ∀ u : M.val.obj (op Vchart.object), pM.val.app (op Vchart.object) u = 0 →
      ∃ s : C.val.obj (op Vchart.object), d.val.app (op Vchart.object) s = u) :
    (∀ s : C.val.obj (op Wobj), pC.val.app (op Wobj) s = 0) ∧
    Function.Injective (d.val.app (op Wobj)) ∧
    (∀ u : M.val.obj (op Wobj), pM.val.app (op Wobj) u = 0 →
      ∃ s : C.val.obj (op Wobj), d.val.app (op Wobj) s = u) := by
  let V := Vchart.object
  let U₀ := Vchart.U
  have hidEt : IsEtaleSpaceHom (𝟙 V.V) :=
    iso_isEtaleSpaceHom (Iso.refl V.V)
  let idV : V.V ⟶ V.V := 𝟙 V.V
  let T₀data : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor :=
    { object := ⟨V.V, ofPresheafHom idV.hom, (isEtaleSpaceHom_iff idV).mp hidEt⟩
      U := U₀
      chart := Vchart.chart }
  let T₀ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object) :=
    T₀data
  have hhEt : IsEtaleSpaceHom (EtaleSiteHom.φ h) := etaleSiteHom_isEtale X hX h
  let T₁data : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor :=
    { object := ⟨Wobj.V, ofPresheafHom (EtaleSiteHom.φ h).hom,
        (isEtaleSpaceHom_iff (EtaleSiteHom.φ h)).mp hhEt⟩
      U := U₁
      chart := eW }
  let T₁ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object) :=
    T₁data
  let isoId : @Iso ((ofAlgSpace Wobj.V).toSchPseudofunctor ⟶ (ofAlgSpace V.V).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (ofPresheafHom (EtaleSiteHom.φ h).hom)
      ((ofPresheafHom (EtaleSiteHom.φ h).hom).vcomp (ofPresheafHom idV.hom)) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
        cases x with | up x => cases y with | up y =>
        cases x with | mk x => cases y with | mk y =>
        have hxy : x = y := Discrete.eq_of_hom f; subst hxy; rfl)))
      (fun {_ _} _ => by
        apply Cat.Hom₂.ext; ext x
        cases x with | up x => cases x with | mk x => exact Subsingleton.elim _ _)
  let hφ : Wobj.V ⟶ V.V := (h : EtaleSiteHom Wobj Vchart.object).φ
  let g_site_hom : EtaleSiteHom T₁.object T₀.object := ⟨hφ, isoId⟩
  let g_site : T₁ ⟶ T₀ := InducedCategory.homMk g_site_hom
  let isoV₀ : @Iso ((ofAlgSpace V.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((ofPresheafHom idV.hom).vcomp V.v)
      ((ofPresheafHom idV.hom).vcomp V.v) := Iso.refl _
  let e₀hom : (relativeChartSiteFunctor V).obj T₀ ⟶ V := ⟨idV, isoV₀⟩
  have : IsIso e₀hom.φ := inferInstanceAs (IsIso (𝟙 V.V))
  have : IsIso e₀hom := etaleSiteHom_isIso_of_underlying_isIso e₀hom
  let e₀ : (relativeChartSiteFunctor V).obj T₀ ≅ V := asIso e₀hom
  let idW : Wobj.V ⟶ Wobj.V := 𝟙 Wobj.V
  let idRT₁ : EtaleSiteHom ((relativeChartSiteFunctor V).obj T₁) ((relativeChartSiteFunctor V).obj T₁) :=
    𝟙 ((relativeChartSiteFunctor V).obj T₁)
  let isoW₁ : @Iso ((ofAlgSpace Wobj.V).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      Wobj.v
      ((ofPresheafHom idW.hom).vcomp ((ofPresheafHom (EtaleSiteHom.φ h).hom).vcomp V.v)) :=
    h.iso ≪≫ idRT₁.iso
  let e₁hom : Wobj ⟶ (relativeChartSiteFunctor V).obj T₁ := ⟨idW, isoW₁⟩
  have : IsIso e₁hom.φ := inferInstanceAs (IsIso (𝟙 Wobj.V))
  have : IsIso e₁hom := etaleSiteHom_isIso_of_underlying_isIso e₁hom
  let e₁ : Wobj ≅ (relativeChartSiteFunctor V).obj T₁ := asIso e₁hom
  let f : U₁ ⟶ U₀ := dmEtaleChartMap (Z := ofAlgSpace V.V) (W := T₀) (W' := T₁) g_site.hom
  have hfEt : Etale f := by
    rw [schemeYoneda_morphism_isEtale_iff U₀ U₁ f]
    have hmap : AlgSpace.ofScheme.map f = eW.inv ≫ EtaleSiteHom.φ h ≫ Vchart.chart.hom := by
      show AlgSpace.ofScheme.map (dmEtaleChartMap g_site.hom) = _
      rw [dmEtaleChartMap_def, Functor.map_preimage]
      rfl
    rw [hmap]
    exact isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom eW.symm)
      (isEtaleSpaceHom_comp _ _ hhEt (iso_isEtaleSpaceHom Vchart.chart))
  haveI : Flat f := inferInstance
  letI : Algebra Γ(U₀, ⊤) Γ(U₁, ⊤) := f.appTop.hom.toAlgebra
  haveI : Module.Flat Γ(U₀, ⊤) Γ(U₁, ⊤) := f.flat_appTop
  letI : Module Γ(U₀, ⊤) (((relativeChartRestriction V).obj C).val.obj (op T₀)) :=
    Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
  letI : Module Γ(U₁, ⊤) (((relativeChartRestriction V).obj C).val.obj (op T₁)) :=
    Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
  letI : Module Γ(U₀, ⊤) (((relativeChartRestriction V).obj M).val.obj (op T₀)) :=
    Module.compHom _ (chartRingEquiv T₀).symm.toRingHom
  letI : Module Γ(U₁, ⊤) (((relativeChartRestriction V).obj M).val.obj (op T₁)) :=
    Module.compHom _ (chartRingEquiv T₁).symm.toRingHom
  obtain ⟨eqC, hEqC_tmul⟩ := realization_baseChange_equiv Vchart C NC hNC eC g_site
  obtain ⟨eqM, hEqM_tmul⟩ := realization_baseChange_equiv Vchart M NM hNM eM g_site
  let resC : (((relativeChartRestriction V).obj C).val.obj (op T₀)) →
      (((relativeChartRestriction V).obj C).val.obj (op T₁)) :=
    fun s => ((relativeChartRestriction V).obj C).val.map g_site.op s
  let resM : (((relativeChartRestriction V).obj M).val.obj (op T₀)) →
      (((relativeChartRestriction V).obj M).val.obj (op T₁)) :=
    fun u => ((relativeChartRestriction V).obj M).val.map g_site.op u
  have hEqC : ∀ (a : Γ(U₁, ⊤)) (s : ((relativeChartRestriction V).obj C).val.obj (op T₀)),
      eqC (a ⊗ₜ[Γ(U₀, ⊤)] s) = a • resC s := hEqC_tmul
  have hEqM : ∀ (a : Γ(U₁, ⊤)) (s : ((relativeChartRestriction V).obj M).val.obj (op T₀)),
      eqM (a ⊗ₜ[Γ(U₀, ⊤)] s) = a • resM s := hEqM_tmul
  let d₀ : (((relativeChartRestriction V).obj C).val.obj (op T₀)) →ₗ[Γ(U₀, ⊤)]
      (((relativeChartRestriction V).obj M).val.obj (op T₀)) :=
    { toFun := ((relativeChartRestriction V).map d).val.app (op T₀)
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x =>
        (((relativeChartRestriction V).map d).val.app (op T₀)).hom.map_smul
          ((chartRingEquiv T₀).symm a) x }
  let pC₀ : (((relativeChartRestriction V).obj C).val.obj (op T₀)) →ₗ[Γ(U₀, ⊤)]
      (((relativeChartRestriction V).obj C).val.obj (op T₀)) :=
    { toFun := ((relativeChartRestriction V).map pC).val.app (op T₀)
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x =>
        (((relativeChartRestriction V).map pC).val.app (op T₀)).hom.map_smul
          ((chartRingEquiv T₀).symm a) x }
  let pM₀ : (((relativeChartRestriction V).obj M).val.obj (op T₀)) →ₗ[Γ(U₀, ⊤)]
      (((relativeChartRestriction V).obj M).val.obj (op T₀)) :=
    { toFun := ((relativeChartRestriction V).map pM).val.app (op T₀)
      map_add' := fun x y => map_add _ x y
      map_smul' := fun a x =>
        (((relativeChartRestriction V).map pM).val.app (op T₀)).hom.map_smul
          ((chartRingEquiv T₀).symm a) x }
  have hIsoMapBij : ∀ (H : DifferentialStackModules X)
      {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (e : A ≅ B),
      Function.Bijective (fun x : H.val.obj (op B) => (H.val.map e.hom.op x : H.val.obj (op A))) := by
    intro H A B e
    refine ⟨fun x y hxy => ?_, fun y => ⟨(H.val.map e.inv.op y : H.val.obj (op B)), ?_⟩⟩
    · have hcomp : ∀ z : H.val.obj (op B),
          (H.val.map e.inv.op (H.val.map e.hom.op z : H.val.obj (op A)) : H.val.obj (op B)) = z := fun z => by
        have h1 := ConcreteCategory.congr_hom (H.val.map_comp e.hom.op e.inv.op).symm z
        have h2 : e.hom.op ≫ e.inv.op = 𝟙 (op B) := by rw [← op_comp, e.inv_hom_id, op_id]
        have h3 : (H.val.map (e.hom.op ≫ e.inv.op) z : H.val.obj (op B)) = z := by
          rw [h2]
          exact ConcreteCategory.congr_hom (H.val.map_id (op B)) z
        exact h1.trans h3
      rw [← hcomp x, ← hcomp y]
      exact congrArg (fun z : H.val.obj (op A) => (H.val.map e.inv.op z : H.val.obj (op B))) hxy
    · have h1 := ConcreteCategory.congr_hom (H.val.map_comp e.inv.op e.hom.op).symm y
      have h2 : e.inv.op ≫ e.hom.op = 𝟙 (op A) := by rw [← op_comp, e.hom_inv_id, op_id]
      have h3 : (H.val.map (e.inv.op ≫ e.hom.op) y : H.val.obj (op A)) = y := by
        rw [h2]
        exact ConcreteCategory.congr_hom (H.val.map_id (op A)) y
      exact h1.trans h3
  have hNatApp : ∀ {H₁ H₂ : DifferentialStackModules X} (φ : H₁ ⟶ H₂)
      {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (u : A ⟶ B) (x : H₁.val.obj (op B)),
      φ.val.app (op A) (H₁.val.map u.op x : H₁.val.obj (op A)) =
        (H₂.val.map u.op (φ.val.app (op B) x) : H₂.val.obj (op A)) := by
    intro H₁ H₂ φ A B u x
    exact ConcreteCategory.congr_hom (φ.val.naturality u.op) x
  have hpC_T₀ : pC₀ = 0 := by
    apply LinearMap.ext; intro s
    obtain ⟨sV, rfl⟩ := (hIsoMapBij C e₀).2 s
    change pC.val.app (op ((relativeChartSiteFunctor V).obj T₀)) (C.val.map e₀.hom.op sV : _) = 0
    rw [hNatApp pC e₀.hom sV, hpC₀ sV, map_zero]
  have hComm_T₀ : pM₀.comp d₀ = 0 := by
    apply LinearMap.ext; intro s
    change pM.val.app (op ((relativeChartSiteFunctor V).obj T₀))
      (d.val.app (op ((relativeChartSiteFunctor V).obj T₀)) s) = 0
    have hc := congrArg (fun φ : C ⟶ M => φ.val.app (op ((relativeChartSiteFunctor V).obj T₀)) s) hComm
    have h0 : pC.val.app (op ((relativeChartSiteFunctor V).obj T₀)) s = 0 :=
      congrArg (fun φ : _ →ₗ[Γ(U₀, ⊤)] _ => φ s) hpC_T₀
    change pM.val.app (op ((relativeChartSiteFunctor V).obj T₀))
      (d.val.app (op ((relativeChartSiteFunctor V).obj T₀)) s) =
      d.val.app (op ((relativeChartSiteFunctor V).obj T₀))
        (pC.val.app (op ((relativeChartSiteFunctor V).obj T₀)) s) at hc
    rw [hc, h0, map_zero]
  have hdInj_T₀ : Function.Injective d₀ := by
    intro s₁ s₂ hs
    obtain ⟨s₁V, rfl⟩ := (hIsoMapBij C e₀).2 s₁
    obtain ⟨s₂V, rfl⟩ := (hIsoMapBij C e₀).2 s₂
    change d.val.app (op ((relativeChartSiteFunctor V).obj T₀)) (C.val.map e₀.hom.op s₁V : _) =
      d.val.app (op ((relativeChartSiteFunctor V).obj T₀)) (C.val.map e₀.hom.op s₂V : _) at hs
    rw [hNatApp d e₀.hom s₁V, hNatApp d e₀.hom s₂V] at hs
    rw [hdInj₀ ((hIsoMapBij M e₀).1 hs)]
  have hKer_T₀ : ∀ u, pM₀ u = 0 → u ∈ LinearMap.range d₀ := by
    intro u hu
    obtain ⟨uV, rfl⟩ := (hIsoMapBij M e₀).2 u
    change pM.val.app (op ((relativeChartSiteFunctor V).obj T₀)) (M.val.map e₀.hom.op uV : _) = 0 at hu
    rw [hNatApp pM e₀.hom uV] at hu
    have huV : pM.val.app (op V) uV = 0 := (hIsoMapBij M e₀).1 (hu.trans (map_zero _).symm)
    obtain ⟨sV, hsV⟩ := hKer₀ uV huV
    refine ⟨(C.val.map e₀.hom.op sV : _), ?_⟩
    change d.val.app (op ((relativeChartSiteFunctor V).obj T₀)) (C.val.map e₀.hom.op sV : _) = _
    rw [hNatApp d e₀.hom sV, hsV]
  have hT₁ := flat_base_change_conormal_exact_equiv (A' := Γ(U₁, ⊤)) d₀ pC₀ pM₀
    hpC_T₀ hComm_T₀ hdInj_T₀ hKer_T₀ eqC.symm.toEquiv eqM.symm.toEquiv
    (map_zero eqC.symm) (map_zero eqM.symm)
    (((relativeChartRestriction V).map d).val.app (op T₁))
    (((relativeChartRestriction V).map pC).val.app (op T₁))
    (((relativeChartRestriction V).map pM).val.app (op T₁))
    (fun s => by
      obtain ⟨t, rfl⟩ := eqC.surjective s
      change eqC.symm _ = LinearMap.lTensor Γ(U₁, ⊤) pC₀ (eqC.symm (eqC t))
      rw [LinearEquiv.symm_apply_apply]
      apply eqC.injective
      rw [LinearEquiv.apply_symm_apply]
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a x =>
        rw [hEqC, LinearMap.lTensor_tmul, hEqC]
        have hsmul : (((relativeChartRestriction V).map pC).val.app (op T₁)) (a • resC x) =
            a • (((relativeChartRestriction V).map pC).val.app (op T₁) (resC x)) :=
          (((relativeChartRestriction V).map pC).val.app (op T₁)).hom.map_smul
            ((chartRingEquiv T₁).symm a) (resC x)
        have hnat : ((relativeChartRestriction V).map pC).val.app (op T₁) (resC x) = resC (pC₀ x) :=
          ConcreteCategory.congr_hom (((relativeChartRestriction V).map pC).val.naturality g_site.op) x
        exact hsmul.trans (congrArg (a • ·) hnat))
    (fun s => by
      obtain ⟨t, rfl⟩ := eqC.surjective s
      change eqM.symm _ = LinearMap.lTensor Γ(U₁, ⊤) d₀ (eqC.symm (eqC t))
      rw [LinearEquiv.symm_apply_apply]
      apply eqM.injective
      rw [LinearEquiv.apply_symm_apply]
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a x =>
        rw [hEqC, LinearMap.lTensor_tmul, hEqM]
        have hsmul : (((relativeChartRestriction V).map d).val.app (op T₁)) (a • resC x) =
            a • (((relativeChartRestriction V).map d).val.app (op T₁) (resC x)) :=
          (((relativeChartRestriction V).map d).val.app (op T₁)).hom.map_smul
            ((chartRingEquiv T₁).symm a) (resC x)
        have hnat : ((relativeChartRestriction V).map d).val.app (op T₁) (resC x) = resM (d₀ x) :=
          ConcreteCategory.congr_hom (((relativeChartRestriction V).map d).val.naturality g_site.op) x
        exact hsmul.trans (congrArg (a • ·) hnat))
    (fun u => by
      obtain ⟨t, rfl⟩ := eqM.surjective u
      change eqM.symm _ = LinearMap.lTensor Γ(U₁, ⊤) pM₀ (eqM.symm (eqM t))
      rw [LinearEquiv.symm_apply_apply]
      apply eqM.injective
      rw [LinearEquiv.apply_symm_apply]
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul a x =>
        rw [hEqM, LinearMap.lTensor_tmul, hEqM]
        have hsmul : (((relativeChartRestriction V).map pM).val.app (op T₁)) (a • resM x) =
            a • (((relativeChartRestriction V).map pM).val.app (op T₁) (resM x)) :=
          (((relativeChartRestriction V).map pM).val.app (op T₁)).hom.map_smul
            ((chartRingEquiv T₁).symm a) (resM x)
        have hnat : ((relativeChartRestriction V).map pM).val.app (op T₁) (resM x) = resM (pM₀ x) :=
          ConcreteCategory.congr_hom (((relativeChartRestriction V).map pM).val.naturality g_site.op) x
        exact hsmul.trans (congrArg (a • ·) hnat))
  refine ⟨?_, ?_, ?_⟩
  · intro s
    obtain ⟨sT, rfl⟩ := (hIsoMapBij C e₁).2 s
    have h0 : pC.val.app (op ((relativeChartSiteFunctor V).obj T₁)) sT = 0 := hT₁.1 sT
    rw [hNatApp pC e₁.hom sT, h0, map_zero]
  · intro s₁ s₂ hs
    obtain ⟨s₁T, rfl⟩ := (hIsoMapBij C e₁).2 s₁
    obtain ⟨s₂T, rfl⟩ := (hIsoMapBij C e₁).2 s₂
    rw [hNatApp d e₁.hom s₁T, hNatApp d e₁.hom s₂T] at hs
    have hEq : s₁T = s₂T := hT₁.2.1 ((hIsoMapBij M e₁).1 hs)
    rw [hEq]
  · intro u hu
    obtain ⟨uT, rfl⟩ := (hIsoMapBij M e₁).2 u
    rw [hNatApp pM e₁.hom uT] at hu
    have huT : pM.val.app (op ((relativeChartSiteFunctor V).obj T₁)) uT = 0 :=
      (hIsoMapBij M e₁).1 (hu.trans (map_zero _).symm)
    obtain ⟨sT, hsT⟩ := hT₁.2.2 uT huT
    let sT' : C.val.obj (op ((relativeChartSiteFunctor V).obj T₁)) := sT
    have hsT' : d.val.app (op ((relativeChartSiteFunctor V).obj T₁)) sT' = uT := hsT
    refine ⟨(C.val.map e₁.hom.op sT' : _), ?_⟩
    rw [hNatApp d e₁.hom sT', hsT']

/-- If a covering family of affine scheme charts on a Deligne–Mumford stack `X` trivializes
`C` and `M` as étale realizations of quasi-coherent modules and satisfies the three exactness
conditions `(pC = 0, d injective, ker pM ⊆ range d)` on each chart of the family, then every
affine étale chart of `X` admits an étale cover on which the same three exactness conditions hold. -/
theorem exact_etaleCover_of_realizationCover
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (C M : DifferentialStackModules X) (d : C ⟶ M) (pC : C ⟶ C) (pM : M ⟶ M)
    (hComm : d ≫ pM = pC ≫ d)
    {ι : Type*} (chart : ι → SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (hAff : ∀ α : ι, IsAffine (chart α).U)
    (hCov : (etaleTopology X.toSchPseudofunctor).CoversTop (fun α : ι => (chart α).object))
    (hLocal : ∀ α : ι,
      ∃ (NC NM : (chart α).U.Modules) (hNC : NC.IsQuasicoherent) (hNM : NM.IsQuasicoherent),
        Nonempty ((relativeChartRestriction (chart α).object).obj C ≅
          etaleModuleRealization (chart α).object.V (chart α).U (chart α).chart.hom NC hNC) ∧
        Nonempty ((relativeChartRestriction (chart α).object).obj M ≅
          etaleModuleRealization (chart α).object.V (chart α).U (chart α).chart.hom NM hNM) ∧
        (∀ s : C.val.obj (op (chart α).object), pC.val.app (op (chart α).object) s = 0) ∧
        Function.Injective (d.val.app (op (chart α).object)) ∧
        ∀ u : M.val.obj (op (chart α).object), pM.val.app (op (chart α).object) u = 0 →
          ∃ s : C.val.obj (op (chart α).object), d.val.app (op (chart α).object) s = u) :
    ∀ U : AffineEtaleChart X,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        (∀ k : I, ∀ s : C.val.obj (op (W k)), pC.val.app (op (W k)) s = 0) ∧
        (∀ k : I, Function.Injective (d.val.app (op (W k)))) ∧
        (∀ k : I, ∀ u : M.val.obj (op (W k)),
          pM.val.app (op (W k)) u = 0 →
            ∃ s : C.val.obj (op (W k)), d.val.app (op (W k)) s = u) := by
  intro U
  let Ytop : Over U.object := Over.mk (𝟙 U.object)
  have hUaff : IsAffineEtaleObject U.object :=
    ⟨Spec U.A, inferInstance, ⟨U.chart ≪≫ AlgSpace.ofScheme.mapIso U.specIso⟩⟩
  let S : Sieve U.object := Sieve.ofObjects (fun α : ι => (chart α).object) U.object
  have hS : S ∈ etaleTopology X.toSchPseudofunctor U.object := hCov U.object
  let S' : Sieve Ytop := (Sieve.overEquiv Ytop).symm S
  have hS' : S' ∈ ((etaleTopology X.toSchPseudofunctor).over U.object) Ytop :=
    GrothendieckTopology.overEquiv_symm_mem_over (J := etaleTopology X.toSchPseudofunctor) Ytop S hS
  obtain ⟨n, W', j', hcov', hW'aff, hj'S⟩ :=
    affineSlice_finiteAffineSubcover X hX U.object hUaff S' hS'
  let W : ULift.{u} (Fin n) → AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    fun k => (W' k.down).left
  let g : ∀ k : ULift.{u} (Fin n), W k ⟶ U.object := fun k => (j' k.down).left
  have hCovMem : Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object := by
    rw [etalePrecoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · intro W₀ f hf
      rcases hf with ⟨k⟩
      exact etaleSiteHom_isEtale X hX (g k)
    · have hSieve : Sieve.generate (Presieve.ofArrows (fun k : Fin n => (W' k).left)
          (fun k : Fin n => (j' k).left)) ∈ etaleTopology X.toSchPseudofunctor U.object := by
        have h1 := (GrothendieckTopology.mem_over_iff _ _).1 hcov'
        rwa [Sieve.overEquiv_ofArrows] at h1
      intro x
      obtain ⟨Z, f, hf, y, hy⟩ := etaleTopology_pointSurj_of_mem X hX hSieve x
      rcases hf with ⟨Wk, a, b, hb, rfl⟩
      rcases hb with ⟨k⟩
      refine ⟨W (ULift.up k), g (ULift.up k), Presieve.ofArrows.mk (ULift.up k),
        Points.map (EtaleSiteHom.φ a).hom y, ?_⟩
      have hcomp : (EtaleSiteHom.φ (a ≫ g (ULift.up k))).hom =
          (EtaleSiteHom.φ a).hom ≫ (EtaleSiteHom.φ (g (ULift.up k))).hom := rfl
      rw [← hy, hcomp]
      exact (pointsMap_comp (EtaleSiteHom.φ a).hom (EtaleSiteHom.φ (g (ULift.up k))).hom y).symm
  have hEach : ∀ k : ULift.{u} (Fin n),
      (∀ s : C.val.obj (op (W k)), pC.val.app (op (W k)) s = 0) ∧
      Function.Injective (d.val.app (op (W k))) ∧
      (∀ u : M.val.obj (op (W k)), pM.val.app (op (W k)) u = 0 →
        ∃ s : C.val.obj (op (W k)), d.val.app (op (W k)) s = u) := by
    intro k
    have hgS : S (g k) := (Sieve.overEquiv_symm_iff S (j' k.down)).mp (hj'S k.down)
    obtain ⟨α, ⟨h⟩⟩ := (Sieve.mem_ofObjects_iff _ _).mp hgS
    obtain ⟨U₁, hU₁aff, ⟨eW⟩⟩ := hW'aff k.down
    haveI := hAff α
    haveI := hU₁aff
    obtain ⟨NC, NM, hNC, hNM, ⟨eC⟩, ⟨eM⟩, hpC₀, hdInj₀, hKer₀⟩ := hLocal α
    exact exact_of_realization_map hX C M d pC pM hComm (chart α) (W k) U₁ eW h
      NC NM hNC hNM eC eM hpC₀ hdInj₀ hKer₀
  exact ⟨ULift.{u} (Fin n), W, g, hCovMem, fun k => (hEach k).1,
    fun k => (hEach k).2.1, fun k => (hEach k).2.2⟩

end HodgeAtoms
