module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_composition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_restriction_automorphism.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smooth_derived_restriction_composition_public.smoothDerivedRestrictionComposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api.alpha_components
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] CategoryTheory.uliftCategory

local notation "Small" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Etale
local notation "Lisse" X:max => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X) @Smooth

private def twoIsoChartArrow {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (σ : s₁ ≅ s₂) (U : Small X) :
    (⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩ : Lisse Z) ⟶
      (⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩ : Lisse Z) :=
  let W₂ : Lisse Z := ⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩
  ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v σ ≪≫
    (show EtaleSiteHom W₂ W₂ from 𝟙 W₂).iso⟩

private theorem twoIsoChartArrow_iso_component {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (σ : s₁ ≅ s₂) (U : Small X) (T : Scheme.{u}ᵒᵖ) (x : U.V.obj.obj T) :
    ((twoIsoChartArrow hs₁ hs₂ σ U).iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (σ.hom.as.app ⟨T⟩).toNatTrans.app ((U.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
  let W₂ : Lisse Z := ⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩
  dsimp only [twoIsoChartArrow]
  rw [Iso.trans_hom]
  rw [show (((U.v ◁ᵢ σ).hom ≫ (show EtaleSiteHom W₂ W₂ from 𝟙 W₂).iso.hom).as.app ⟨T⟩) =
      ((U.v ◁ᵢ σ).hom.as.app ⟨T⟩) ≫
        ((show EtaleSiteHom W₂ W₂ from 𝟙 W₂).iso.hom.as.app ⟨T⟩) from rfl]
  rw [CategoryTheory.Cat.Hom₂.comp_app]
  rw [Bicategory.whiskerLeftIso_hom]
  rw [CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft_as_app]
  rw [CategoryTheory.Cat.whiskerLeft_app]
  rw [← EtaleSiteHom.alpha_hom_app (show EtaleSiteHom W₂ W₂ from 𝟙 W₂) T x]
  rw [etaleSiteHom_id_α_gen W₂ T x]
  exact Category.comp_id _

private theorem twoIsoChartArrow_refl {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s) (U : Small X) :
    twoIsoChartArrow hs hs (Iso.refl s) U =
      𝟙 (⟨U.V, U.v.vcomp s, smoothStackEtaleChartComp s hs U⟩ : Lisse Z) := by
  apply EtaleSiteHom.ext_α
  · rfl
  · intro T x
    apply heq_of_eq
    rw [EtaleSiteHom.alpha_hom_app, twoIsoChartArrow_iso_component, etaleSiteHom_id_α_gen]
    rfl

private theorem twoIsoChartArrow_trans {X Z : StackInGroupoids.{u}}
    {s₁ s₂ s₃ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hs₃ : IsRepresentableWith (HoldsViaSome @Smooth) s₃)
    (σ₁ : s₁ ≅ s₂) (σ₂ : s₂ ≅ s₃) (U : Small X) :
    twoIsoChartArrow hs₁ hs₃ (σ₁ ≪≫ σ₂) U =
      twoIsoChartArrow hs₁ hs₂ σ₁ U ≫ twoIsoChartArrow hs₂ hs₃ σ₂ U := by
  apply EtaleSiteHom.ext_α
  · rw [EtaleSiteHom.comp_φ]
    exact (Category.id_comp _).symm
  · intro T x
    apply heq_of_eq
    rw [etaleSiteHom_comp_α_hom_gen, EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app,
      EtaleSiteHom.alpha_hom_app]
    rw [twoIsoChartArrow_iso_component, twoIsoChartArrow_iso_component,
      twoIsoChartArrow_iso_component]
    rfl

private theorem twoIsoChartArrow_natural {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (σ : s₁ ≅ s₂) (U V : Small X) (g : U ⟶ V) :
    let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
    let h₁ : (⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩ : Lisse Z) ⟶
        (⟨V.V, V.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ V⟩ : Lisse Z) :=
      ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso s₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v s₁⟩
    let h₂ : (⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩ : Lisse Z) ⟶
        (⟨V.V, V.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ V⟩ : Lisse Z) :=
      ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso s₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v s₂⟩
    h₁ ≫ twoIsoChartArrow hs₁ hs₂ σ V = twoIsoChartArrow hs₁ hs₂ σ U ≫ h₂ := by
  intro m h₁ h₂
  apply EtaleSiteHom.ext_α
  · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
    change g.φ ≫ 𝟙 V.V = 𝟙 U.V ≫ g.φ
    simp only [Category.comp_id, Category.id_comp]
  · intro T x
    apply heq_of_eq
    rw [etaleSiteHom_comp_α_hom_gen, etaleSiteHom_comp_α_hom_gen]
    change (h₁.α T x).hom ≫ ((twoIsoChartArrow hs₁ hs₂ σ V).α T (g.φ.hom.app T x)).hom =
      ((twoIsoChartArrow hs₁ hs₂ σ U).α T x).hom ≫ (h₂.α T x).hom
    rw [EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app,
      EtaleSiteHom.alpha_hom_app]
    rw [chartMap_iso_component hs₁ U V g T x, chartMap_iso_component hs₂ U V g T x,
      twoIsoChartArrow_iso_component hs₁ hs₂ σ V T (g.φ.hom.app T x),
      twoIsoChartArrow_iso_component hs₁ hs₂ σ U T x]
    exact (σ.hom.as.app ⟨T⟩).toNatTrans.naturality (g.α T x).hom

private theorem twoIso_ringMap_compat {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) (σ : s₁ ≅ s₂) (U : Small X) :
    let H₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2
    let H₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2
    let c₁ := H₁.choose
    let c₂ := H₂.choose
    letI := H₁.choose_spec.choose
    letI := H₂.choose_spec.choose
    let hobj₁ := H₁.choose_spec.choose_spec.choose
    let hobj₂ := H₂.choose_spec.choose_spec.choose
    let η₁ := H₁.choose_spec.choose_spec.choose_spec.2.choose
    let η₂ := H₂.choose_spec.choose_spec.choose_spec.2.choose
    let f : c₁.obj U ⟶ c₂.obj U :=
      eqToHom (hobj₁ U) ≫ twoIsoChartArrow hs₁ hs₂ σ U ≫ eqToHom (hobj₂ U).symm
    ∀ r : ((sheafCompose (etaleTopology X.toSchPseudofunctor)
        (forget₂ CommRingCat RingCat.{u + 1})).obj
        (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U),
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map f.op
          ((((structureSheafComparison X).hom ≫ η₂).hom.app (op U)).hom r) =
        (((structureSheafComparison X).hom ≫ η₁).hom.app (op U)).hom r := by
  intro H₁ H₂ c₁ c₂ hobj₁ hobj₂ η₁ η₂ f r
  let K := etaleTopology X.toSchPseudofunctor
  let J := chartEtaleTopology Z.toSchPseudofunctor @Smooth
  let PZ := structurePresheaf Z.toSchPseudofunctor @Smooth ⋙
    forget₂ CommRingCat.{u + 1} RingCat.{u + 1}
  have hr := structurePresheaf_isSheaf X
  have hc : Presheaf.IsSheaf K (structurePresheaf X.toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp K (structurePresheaf X.toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hr
  let ir := isoSheafify K hr
  let ic := isoSheafify K hc
  let g : (structurePresheaf X.toSchPseudofunctor).obj (op U) := ic.inv.app (op U) r
  have hg : (toSheafify K (structurePresheaf X.toSchPseudofunctor)).app (op U) g = r := by
    rw [← isoSheafify_hom K hc]
    exact Iso.inv_hom_id_apply (ic.app (op U)) r
  have hcmp : (structureSheafComparison X).hom.hom.app (op U) r =
      (toSheafify K (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op U) g := by
    rw [← hg, ← isoSheafify_hom K hc, ← isoSheafify_hom K hr]
    apply (ConcreteCategory.bijective_of_isIso (ir.inv.app (op U))).injective
    refine (structureSheafComparison_hom_inv_app_apply hX hr hc U (ic.hom.app (op U) g)).trans ?_
    exact (Iso.hom_inv_id_apply (ic.app (op U)) g).trans
      (Iso.hom_inv_id_apply (ir.app (op U)) g).symm
  have hη₁ : η₁.hom.app (op U)
      ((toSheafify K (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op U) g) =
      (toSheafify J PZ).app (op (c₁.obj U))
        (eqToHom (congrArg (fun W : Lisse Z => PZ.obj (op W)) (hobj₁ U).symm) g) :=
    ConcreteCategory.congr_hom
      (H₁.choose_spec.choose_spec.choose_spec.2.choose_spec.2.2 (op U)) g
  have hη₂ : η₂.hom.app (op U)
      ((toSheafify K (structurePresheaf X.toSchPseudofunctor ⋙
        forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).app (op U) g) =
      (toSheafify J PZ).app (op (c₂.obj U))
        (eqToHom (congrArg (fun W : Lisse Z => PZ.obj (op W)) (hobj₂ U).symm) g) :=
    ConcreteCategory.congr_hom
      (H₂.choose_spec.choose_spec.choose_spec.2.choose_spec.2.2 (op U)) g
  change (chartStructureSheaf Z.toSchPseudofunctor @Smooth).obj.map f.op
      (η₂.hom.app (op U) ((structureSheafComparison X).hom.hom.app (op U) r)) =
    η₁.hom.app (op U) ((structureSheafComparison X).hom.hom.app (op U) r)
  rw [hcmp, hη₁, hη₂]
  have hnat := NatTrans.naturality_apply (toSheafify J PZ) f.op
    (eqToHom (congrArg (fun W : Lisse Z => PZ.obj (op W)) (hobj₂ U).symm) g)
  refine hnat.symm.trans (congrArg ((toSheafify J PZ).app (op (c₁.obj U))) ?_)
  have hpres : ∀ {A B : Lisse Z}
      (e₁ : A = ⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩)
      (e₂ : B = ⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩)
      (β : (⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩ : Lisse Z) ⟶
        ⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩),
      β.φ = 𝟙 U.V →
      PZ.map (eqToHom e₁ ≫ β ≫ eqToHom e₂.symm).op
          (eqToHom (congrArg (fun W : Lisse Z => PZ.obj (op W)) e₂.symm) g) =
        eqToHom (congrArg (fun W : Lisse Z => PZ.obj (op W)) e₁.symm) g := by
    intro A B e₁ e₂ β hβ
    subst e₁
    subst e₂
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id, RingCat.hom_id,
      RingHom.id_apply]
    change globalFunctionsMap β.φ.hom g = g
    rw [hβ]
    exact congrFun (congrArg DFunLike.coe (globalFunctionsMap_id U.V.obj)) g
  exact hpres (hobj₁ U) (hobj₂ U) (twoIsoChartArrow hs₁ hs₂ σ U) rfl

private def smoothRestrictionTwoHomPushforward {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) (σ : s₁ ≅ s₂) :
    let H₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2
    let H₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2
    letI := H₁.choose_spec.choose
    letI := H₂.choose_spec.choose
    let φ₁ := (structureSheafComparison X).hom ≫ H₁.choose_spec.choose_spec.choose_spec.2.choose
    let φ₂ := (structureSheafComparison X).hom ≫ H₂.choose_spec.choose_spec.choose_spec.2.choose
    SheafOfModules.pushforward.{u + 1} φ₂ ⟶ SheafOfModules.pushforward.{u + 1} φ₁ := by
  intro H₁ H₂ φ₁ φ₂
  letI := H₁.choose_spec.choose
  letI := H₂.choose_spec.choose
  let c₁ := H₁.choose
  let c₂ := H₂.choose
  let hobj₁ := H₁.choose_spec.choose_spec.choose
  let hobj₂ := H₂.choose_spec.choose_spec.choose
  let hmap₁ := H₁.choose_spec.choose_spec.choose_spec.1
  let hmap₂ := H₂.choose_spec.choose_spec.choose_spec.1
  let f : ∀ U : Small X, c₁.obj U ⟶ c₂.obj U := fun U =>
    eqToHom (hobj₁ U) ≫ twoIsoChartArrow hs₁ hs₂ σ U ≫ eqToHom (hobj₂ U).symm
  have hf_nat : ∀ {U V : Small X} (g : U ⟶ V), c₁.map g ≫ f V = f U ≫ c₂.map g := by
    intro U V g
    let m := HodgeAtoms.Stack.ofPresheafHom g.φ.hom
    let h₁ : (⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩ : Lisse Z) ⟶
        (⟨V.V, V.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ V⟩ : Lisse Z) :=
      ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso s₁ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v s₁⟩
    let h₂ : (⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩ : Lisse Z) ⟶
        (⟨V.V, V.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ V⟩ : Lisse Z) :=
      ⟨g.φ, Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) g.iso s₂ ≪≫
        Bicategory.associator (B := SchPseudofunctor.{u}) m V.v s₂⟩
    have hg₁ : c₁.map g = eqToHom (hobj₁ U) ≫ h₁ ≫ eqToHom (hobj₁ V).symm :=
      (CategoryTheory.conj_eqToHom_iff_heq _ _ (hobj₁ U) (hobj₁ V)).mpr (hmap₁ U V g)
    have hg₂ : c₂.map g = eqToHom (hobj₂ U) ≫ h₂ ≫ eqToHom (hobj₂ V).symm :=
      (CategoryTheory.conj_eqToHom_iff_heq _ _ (hobj₂ U) (hobj₂ V)).mpr (hmap₂ U V g)
    have hnat : h₁ ≫ twoIsoChartArrow hs₁ hs₂ σ V = twoIsoChartArrow hs₁ hs₂ σ U ≫ h₂ :=
      twoIsoChartArrow_natural hs₁ hs₂ σ U V g
    dsimp only [f]
    rw [hg₁, hg₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc h₁ (twoIsoChartArrow hs₁ hs₂ σ V), hnat, Category.assoc]
  exact
    { app := fun M =>
        ⟨{ app := fun U =>
            { hom' :=
              { toFun := fun z =>
                  M.val.map (f U.unop).op (show M.val.obj (c₂.op.obj U) from z)
                map_add' := fun x y =>
                  LinearMap.map_add (M.val.map (f U.unop).op).hom x y
                map_smul' := fun r z => by
                  change M.val.map (f U.unop).op
                      ((φ₂.hom.app U).hom r • (show M.val.obj (c₂.op.obj U) from z)) =
                    (φ₁.hom.app U).hom r •
                      (show M.val.obj (c₁.op.obj U) from
                        M.val.map (f U.unop).op (show M.val.obj (c₂.op.obj U) from z))
                  rw [PresheafOfModules.map_smul]
                  exact congrArg (· • _)
                    (twoIso_ringMap_compat hs₁ hs₂ hX σ U.unop r) } }
           naturality := fun {U V} k => by
             apply ModuleCat.hom_ext
             ext z
             simp only [ModuleCat.comp_apply, ModuleCat.restrictScalars.map_apply]
             change M.val.map (f V.unop).op
                 ((ConcreteCategory.hom (((SheafOfModules.pushforward φ₂).obj M).val.map k)) z) =
               (ConcreteCategory.hom (((SheafOfModules.pushforward φ₁).obj M).val.map k))
                 (M.val.map (f U.unop).op z)
             have h1 : ∀ w : ↥(((SheafOfModules.pushforward φ₂).obj M).val.obj U),
                 (ConcreteCategory.hom (((SheafOfModules.pushforward φ₂).obj M).val.map k)) w =
                   (ConcreteCategory.hom (M.val.map (c₂.map k.unop).op)) w :=
               fun w => PresheafOfModules.pushforward_obj_map_apply φ₂.hom M.val k w
             have h2 : ∀ w : ↥(((SheafOfModules.pushforward φ₁).obj M).val.obj U),
                 (ConcreteCategory.hom (((SheafOfModules.pushforward φ₁).obj M).val.map k)) w =
                   (ConcreteCategory.hom (M.val.map (c₁.map k.unop).op)) w :=
               fun w => PresheafOfModules.pushforward_obj_map_apply φ₁.hom M.val k w
             rw [h1 z, h2 (M.val.map (f U.unop).op z)]
             rw [← PresheafOfModules.map_comp_apply (M := M.val) (c₂.map k.unop).op (f V.unop).op z,
               ← PresheafOfModules.map_comp_apply (M := M.val) (f U.unop).op (c₁.map k.unop).op z]
             have hcomp : (c₂.map k.unop).op ≫ (f V.unop).op =
                 (f U.unop).op ≫ (c₁.map k.unop).op :=
               (congrArg Quiver.Hom.op (hf_nat k.unop)).symm
             rw [hcomp] }⟩
      naturality := fun {M M'} ψ => by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro U
        apply ModuleCat.hom_ext
        ext z
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp]
        change M'.val.map (f U.unop).op ((ConcreteCategory.hom (ψ.val.app (c₂.op.obj U))) z) =
          (ConcreteCategory.hom (ψ.val.app (c₁.op.obj U))) (M.val.map (f U.unop).op z)
        exact (PresheafOfModules.naturality_apply ψ.val (f U.unop).op z).symm }

private theorem smoothRestrictionTwoHomPushforward_comp {X Z : StackInGroupoids.{u}}
    {s₁ s₂ s₃ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hs₃ : IsRepresentableWith (HoldsViaSome @Smooth) s₃)
    (hX : IsDeligneMumford X) (σ₁ : s₁ ≅ s₂) (σ₂ : s₂ ≅ s₃) :
    smoothRestrictionTwoHomPushforward hs₂ hs₃ hX σ₂ ≫
      smoothRestrictionTwoHomPushforward hs₁ hs₂ hX σ₁ =
    smoothRestrictionTwoHomPushforward hs₁ hs₃ hX (σ₁ ≪≫ σ₂) := by
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext z
  simp only [NatTrans.comp_app, SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  let hobj₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2.choose_spec.choose_spec.choose
  let hobj₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2.choose_spec.choose_spec.choose
  let hobj₃ := (smoothAtlasModuleRestriction s₃ hs₃ hX).choose_spec.2.2.2.choose_spec.choose_spec.choose
  change M.val.map (eqToHom (hobj₁ U.unop) ≫ twoIsoChartArrow hs₁ hs₂ σ₁ U.unop ≫ eqToHom (hobj₂ U.unop).symm).op
      (M.val.map (eqToHom (hobj₂ U.unop) ≫ twoIsoChartArrow hs₂ hs₃ σ₂ U.unop ≫ eqToHom (hobj₃ U.unop).symm).op z) =
    M.val.map (eqToHom (hobj₁ U.unop) ≫ twoIsoChartArrow hs₁ hs₃ (σ₁ ≪≫ σ₂) U.unop ≫ eqToHom (hobj₃ U.unop).symm).op z
  rw [← PresheafOfModules.map_comp_apply (M := M.val), ← op_comp]
  have hmor : (eqToHom (hobj₁ U.unop) ≫ twoIsoChartArrow hs₁ hs₂ σ₁ U.unop ≫ eqToHom (hobj₂ U.unop).symm) ≫
      (eqToHom (hobj₂ U.unop) ≫ twoIsoChartArrow hs₂ hs₃ σ₂ U.unop ≫ eqToHom (hobj₃ U.unop).symm) =
      eqToHom (hobj₁ U.unop) ≫ twoIsoChartArrow hs₁ hs₃ (σ₁ ≪≫ σ₂) U.unop ≫ eqToHom (hobj₃ U.unop).symm := by
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (twoIsoChartArrow hs₁ hs₂ σ₁ U.unop), ← twoIsoChartArrow_trans]
  have hmap_eq : ∀ {A B : Lisse Z} {m₁ m₂ : A ⟶ B}, m₁ = m₂ →
      ∀ (w : M.val.obj (op B)), M.val.map m₁.op w = M.val.map m₂.op w := by
    rintro A B m₁ _ rfl w
    rfl
  exact hmap_eq hmor z

private theorem smoothRestrictionTwoHomPushforward_id {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
    (hX : IsDeligneMumford X) :
    smoothRestrictionTwoHomPushforward hs hs hX (Iso.refl s) = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  ext z
  simp only [NatTrans.id_app, SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id]
  change M.val.map (eqToHom ((smoothAtlasModuleRestriction s hs hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U.unop) ≫
      twoIsoChartArrow hs hs (Iso.refl s) U.unop ≫
      eqToHom ((smoothAtlasModuleRestriction s hs hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U.unop).symm).op z = z
  have h1 : (eqToHom ((smoothAtlasModuleRestriction s hs hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U.unop) ≫
      twoIsoChartArrow hs hs (Iso.refl s) U.unop ≫
      eqToHom ((smoothAtlasModuleRestriction s hs hX).choose_spec.2.2.2.choose_spec.choose_spec.choose U.unop).symm) = 𝟙 _ := by
    rw [twoIsoChartArrow_refl, Category.id_comp, eqToHom_trans, eqToHom_refl]
  rw [h1]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) z

private def smoothRestrictionTwoIsoPushforward {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) (σ : s₁ ≅ s₂) :
    let H₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2
    let H₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2
    letI := H₁.choose_spec.choose
    letI := H₂.choose_spec.choose
    let φ₁ := (structureSheafComparison X).hom ≫ H₁.choose_spec.choose_spec.choose_spec.2.choose
    let φ₂ := (structureSheafComparison X).hom ≫ H₂.choose_spec.choose_spec.choose_spec.2.choose
    SheafOfModules.pushforward.{u + 1} φ₂ ≅ SheafOfModules.pushforward.{u + 1} φ₁ where
  hom := smoothRestrictionTwoHomPushforward hs₁ hs₂ hX σ
  inv := smoothRestrictionTwoHomPushforward hs₂ hs₁ hX σ.symm
  hom_inv_id := by
    rw [smoothRestrictionTwoHomPushforward_comp]
    have h : σ.symm ≪≫ σ = Iso.refl s₂ := Iso.symm_self_id σ
    rw [h, smoothRestrictionTwoHomPushforward_id]
  inv_hom_id := by
    rw [smoothRestrictionTwoHomPushforward_comp]
    have h : σ ≪≫ σ.symm = Iso.refl s₁ := Iso.self_symm_id σ
    rw [h, smoothRestrictionTwoHomPushforward_id]

private def transportFunctorIso {C D : Type*} [Category C] [Category D]
    {F₁ F₂ G₁ G₂ : C ⥤ D} (h₁ : F₁ = G₁) (h₂ : F₂ = G₂) (e : G₂ ≅ G₁) : F₂ ≅ F₁ :=
  eqToIso h₂ ≪≫ e ≪≫ (eqToIso h₁).symm

/-- The natural isomorphism between smooth atlas module restrictions induced by a 2-isomorphism
`σ : s₁ ≅ s₂` of representable smooth morphisms (contravariant in `σ`). -/
def smoothRestrictionTwoIso {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) (σ : s₁ ≅ s₂) :
    (smoothAtlasModuleRestriction s₂ hs₂ hX).choose ≅
      (smoothAtlasModuleRestriction s₁ hs₁ hX).choose :=
  let H₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2
  let H₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2
  letI := H₁.choose_spec.choose
  letI := H₂.choose_spec.choose
  transportFunctorIso
    H₁.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
    H₂.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
    (smoothRestrictionTwoIsoPushforward hs₁ hs₂ hX σ)

private theorem transportFunctorIso_hom_heq {X Z : StackInGroupoids.{u}}
    {F₁ F₂ G₁ G₂ : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤
      DifferentialStackModules X}
    (h₁ : F₁ = G₁) (h₂ : F₂ = G₂) (e : G₂ ≅ G₁)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : Small X) (x : (F₂.obj M).val.obj (op U)) (y : (G₂.obj M).val.obj (op U))
    (hxy : HEq x y) :
    HEq (((transportFunctorIso h₁ h₂ e).hom.app M).val.app (op U) x)
      ((e.hom.app M).val.app (op U) y) := by
  subst h₁
  subst h₂
  cases eq_of_heq hxy
  simp only [transportFunctorIso, eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  exact HEq.rfl

private theorem lisseModule_map_conj_heq {Z : StackInGroupoids.{u}}
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    {A₁ A₂ W₁ W₂ : Lisse Z} (e₁ : A₁ = W₁) (e₂ : A₂ = W₂) (β : W₁ ⟶ W₂)
    (x : M.val.obj (op A₂)) (y : M.val.obj (op W₂)) (hxy : HEq x y) :
    HEq (M.val.map (eqToHom e₁ ≫ β ≫ eqToHom e₂.symm).op x) (M.val.map β.op y) := by
  subst e₁
  subst e₂
  cases eq_of_heq hxy
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- On sections over any small étale chart `U`, `smoothRestrictionTwoIso` acts via restriction
along the chart arrow induced by `σ`. -/
theorem smoothRestrictionTwoIso_hom_section {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) (σ : s₁ ≅ s₂)
    (M : SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor @Etale)
    (x : ((smoothAtlasModuleRestriction s₂ hs₂ hX).choose.obj M).val.obj (op U)) :
    let W₁ : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
      ⟨U.V, U.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U⟩
    let W₂ : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor @Smooth :=
      ⟨U.V, U.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U⟩
    let β : W₁ ⟶ W₂ :=
      ⟨𝟙 U.V, Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) U.v σ ≪≫
        (show EtaleSiteHom W₂ W₂ from 𝟙 W₂).iso⟩
    smoothRestrictionSectionEquiv s₁ hs₁ hX M U
      (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.app M).val.app (op U) x) =
    M.val.map β.op (smoothRestrictionSectionEquiv s₂ hs₂ hX M U x) := by
  intro W₁ W₂ β
  let H₁ := (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.2.2.2
  let H₂ := (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.2.2.2
  let _ := H₁.choose_spec.choose
  let _ := H₂.choose_spec.choose
  have hF₁ := H₁.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
  have hF₂ := H₂.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
  let y : ((SheafOfModules.pushforward.{u + 1}
      ((structureSheafComparison X).hom ≫ H₂.choose_spec.choose_spec.choose_spec.2.choose)).obj M).val.obj (op U) :=
    cast (congrArg (fun G : SheafOfModules.{u + 1}
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
      ↥((G.obj M).val.obj (op U))) hF₂) x
  have hxy : HEq x y := (cast_heq _ x).symm
  have h1 : HEq (smoothRestrictionSectionEquiv s₁ hs₁ hX M U
      (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.app M).val.app (op U) x))
      (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.app M).val.app (op U) x) :=
    smoothRestrictionSectionEquiv_heq s₁ hs₁ hX M U _
  have h2 : HEq (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.app M).val.app (op U) x)
      (((smoothRestrictionTwoIsoPushforward hs₁ hs₂ hX σ).hom.app M).val.app (op U) y) :=
    transportFunctorIso_hom_heq hF₁ hF₂ (smoothRestrictionTwoIsoPushforward hs₁ hs₂ hX σ) M U x y hxy
  dsimp only [smoothRestrictionTwoIsoPushforward, smoothRestrictionTwoHomPushforward] at h2
  have h3 : HEq (M.val.map (eqToHom (H₁.choose_spec.choose_spec.choose U) ≫
      twoIsoChartArrow hs₁ hs₂ σ U ≫
      eqToHom (H₂.choose_spec.choose_spec.choose U).symm).op
      (show M.val.obj (op (H₂.choose.obj U)) from y))
      (M.val.map β.op (smoothRestrictionSectionEquiv s₂ hs₂ hX M U x)) :=
    lisseModule_map_conj_heq M (H₁.choose_spec.choose_spec.choose U)
      (H₂.choose_spec.choose_spec.choose U) β y
      (smoothRestrictionSectionEquiv s₂ hs₂ hX M U x)
      (hxy.symm.trans (smoothRestrictionSectionEquiv_heq s₂ hs₂ hX M U x).symm)
  exact eq_of_heq (h1.trans (h2.trans h3))

/-- The smooth restriction 2-cell isomorphism sends the identity 2-isomorphism to the identity. -/
theorem smoothRestrictionTwoIso_refl {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
    (hX : IsDeligneMumford X) :
    smoothRestrictionTwoIso hs hs hX (Iso.refl s) = Iso.refl _ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (smoothRestrictionSectionEquiv s hs hX M U.unop).injective
  refine (smoothRestrictionTwoIso_hom_section hs hs hX (Iso.refl s) M U.unop x).trans ?_
  have hβ : twoIsoChartArrow hs hs (Iso.refl s) U.unop =
      𝟙 (⟨U.unop.V, U.unop.v.vcomp s, smoothStackEtaleChartComp s hs U.unop⟩ : Lisse Z) :=
    twoIsoChartArrow_refl hs U.unop
  change M.val.map (twoIsoChartArrow hs hs (Iso.refl s) U.unop).op
      (smoothRestrictionSectionEquiv s hs hX M U.unop x) =
    smoothRestrictionSectionEquiv s hs hX M U.unop x
  rw [hβ]
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id _) _

/-- The smooth restriction 2-cell isomorphism is contravariantly functorial in vertical
composition of 2-isomorphisms. -/
theorem smoothRestrictionTwoIso_trans {X Z : StackInGroupoids.{u}}
    {s₁ s₂ s₃ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hs₃ : IsRepresentableWith (HoldsViaSome @Smooth) s₃)
    (hX : IsDeligneMumford X) (σ₁ : s₁ ≅ s₂) (σ₂ : s₂ ≅ s₃) :
    smoothRestrictionTwoIso hs₁ hs₃ hX (σ₁ ≪≫ σ₂) =
      smoothRestrictionTwoIso hs₂ hs₃ hX σ₂ ≪≫ smoothRestrictionTwoIso hs₁ hs₂ hX σ₁ := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (smoothRestrictionSectionEquiv s₁ hs₁ hX M U.unop).injective
  refine (smoothRestrictionTwoIso_hom_section hs₁ hs₃ hX (σ₁ ≪≫ σ₂) M U.unop x).trans ?_
  have hβ : twoIsoChartArrow hs₁ hs₃ (σ₁ ≪≫ σ₂) U.unop =
      twoIsoChartArrow hs₁ hs₂ σ₁ U.unop ≫ twoIsoChartArrow hs₂ hs₃ σ₂ U.unop :=
    twoIsoChartArrow_trans hs₁ hs₂ hs₃ σ₁ σ₂ U.unop
  change M.val.map (twoIsoChartArrow hs₁ hs₃ (σ₁ ≪≫ σ₂) U.unop).op
      (smoothRestrictionSectionEquiv s₃ hs₃ hX M U.unop x) = _
  have hcomp : M.val.map (twoIsoChartArrow hs₁ hs₂ σ₁ U.unop ≫
      twoIsoChartArrow hs₂ hs₃ σ₂ U.unop).op
      (smoothRestrictionSectionEquiv s₃ hs₃ hX M U.unop x) =
    M.val.map (twoIsoChartArrow hs₁ hs₂ σ₁ U.unop).op
      (M.val.map (twoIsoChartArrow hs₂ hs₃ σ₂ U.unop).op
        (smoothRestrictionSectionEquiv s₃ hs₃ hX M U.unop x)) :=
    ConcreteCategory.congr_hom (M.val.presheaf.map_comp _ _) _
  rw [hβ, hcomp]
  dsimp only [twoIsoChartArrow]
  rw [← smoothRestrictionTwoIso_hom_section hs₂ hs₃ hX σ₂ M U.unop x,
    ← smoothRestrictionTwoIso_hom_section hs₁ hs₂ hX σ₁ M U.unop _]
  rfl

/-- For an endomorphism 2-isomorphism `τ : s ≅ s`, `smoothRestrictionTwoIso` agrees with the
chosen automorphism from `smoothRestrictionAutomorphism_exists`. -/
theorem smoothRestrictionTwoIso_eq_automorphism {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
    (hX : IsDeligneMumford X) (τ : s ≅ s) :
    smoothRestrictionTwoIso hs hs hX τ =
      (smoothRestrictionAutomorphism_exists hs hX τ).choose := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let H := (smoothAtlasModuleRestriction s hs hX).choose_spec.2.2.2
  let c := H.choose
  let _ := H.choose_spec.choose
  let hobj := H.choose_spec.choose_spec.choose
  let W : Lisse Z := ⟨U.unop.V, U.unop.v.vcomp s, smoothStackEtaleChartComp s hs U.unop⟩
  let β : W ⟶ W := twoIsoChartArrow hs hs τ U.unop
  let f : c.obj U.unop ⟶ c.obj U.unop := eqToHom (hobj U.unop) ≫ β ≫ eqToHom (hobj U.unop).symm
  have hspec := (smoothRestrictionAutomorphism_exists hs hX τ).choose_spec M U.unop
  have hdom : ↥(((smoothAtlasModuleRestriction s hs hX).choose.obj M).val.obj U) =
      ↥(M.val.obj (op (c.obj U.unop))) :=
    congrArg (fun G : SheafOfModules.{u + 1}
      (chartStructureSheaf Z.toSchPseudofunctor @Smooth) ⥤ DifferentialStackModules X =>
      ↥((G.obj M).val.obj U)) H.choose_spec.choose_spec.choose_spec.2.choose_spec.2.1
  have happ : ∀ {α α' β₁ β₂ : Type (u + 1)} {g₁ : α → β₁} {g₂ : α' → β₂}
      (hg : HEq g₁ g₂) {a : α} {a' : α'} (ha : HEq a a') (hα : α = α') (hβ : β₁ = β₂),
      HEq (g₁ a) (g₂ a') := by
    intro α α' β₁ β₂ g₁ g₂ hg a a' ha hα hβ
    subst hα
    subst hβ
    cases eq_of_heq hg
    cases eq_of_heq ha
    exact HEq.rfl
  let x' : M.val.obj (op (c.obj U.unop)) := cast hdom x
  have hx' : HEq x x' := (cast_heq hdom x).symm
  have hθ : HEq ((((smoothRestrictionAutomorphism_exists hs hX τ).choose.hom.app M).val.app U) x)
      (M.val.map f.op x') :=
    happ hspec hx' hdom hdom
  have hθ_sec : HEq ((((smoothRestrictionAutomorphism_exists hs hX τ).choose.hom.app M).val.app U) x)
      (M.val.map β.op (smoothRestrictionSectionEquiv s hs hX M U.unop x)) :=
    hθ.trans (lisseModule_map_conj_heq M (hobj U.unop) (hobj U.unop) β x'
      (smoothRestrictionSectionEquiv s hs hX M U.unop x)
      (hx'.symm.trans (smoothRestrictionSectionEquiv_heq s hs hX M U.unop x).symm))
  have htwo_sec : HEq ((((smoothRestrictionTwoIso hs hs hX τ).hom.app M).val.app U) x)
      (M.val.map β.op (smoothRestrictionSectionEquiv s hs hX M U.unop x)) :=
    (smoothRestrictionSectionEquiv_heq s hs hX M U.unop _).symm.trans
      (heq_of_eq (smoothRestrictionTwoIso_hom_section hs hs hX τ M U.unop x))
  exact eq_of_heq (htwo_sec.trans hθ_sec.symm)

/-- The derived-category natural isomorphism between smooth atlas derived restrictions induced by
a 2-isomorphism `σ : s₁ ≅ s₂` (contravariant in `σ`). -/
def smoothDerivedRestrictionTwoIso {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    (σ : s₁ ≅ s₂) :
    smoothAtlasDerivedRestriction s₂ hs₂ hX ≅ smoothAtlasDerivedRestriction s₁ hs₁ hX := by
  let R := chartStructureSheaf Z.toSchPseudofunctor @Smooth
  letI := HasDerivedCategory.standard (SheafOfModules.{u + 1} R)
  let h₁ := smoothAtlasModuleRestriction s₁ hs₁ hX
  let h₂ := smoothAtlasModuleRestriction s₂ hs₂ hX
  let F₁ := h₁.choose
  let F₂ := h₂.choose
  letI : F₁.Additive := h₁.choose_spec.1
  letI : Limits.PreservesFiniteLimits F₁ := h₁.choose_spec.2.1
  letI : Limits.PreservesFiniteColimits F₁ := h₁.choose_spec.2.2.1
  letI : F₂.Additive := h₂.choose_spec.1
  letI : Limits.PreservesFiniteLimits F₂ := h₂.choose_spec.2.1
  letI : Limits.PreservesFiniteColimits F₂ := h₂.choose_spec.2.2.1
  let c := ComplexShape.up ℤ
  change F₂.mapDerivedCategory ≅ F₁.mapDerivedCategory
  exact Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (SheafOfModules.{u + 1} R) c) _ _ _ _
    (Functor.isoWhiskerRight
      (NatIso.mapHomologicalComplex (smoothRestrictionTwoIso hs₁ hs₂ hX σ) c) DerivedCategory.Q)

/-- Action of `smoothDerivedRestrictionTwoIso` on the image of a cochain complex under
`DerivedCategory.Q`. -/
theorem smoothDerivedRestrictionTwoIso_hom_app_Q {X Z : StackInGroupoids.{u}}
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hX : IsDeligneMumford X) [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    (σ : s₁ ≅ s₂)
    (C : CochainComplex
      (SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)) ℤ) :
    let R := chartStructureSheaf Z.toSchPseudofunctor @Smooth
    letI := HasDerivedCategory.standard (SheafOfModules.{u + 1} R)
    let h₁ := smoothAtlasModuleRestriction s₁ hs₁ hX
    let h₂ := smoothAtlasModuleRestriction s₂ hs₂ hX
    let F₁ := h₁.choose
    let F₂ := h₂.choose
    letI : F₁.Additive := h₁.choose_spec.1
    letI : Limits.PreservesFiniteLimits F₁ := h₁.choose_spec.2.1
    letI : Limits.PreservesFiniteColimits F₁ := h₁.choose_spec.2.2.1
    letI : F₂.Additive := h₂.choose_spec.1
    letI : Limits.PreservesFiniteLimits F₂ := h₂.choose_spec.2.1
    letI : Limits.PreservesFiniteColimits F₂ := h₂.choose_spec.2.2.1
    (smoothDerivedRestrictionTwoIso hs₁ hs₂ hX σ).hom.app (DerivedCategory.Q.obj C) =
      F₂.mapDerivedCategoryFactors.hom.app C ≫
        (DerivedCategory.Q (C := DifferentialStackModules X)).map
          (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.mapHomologicalComplex
            (ComplexShape.up ℤ)).app C) ≫
        F₁.mapDerivedCategoryFactors.inv.app C := by
  dsimp only [smoothDerivedRestrictionTwoIso]
  simp only [id_eq]
  rw [Localization.liftNatIso_hom, Localization.liftNatTrans_app]
  rfl

/-- `smoothDerivedRestrictionTwoIso` sends the identity 2-isomorphism to the identity. -/
theorem smoothDerivedRestrictionTwoIso_refl {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
    (hX : IsDeligneMumford X) [HasDerivedCategory.{u + 1} (DifferentialStackModules X)] :
    smoothDerivedRestrictionTwoIso hs hs hX (Iso.refl s) = Iso.refl _ := by
  apply Iso.ext
  let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  let _ := HasDerivedCategory.standard M
  let h := smoothAtlasModuleRestriction s hs hX
  let F := h.choose
  let _ : F.Additive := h.choose_spec.1
  let _ : Limits.PreservesFiniteLimits F := h.choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits F := h.choose_spec.2.2.1
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
  intro C
  rw [smoothDerivedRestrictionTwoIso_hom_app_Q hs hs hX (Iso.refl s) C,
    smoothRestrictionTwoIso_refl hs hX]
  have hid : ((Iso.refl F).hom.mapHomologicalComplex (ComplexShape.up ℤ)).app C = 𝟙 _ := by
    ext i
    rfl
  rw [hid, CategoryTheory.Functor.map_id]
  have hcancel : ∀ {A B : DerivedCategory (DifferentialStackModules X)} (e : A ≅ B),
      e.hom ≫ 𝟙 B ≫ e.inv = 𝟙 A := fun e => by simp
  exact hcancel (F.mapDerivedCategoryFactors.app C)

/-- `smoothDerivedRestrictionTwoIso` is contravariantly functorial in vertical composition of
2-isomorphisms. -/
theorem smoothDerivedRestrictionTwoIso_trans {X Z : StackInGroupoids.{u}}
    {s₁ s₂ s₃ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hs₃ : IsRepresentableWith (HoldsViaSome @Smooth) s₃)
    (hX : IsDeligneMumford X) [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    (σ₁ : s₁ ≅ s₂) (σ₂ : s₂ ≅ s₃) :
    smoothDerivedRestrictionTwoIso hs₁ hs₃ hX (σ₁ ≪≫ σ₂) =
      smoothDerivedRestrictionTwoIso hs₂ hs₃ hX σ₂ ≪≫
        smoothDerivedRestrictionTwoIso hs₁ hs₂ hX σ₁ := by
  apply Iso.ext
  let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  let _ := HasDerivedCategory.standard M
  let h₁ := smoothAtlasModuleRestriction s₁ hs₁ hX
  let h₂ := smoothAtlasModuleRestriction s₂ hs₂ hX
  let h₃ := smoothAtlasModuleRestriction s₃ hs₃ hX
  let F₁ := h₁.choose
  let F₂ := h₂.choose
  let F₃ := h₃.choose
  let _ : F₁.Additive := h₁.choose_spec.1
  let _ : Limits.PreservesFiniteLimits F₁ := h₁.choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits F₁ := h₁.choose_spec.2.2.1
  let _ : F₂.Additive := h₂.choose_spec.1
  let _ : Limits.PreservesFiniteLimits F₂ := h₂.choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits F₂ := h₂.choose_spec.2.2.1
  let _ : F₃.Additive := h₃.choose_spec.1
  let _ : Limits.PreservesFiniteLimits F₃ := h₃.choose_spec.2.1
  let _ : Limits.PreservesFiniteColimits F₃ := h₃.choose_spec.2.2.1
  apply Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
  intro C
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [smoothDerivedRestrictionTwoIso_hom_app_Q hs₁ hs₃ hX (σ₁ ≪≫ σ₂) C,
    smoothDerivedRestrictionTwoIso_hom_app_Q hs₂ hs₃ hX σ₂ C,
    smoothDerivedRestrictionTwoIso_hom_app_Q hs₁ hs₂ hX σ₁ C,
    smoothRestrictionTwoIso_trans hs₁ hs₂ hs₃ hX σ₁ σ₂]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  rw [← Functor.map_comp_assoc]
  have hcomp : (((smoothRestrictionTwoIso hs₂ hs₃ hX σ₂ ≪≫
      smoothRestrictionTwoIso hs₁ hs₂ hX σ₁).hom).mapHomologicalComplex
      (ComplexShape.up ℤ)).app C =
    ((smoothRestrictionTwoIso hs₂ hs₃ hX σ₂).hom.mapHomologicalComplex
      (ComplexShape.up ℤ)).app C ≫
      ((smoothRestrictionTwoIso hs₁ hs₂ hX σ₁).hom.mapHomologicalComplex
        (ComplexShape.up ℤ)).app C := by
    ext i
    rfl
  rw [hcomp]

/-- For an endomorphism 2-isomorphism `τ : s ≅ s`, `smoothDerivedRestrictionTwoIso` agrees with
`smoothDerivedRestrictionAutomorphism`. -/
theorem smoothDerivedRestrictionTwoIso_eq_automorphism {X Z : StackInGroupoids.{u}}
    {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
    (hX : IsDeligneMumford X) [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    (τ : s ≅ s) :
    smoothDerivedRestrictionTwoIso hs hs hX τ =
      smoothDerivedRestrictionAutomorphism hs hX τ := by
  rw [smoothDerivedRestrictionAutomorphism_def]
  dsimp only [smoothDerivedRestrictionTwoIso]
  simp only [id_eq]
  rw [smoothRestrictionTwoIso_eq_automorphism hs hX τ]

private theorem smoothRestrictionComposition_directImage_whiskerLeft {P X Z : StackInGroupoids.{u}}
    (r : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hrs₁ : IsRepresentableWith (HoldsViaSome @Smooth) (r ≫ s₁))
    (hrs₂ : IsRepresentableWith (HoldsViaSome @Smooth) (r ≫ s₂))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (σ : s₁ ≅ s₂) :
    (smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom ≫
        (smoothRestrictionComposition_exists r s₁ hs₁ hrs₁ hX hP).choose =
      (smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose ≫
        Functor.whiskerRight
          (smoothRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism r hX hP)) := by
  apply NatTrans.ext
  funext M
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Sheaf.hom_ext
  ext V a
  apply (smoothRestrictionSectionEquiv (r ≫ s₁) hrs₁ hP M V.unop).injective
  let U₁ : Lisse Z := ⟨U.unop.V, U.unop.v.vcomp s₁, smoothStackEtaleChartComp s₁ hs₁ U.unop⟩
  let U₂ : Lisse Z := ⟨U.unop.V, U.unop.v.vcomp s₂, smoothStackEtaleChartComp s₂ hs₂ U.unop⟩
  let V₁ : Lisse Z :=
    ⟨V.unop.V, V.unop.v.vcomp (r ≫ s₁), smoothStackEtaleChartComp (r ≫ s₁) hrs₁ V.unop⟩
  let V₂ : Lisse Z :=
    ⟨V.unop.V, V.unop.v.vcomp (r ≫ s₂), smoothStackEtaleChartComp (r ≫ s₂) hrs₂ V.unop⟩
  let α₁ : V₁ ⟶ U₁ :=
    ⟨a.1, (Bicategory.associator V.unop.v r s₁).symm ≪≫
      Bicategory.whiskerRightIso a.2.symm s₁ ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.unop.v s₁⟩
  let α₂ : V₂ ⟶ U₂ :=
    ⟨a.1, (Bicategory.associator V.unop.v r s₂).symm ≪≫
      Bicategory.whiskerRightIso a.2.symm s₂ ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.unop.v s₂⟩
  let βU : U₁ ⟶ U₂ := twoIsoChartArrow hs₁ hs₂ σ U.unop
  let βV : V₁ ⟶ V₂ := twoIsoChartArrow hrs₁ hrs₂ (Bicategory.whiskerLeftIso r σ) V.unop
  have hsq : α₁ ≫ βU = βV ≫ α₂ := by
    apply EtaleSiteHom.ext_α
    · rw [EtaleSiteHom.comp_φ, EtaleSiteHom.comp_φ]
      change a.1 ≫ 𝟙 U.unop.V = 𝟙 V.unop.V ≫ a.1
      simp only [Category.comp_id, Category.id_comp]
    · intro T x₀
      apply heq_of_eq
      rw [etaleSiteHom_comp_α_hom_gen, etaleSiteHom_comp_α_hom_gen]
      change (α₁.α T x₀).hom ≫ (βU.α T (a.1.hom.app T x₀)).hom =
        (βV.α T x₀).hom ≫ (α₂.α T x₀).hom
      rw [EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app, EtaleSiteHom.alpha_hom_app,
        EtaleSiteHom.alpha_hom_app]
      rw [twoIsoChartArrow_iso_component hs₁ hs₂ σ U.unop T (a.1.hom.app T x₀),
        twoIsoChartArrow_iso_component hrs₁ hrs₂ (Bicategory.whiskerLeftIso r σ) V.unop T x₀]
      have hα : ∀ {s : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
          (hs : IsRepresentableWith (HoldsViaSome @Smooth) s)
          (hrs : IsRepresentableWith (HoldsViaSome @Smooth) (r ≫ s)),
          let α : (⟨V.unop.V, V.unop.v.vcomp (r ≫ s),
              smoothStackEtaleChartComp (r ≫ s) hrs V.unop⟩ : Lisse Z) ⟶
              (⟨U.unop.V, U.unop.v.vcomp s, smoothStackEtaleChartComp s hs U.unop⟩ : Lisse Z) :=
            ⟨a.1, (Bicategory.associator V.unop.v r s).symm ≪≫
              Bicategory.whiskerRightIso a.2.symm s ≪≫
                Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.unop.v s⟩
          (α.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x₀)) =
            (s.app ⟨T⟩).toFunctor.map
              ((a.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x₀))) := by
        intro s hs hrs α
        dsimp only [α]
        rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
        rw [show (((α_ V.unop.v r s).inv ≫ a.2.inv ▷ s ≫
            (α_ (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.unop.v s).hom).as.app ⟨T⟩) =
            ((α_ V.unop.v r s).inv.as.app ⟨T⟩) ≫ ((a.2.inv ▷ s).as.app ⟨T⟩) ≫
              ((α_ (HodgeAtoms.Stack.ofPresheafHom a.1.hom) U.unop.v s).hom.as.app ⟨T⟩) from rfl]
        rw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app]
        rw [Pseudofunctor.StrongTrans.associator_inv_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app,
          Pseudofunctor.StrongTrans.associator_hom_as_app]
        rw [Cat.associator_inv, Cat.whiskerRight_app, Cat.associator_hom]
        simp only [Cat.Hom.toNatTrans_id, NatTrans.id_app]
        exact (Category.id_comp _).trans (Category.comp_id _)
      rw [hα hs₁ hrs₁, hα hs₂ hrs₂]
      exact (σ.hom.as.app ⟨T⟩).toNatTrans.naturality
        ((a.2.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x₀)))
  have hL1 := (smoothRestrictionComposition_exists r s₁ hs₁ hrs₁ hX hP).choose_spec M U.unop
    V.unop (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.app M).val.app U x) a
  have hL2 := smoothRestrictionTwoIso_hom_section hs₁ hs₂ hX σ M U.unop x
  have hR0 := Sheaf.moduleDirectImage_map_app (inducedEtaleRingedToposMorphism r hX hP)
    ((smoothRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom.app M) U
    (((smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose.app M).val.app U x)
  have hR1 := smoothRestrictionTwoIso_hom_section hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ) M
    V.unop ((show (sectionPairFunctor r hX hP).obj U.unop ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
        ((smoothAtlasModuleRestriction (r ≫ s₂) hrs₂ hP).choose.obj M) from
      (((smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose.app M).val.app U x)).hom.app
      V a)
  have hR2 := (smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose_spec M U.unop
    V.unop x a
  have hLHS : smoothRestrictionSectionEquiv (r ≫ s₁) hrs₁ hP M V.unop
      ((show (sectionPairFunctor r hX hP).obj U.unop ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction (r ≫ s₁) hrs₁ hP).choose.obj M) from
        ((((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom ≫
          (smoothRestrictionComposition_exists r s₁ hs₁ hrs₁ hX hP).choose).app M).val.app U x)).hom.app
        V a) =
      M.val.map (α₁ ≫ βU).op (smoothRestrictionSectionEquiv s₂ hs₂ hX M U.unop x) := by
    refine hL1.trans ?_
    rw [hL2]
    exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp βU.op α₁.op) _).symm
  have hRHS : smoothRestrictionSectionEquiv (r ≫ s₁) hrs₁ hP M V.unop
      ((show (sectionPairFunctor r hX hP).obj U.unop ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction (r ≫ s₁) hrs₁ hP).choose.obj M) from
        ((((smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose ≫
          Functor.whiskerRight
            (smoothRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom
            (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism r hX hP))).app M).val.app U x)).hom.app
        V a) =
      M.val.map (βV ≫ α₂).op (smoothRestrictionSectionEquiv s₂ hs₂ hX M U.unop x) := by
    have hR0' : (show (sectionPairFunctor r hX hP).obj U.unop ⟶
        (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
          ((smoothAtlasModuleRestriction (r ≫ s₁) hrs₁ hP).choose.obj M) from
        ((((smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose ≫
          Functor.whiskerRight
            (smoothRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom
            (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism r hX hP))).app M).val.app U x)).hom.app
        V a =
      ((smoothRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom.app M).val.app V
        ((show (sectionPairFunctor r hX hP).obj U.unop ⟶
          (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
            ((smoothAtlasModuleRestriction (r ≫ s₂) hrs₂ hP).choose.obj M) from
          (((smoothRestrictionComposition_exists r s₂ hs₂ hrs₂ hX hP).choose.app M).val.app U x)).hom.app
          V a) :=
      congrArg (fun k : (sectionPairFunctor r hX hP).obj U.unop ⟶ _ => k.hom.app V a) hR0
    rw [hR0']
    refine hR1.trans ?_
    rw [hR2]
    exact (ConcreteCategory.congr_hom (M.val.presheaf.map_comp α₂.op βV.op) _).symm
  refine hLHS.trans (Eq.trans ?_ hRHS.symm)
  exact congrArg (fun m : V₁ ⟶ U₂ => M.val.map m.op (smoothRestrictionSectionEquiv s₂ hs₂ hX M U.unop x)) hsq

private theorem derived_whisker_chase {C : Type*} [Category C]
    {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ : C}
    (a : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (c₁ : A₂ ⟶ A₃) (c₂ : A₃ ⟶ A₂)
    (d₁ : A₂ ⟶ A₄) (e₁ : A₄ ⟶ A₇) (z : A₇ ⟶ A₈)
    (d₂ : A₁ ⟶ A₅) (q : A₅ ⟶ A₄) (e₂ : A₅ ⟶ A₆)
    (k₁ : A₆ ⟶ A₉) (k₂ : A₉ ⟶ A₆) (p : A₆ ⟶ A₇)
    (hc : c₁ ≫ c₂ = 𝟙 A₂)
    (hnat : b ≫ d₁ = d₂ ≫ q)
    (hk : k₁ ≫ k₂ = 𝟙 A₆)
    (hmid : q ≫ e₁ = e₂ ≫ p) :
    a ≫ b ≫ c₁ ≫ c₂ ≫ d₁ ≫ e₁ ≫ z = a ≫ d₂ ≫ e₂ ≫ k₁ ≫ k₂ ≫ p ≫ z := by
  rw [reassoc_of% hc, reassoc_of% hnat, reassoc_of% hk, reassoc_of% hmid]

private theorem mapHomologicalComplex_whisker_square
    {C D E : Type*} [Category C] [Category D] [Category E]
    [Limits.HasZeroMorphisms C] [Limits.HasZeroMorphisms D] [Limits.HasZeroMorphisms E]
    {F₁ F₂ : C ⥤ D} {L : D ⥤ E} {H₁ H₂ : C ⥤ E}
    [F₁.PreservesZeroMorphisms] [F₂.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    [H₁.PreservesZeroMorphisms] [H₂.PreservesZeroMorphisms]
    (θX : F₂ ⟶ F₁) (θP : H₂ ⟶ H₁) (η₁ : F₁ ⋙ L ⟶ H₁) (η₂ : F₂ ⋙ L ⟶ H₂)
    (hmod : Functor.whiskerRight θX L ≫ η₁ = η₂ ≫ θP)
    (c : ComplexShape ℤ) (K : HomologicalComplex C c) :
    (L.mapHomologicalComplex c).map ((θX.mapHomologicalComplex c).app K) ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₁ ⋙ L)) c).hom ≫
        η₁.mapHomologicalComplex c).app K =
    ((Functor.mapHomologicalComplexCompIso (Iso.refl (F₂ ⋙ L)) c).hom ≫
        η₂.mapHomologicalComplex c).app K ≫
      (θP.mapHomologicalComplex c).app K := by
  apply HomologicalComplex.hom_ext
  intro i
  have hi := congrArg (fun τ : F₂ ⋙ L ⟶ H₁ => τ.app (K.X i)) hmod
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    NatTrans.comp_app, Functor.mapHomologicalComplexCompIso_hom_app_f,
    NatTrans.mapHomologicalComplex_app_f, Functor.whiskerRight_app,
    Iso.refl_hom, NatTrans.id_app] at hi ⊢
  erw [Category.id_comp, Category.id_comp]
  exact hi

private theorem adjunction_whiskerRight_square {M D E : Type*}
    [Category M] [Category D] [Category E]
    {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R)
    {F₁ F₂ : M ⥤ D} {H₁ H₂ : M ⥤ E}
    (θX : F₂ ⟶ F₁) (θP : H₂ ⟶ H₁)
    (ν₁ : F₁ ⟶ H₁ ⋙ R) (ν₂ : F₂ ⟶ H₂ ⋙ R)
    (hdir : θX ≫ ν₁ = ν₂ ≫ Functor.whiskerRight θP R) :
    Functor.whiskerRight θX L ≫ ((adj.whiskerRight M).homEquiv F₁ H₁).symm ν₁ =
      ((adj.whiskerRight M).homEquiv F₂ H₂).symm ν₂ ≫ θP := by
  have h1 := (adj.whiskerRight M).homEquiv_naturality_left_symm θX ν₁
  have h2 := (adj.whiskerRight M).homEquiv_naturality_right_symm ν₂ θP
  exact h1.symm.trans ((congrArg ((adj.whiskerRight M).homEquiv F₂ H₁).symm hdir).trans h2)

/-- Whiskering compatibility of `smoothDerivedRestrictionComposition` with
`smoothDerivedRestrictionTwoIso`. -/
theorem smoothDerivedRestrictionComposition_whiskerLeft {P X Z : StackInGroupoids.{u}}
    (r : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    {s₁ s₂ : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hs₁ : IsRepresentableWith (HoldsViaSome @Smooth) s₁)
    (hs₂ : IsRepresentableWith (HoldsViaSome @Smooth) s₂)
    (hrs₁ : IsRepresentableWith (HoldsViaSome @Smooth) (r ≫ s₁))
    (hrs₂ : IsRepresentableWith (HoldsViaSome @Smooth) (r ≫ s₂))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    [HasDerivedCategory.{u + 1} (DifferentialStackModules X)]
    [HasDerivedCategory.{u + 1} (DifferentialStackModules P)]
    (σ : s₁ ≅ s₂) :
    Functor.whiskerRight (smoothDerivedRestrictionTwoIso hs₁ hs₂ hX σ).hom
        (dmStackDerivedPullback r hX hP) ≫
      smoothDerivedRestrictionComposition r s₁ hs₁ hrs₁ hX hP =
    smoothDerivedRestrictionComposition r s₂ hs₂ hrs₂ hX hP ≫
      (smoothDerivedRestrictionTwoIso hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ)).hom := by
  let M := SheafOfModules.{u + 1} (chartStructureSheaf Z.toSchPseudofunctor @Smooth)
  let _ := HasDerivedCategory.standard M
  let RX := structureSheafCommRing X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism r hX hP
  let L := Sheaf.modulePullback RX RP φ
  let _ : L.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RX RP φ).choose
  let _ : (smoothAtlasModuleRestriction s₁ hs₁ hX).choose.Additive :=
    (smoothAtlasModuleRestriction s₁ hs₁ hX).choose_spec.1
  let _ : (smoothAtlasModuleRestriction s₂ hs₂ hX).choose.Additive :=
    (smoothAtlasModuleRestriction s₂ hs₂ hX).choose_spec.1
  let _ : (smoothAtlasModuleRestriction (r ≫ s₁) hrs₁ hP).choose.Additive :=
    (smoothAtlasModuleRestriction (r ≫ s₁) hrs₁ hP).choose_spec.1
  let _ : (smoothAtlasModuleRestriction (r ≫ s₂) hrs₂ hP).choose.Additive :=
    (smoothAtlasModuleRestriction (r ≫ s₂) hrs₂ hP).choose_spec.1
  let c := ComplexShape.up ℤ
  apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso M c)
  intro C
  simp only [NatTrans.comp_app, Functor.whiskerRight_app]
  rw [smoothDerivedRestrictionTwoIso_hom_app_Q hs₁ hs₂ hX σ C,
    smoothDerivedRestrictionComposition_app_Q r s₁ hs₁ hrs₁ hX hP C,
    smoothDerivedRestrictionComposition_app_Q r s₂ hs₂ hrs₂ hX hP C,
    smoothDerivedRestrictionTwoIso_hom_app_Q hrs₁ hrs₂ hP (Bicategory.whiskerLeftIso r σ) C]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  refine derived_whisker_chase _ _ _ _ _ _ _ _
    ((DerivedCategory.Q (C := DifferentialStackModules P)).map
      ((L.mapHomologicalComplex c).map
        (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.mapHomologicalComplex c).app C)))
    _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app]
    exact (dmStackDerivedPullback r hX hP).map_id _
  · exact (Sheaf.ringedToposPullbackCochainComparison RX RP φ).naturality
      (((smoothRestrictionTwoIso hs₁ hs₂ hX σ).hom.mapHomologicalComplex c).app C)
  · exact Iso.inv_hom_id_app _ C
  · rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    refine congrArg (DerivedCategory.Q (C := DifferentialStackModules P)).map
      (mapHomologicalComplex_whisker_square _ _ _ _ ?_ c C)
    exact adjunction_whiskerRight_square
      (Sheaf.modulePullbackDirectImageAdjunction RX RP φ) _ _ _ _
      (smoothRestrictionComposition_directImage_whiskerLeft r hs₁ hs₂ hrs₁ hrs₂ hX hP σ)

end HodgeAtoms.Stack
