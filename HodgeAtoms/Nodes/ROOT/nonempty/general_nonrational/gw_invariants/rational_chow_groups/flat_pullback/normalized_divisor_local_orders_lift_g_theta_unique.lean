module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.lift_field_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.map_ofObj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.finite_presheaf_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.normalization_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comm_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_g_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- Uniqueness of lifts to the normalization source from a normal scheme: two lifts of the
same map `qM : S ⟶ W` from a normal locally Noetherian scheme `S`, at whose generic points
`qM` lands in the birational open of `ν`, are isomorphic by a unique modification compatible
with the given isomorphisms to `qM`. The lifts correspond to sections of the finite base
change of `ν` along `qM`; the two sections agree over the dense open pullback of the
birational open, where the base change is an isomorphism, and `S` is reduced. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_g_theta_unique"]
theorem flat_pullback_normalized_divisor_local_orders_lift_g_theta_unique {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] {X : StackOver B} {W : IntegralClosedSubstack X}
    (ν : normalizationDatum X W)
    (S : Scheme.{u}) [IsNormalScheme S] [IsLocallyNoetherian S]
    (qM : (schemeStack S).toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor)
    (hgen : ∀ η : genericPoints S,
      StackPoints.ofScheme qM η.val ∈
        Set.range (Classical.choose (points_map_continuous (Y := W.W.toStack)
          ν.birationalOpenMap.left)))
    (Φ₁ Φ₂ : (schemeStack S).toSchPseudofunctor ⟶
      (ν.sourceWhole.W.toStackOver ν.source).X.toSchPseudofunctor)
    (α₁ : (Φ₁ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left ≅ qM)
    (α₂ : (Φ₂ ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ≫
        ν.nu.left ≅ qM) :
    ∃! η : Φ₁ ≅ Φ₂,
      Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) ν.nu.left ≪≫ α₂ = α₁ := by
  classical
  let inclW := (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  let Ψ₁ : (schemeStack S).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor := Φ₁ ≫ inclW
  let Ψ₂ : (schemeStack S).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor := Φ₂ ≫ inclW
  let β₁ : Ψ₁ ≫ ν.nu.left ≅ qM := α₁
  let β₂ : Ψ₂ ≫ ν.nu.left ≅ qM := α₂
  obtain ⟨RM, hRM_fin⟩ := ν.finite.2.2 S qM
  obtain ⟨PM, ePM, hπM_fin⟩ := (finite_presheaf_iff RM.toBase).mp hRM_fin
  let πM : PM ⟶ S := yoneda.preimage (ePM.hom ≫ RM.toBase)
  have hπM : IsFinite πM := hπM_fin
  obtain ⟨VM₀, ιM, hιM_open, hkeyM, hIsoOM⟩ :=
    normalization_base_change_birational_open ν qM RM ePM πM (yoneda.map_preimage _)
  have hιM : IsOpenImmersion ιM := hιM_open
  let OM : S.Opens := ιM.opensRange
  have hIsoOM' : IsIso (πM ∣_ OM) := hIsoOM
  haveI : IsIso (πM ∣_ OM) := hIsoOM'
  have hOMdense : Dense (OM : Set S) := by
    intro x
    obtain ⟨C, hC, hxC⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
    let η : genericPoints S := genericPoints.ofComponent ⟨C, hC⟩
    have hηOM : η.val ∈ OM := by
      change η.val ∈ Set.range ιM
      rw [← hkeyM]
      exact hgen η
    have hxclos : x ∈ closure {η.val} := by
      have hclos : closure {η.val} = C :=
        (genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩).def
      rw [hclos]
      exact hxC (Set.mem_singleton x)
    exact closure_mono (Set.singleton_subset_iff.mpr hηOM) hxclos
  haveI : IsReduced S := by
    haveI : ∀ x : S, _root_.IsReduced (S.presheaf.stalk x) := fun x =>
      let _ := ‹IsNormalScheme S›.isDomain_stalk x
      inferInstance
    exact isReduced_of_isReduced_stalk S
  let qPM : (schemeStack PM).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫ RM.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left qM
  let prePM : (schemeStack PM).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left qM :=
    HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫ RM.bicategoricalEquivalence.hom
  have aux : ∀ (Ψ : (schemeStack S).toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor)
      (β : Ψ ≫ ν.nu.left ≅ qM), ∃ σ : S ⟶ PM,
      σ ≫ πM = 𝟙 S ∧ Nonempty (Ψ ≅ HodgeAtoms.schemeStackMap σ ≫ qPM) ∧
      Nonempty (TauCeti.Stack.twoFiberProduct.lift ν.nu.left qM Ψ (𝟙 _)
        (β ≪≫ (λ_ qM).symm) ≅ HodgeAtoms.schemeStackMap σ ≫ prePM) := by
    intro Ψ β
    let eΨ : Ψ ≫ ν.nu.left ≅ (𝟙 (schemeStack S).toSchPseudofunctor) ≫ qM :=
      β ≪≫ (λ_ qM).symm
    let L : (schemeStack S).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left qM :=
      TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν.nu.left qM Ψ (𝟙 _) eΨ
    let M : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack PM).toSchPseudofunctor :=
      L ≫ RM.bicategoricalEquivalence.inv ≫ HodgeAtoms.Stack.ofPresheafHom ePM.inv
    obtain ⟨αp, hMp⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap M
    let αp' : yoneda.obj S ⟶ yoneda.obj PM := αp
    have hMp' : M = CategoryTheory.Pseudofunctor.ofPresheafMap αp' := hMp
    let σ : S ⟶ PM := yoneda.preimage αp
    have hσmap : yoneda.map σ = αp := yoneda.map_preimage αp
    have hMσ : M = HodgeAtoms.schemeStackMap σ := by
      rw [hMp, HodgeAtoms.schemeStackMap_def, hσmap]
    let ofPinvHomIso :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp ePM.inv ePM.hom).symm ≪≫
        eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap ePM.inv_hom_id) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapId _
    have isoLM : M ≫ prePM ≅ L :=
      (α_ L (RM.bicategoricalEquivalence.inv ≫
          HodgeAtoms.Stack.ofPresheafHom ePM.inv)
        (HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫
          RM.bicategoricalEquivalence.hom)) ≪≫
        Bicategory.whiskerLeftIso L
          ((α_ RM.bicategoricalEquivalence.inv
            (HodgeAtoms.Stack.ofPresheafHom ePM.inv)
            (HodgeAtoms.Stack.ofPresheafHom ePM.hom ≫
              RM.bicategoricalEquivalence.hom)) ≪≫
            Bicategory.whiskerLeftIso RM.bicategoricalEquivalence.inv
              (α_ (HodgeAtoms.Stack.ofPresheafHom ePM.inv)
                (HodgeAtoms.Stack.ofPresheafHom ePM.hom)
                RM.bicategoricalEquivalence.hom).symm) ≪≫
        Bicategory.whiskerLeftIso L
          (Bicategory.whiskerLeftIso RM.bicategoricalEquivalence.inv
            (Bicategory.whiskerRightIso ofPinvHomIso
              RM.bicategoricalEquivalence.hom)) ≪≫
        Bicategory.whiskerLeftIso L
          (Bicategory.whiskerLeftIso RM.bicategoricalEquivalence.inv
            (λ_ RM.bicategoricalEquivalence.hom)) ≪≫
        Bicategory.whiskerLeftIso L RM.bicategoricalEquivalence.counit ≪≫ (ρ_ L)
    let eL : L ≅ HodgeAtoms.schemeStackMap σ ≫ prePM :=
      isoLM.symm ≪≫ eqToIso (congrArg (· ≫ prePM) hMσ)
    have assoc_gen : ∀ {C : Type (u + 2)} [Bicategory C] {a b c d : C}
        (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d), (f ≫ g) ≫ h ≅ f ≫ (g ≫ h) := by
      intro C _ a b c d f g h
      exact α_ f g h
    have whiskL_gen : ∀ {C : Type (u + 2)} [Bicategory C] {a b c : C}
        (f : a ⟶ b) {g h : b ⟶ c} (i : g ≅ h), f ≫ g ≅ f ≫ h := by
      intro C _ a b c f g h i
      exact Bicategory.whiskerLeftIso f i
    let sm : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack PM).toSchPseudofunctor :=
      HodgeAtoms.schemeStackMap σ
    let snd := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ν.nu.left qM
    have hpreSnd : prePM ≫ snd ≅ HodgeAtoms.schemeStackMap πM :=
      (α_ (HodgeAtoms.Stack.ofPresheafHom ePM.hom) RM.bicategoricalEquivalence.hom snd) ≪≫
      Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom ePM.hom)
        RM.bicategoricalEquivalenceToBase ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp ePM.hom RM.toBase).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap
        (yoneda.map_preimage (ePM.hom ≫ RM.toBase)).symm) ≪≫
      eqToIso (HodgeAtoms.schemeStackMap_def πM).symm
    have j₁ : sm ≫ HodgeAtoms.schemeStackMap πM ≅ sm ≫ (prePM ≫ snd) :=
      whiskL_gen sm hpreSnd.symm
    have j₂ : sm ≫ (prePM ≫ snd) ≅ (sm ≫ prePM) ≫ snd :=
      (assoc_gen sm prePM snd).symm
    have j₃ : (sm ≫ prePM) ≫ snd ≅ L ≫ snd :=
      Bicategory.whiskerRightIso eL.symm snd
    have j₄ : L ≫ snd ≅ 𝟙 (schemeStack S).toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.liftCompSnd ν.nu.left qM Ψ (𝟙 _) eΨ
    have iso1 : HodgeAtoms.schemeStackMap σ ≫ HodgeAtoms.schemeStackMap πM ≅
        𝟙 (schemeStack S).toSchPseudofunctor := j₁ ≪≫ j₂ ≪≫ j₃ ≪≫ j₄
    have hσπ : σ ≫ πM = 𝟙 S := by
      apply CategoryTheory.yoneda.map_injective
      ext T h
      have hpt := (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp iso1 (.mk T))).app ⟨⟨h⟩⟩
      have h2 : h ≫ σ ≫ πM = h := by
        have h3 : Discrete.mk (h ≫ σ ≫ πM) ⟶ Discrete.mk h := hpt.hom
        exact congrArg Discrete.as (IsDiscrete.eq_of_hom h3)
      calc (yoneda.map (σ ≫ πM)).app T h = h ≫ σ ≫ πM := rfl
        _ = h := h2
        _ = (yoneda.map (𝟙 S)).app T h := rfl
    let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left qM
    have hpreFst : prePM ≫ fst ≅ qPM :=
      α_ (HodgeAtoms.Stack.ofPresheafHom ePM.hom) RM.bicategoricalEquivalence.hom fst
    have i₁ : Ψ ≅ L ≫ fst :=
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ν.nu.left qM Ψ (𝟙 _) eΨ).symm
    have i₂ : L ≫ fst ≅ (HodgeAtoms.schemeStackMap σ ≫ prePM) ≫ fst :=
      Bicategory.whiskerRightIso eL fst
    have i₃ : (HodgeAtoms.schemeStackMap σ ≫ prePM) ≫ fst ≅
        HodgeAtoms.schemeStackMap σ ≫ (prePM ≫ fst) :=
      assoc_gen sm prePM fst
    have i₄ : HodgeAtoms.schemeStackMap σ ≫ (prePM ≫ fst) ≅
        HodgeAtoms.schemeStackMap σ ≫ qPM :=
      whiskL_gen sm hpreFst
    exact ⟨σ, hσπ, ⟨i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ i₄⟩, ⟨eL⟩⟩
  obtain ⟨σ₁, hσ₁π, ⟨eΨ₁⟩, ⟨eL₁⟩⟩ := aux Ψ₁ β₁
  obtain ⟨σ₂, hσ₂π, ⟨eΨ₂⟩, ⟨eL₂⟩⟩ := aux Ψ₂ β₂
  haveI : IsFinite πM := hπM
  haveI : IsDominant OM.ι := ⟨by rw [DenseRange, Scheme.Opens.range_ι]; exact hOMdense⟩
  have hσeq : σ₁ = σ₂ := by
    refine ext_of_isDominant_of_isSeparated πM (hσ₁π.trans hσ₂π.symm) OM.ι ?_
    have hf : Set.range (OM.ι ≫ σ₁).base ⊆ Set.range (πM ⁻¹ᵁ OM).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (σ₁ ≫ πM).base x.1 ∈ OM
      rw [hσ₁π]
      exact x.2
    have hg : Set.range (OM.ι ≫ σ₂).base ⊆ Set.range (πM ⁻¹ᵁ OM).ι.base := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (σ₂ ≫ πM).base x.1 ∈ OM
      rw [hσ₂π]
      exact x.2
    rw [← IsOpenImmersion.lift_fac (πM ⁻¹ᵁ OM).ι _ hf,
      ← IsOpenImmersion.lift_fac (πM ⁻¹ᵁ OM).ι _ hg]
    congr 1
    have : Mono ((πM ⁻¹ᵁ OM).ι ≫ πM) := by
      rw [← morphismRestrict_ι]
      infer_instance
    rw [← cancel_mono ((πM ⁻¹ᵁ OM).ι ≫ πM), ← Category.assoc, ← Category.assoc,
      IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    simp [hσ₁π, hσ₂π]
  subst σ₂
  let e₁ : Ψ₁ ≫ ν.nu.left ≅ (𝟙 (schemeStack S).toSchPseudofunctor) ≫ qM :=
    β₁ ≪≫ (λ_ qM).symm
  let e₂ : Ψ₂ ≫ ν.nu.left ≅ (𝟙 (schemeStack S).toSchPseudofunctor) ≫ qM :=
    β₂ ≪≫ (λ_ qM).symm
  let L₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν.nu.left qM Ψ₁ (𝟙 _) e₁
  let L₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} ν.nu.left qM Ψ₂ (𝟙 _) e₂
  have eL : L₁ ≅ L₂ := eL₁ ≪≫ eL₂.symm
  let fst := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.nu.left qM
  let eΨ : Ψ₁ ≅ Ψ₂ :=
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ν.nu.left qM Ψ₁ (𝟙 _) e₁).symm ≪≫
    Bicategory.whiskerRightIso eL fst ≪≫
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ν.nu.left qM Ψ₂ (𝟙 _) e₂
  have hproj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (schemeStack S).toSchPseudofunctor.obj b),
      (eΨ.hom.as.app b).toNatTrans.app x = ((eL.hom.as.app b).toNatTrans.app x).fst := by
    intro b x
    have hp₁ : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ν.nu.left qM Ψ₁ (𝟙 _) e₁).inv.as.app b).toNatTrans.app x = 𝟙 _ := rfl
    have hp₂ : ((TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} ν.nu.left qM Ψ₂ (𝟙 _) e₂).hom.as.app b).toNatTrans.app x = 𝟙 _ := rfl
    dsimp only [eΨ]
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.Hom₂.comp_app,
      Cat.whiskerRight_app, hp₁, hp₂, Category.id_comp, Category.comp_id]
    change _ ≫ 𝟙 _ = _
    simp only [Category.comp_id]
    rfl
  obtain ⟨η, hη⟩ := liftModification_closedSubstack ν.source ν.sourceWhole.W Φ₁ Φ₂ eΨ
  have hηiso : Bicategory.whiskerRightIso η inclW = eΨ := by
    apply Iso.ext
    exact hη
  have hcompat : Bicategory.whiskerRightIso (Bicategory.whiskerRightIso η inclW)
      ν.nu.left ≪≫ α₂ = α₁ := by
    rw [hηiso]
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro b
    ext x
    let m := (eL.hom.as.app b).toNatTrans.app x
    have hm : m.snd = 𝟙 x := by
      let x' : ULift.{u + 1} (Discrete ((yoneda.obj S).obj b.as)) := x
      exact Subsingleton.elim (α := x'.down ⟶ x'.down) _ _
    have hw := m.w
    have hq : (qM.app b).toFunctor.map (𝟙 x) = 𝟙 _ := (qM.app b).toFunctor.map_id x
    have hc : (α₁.hom.as.app b).toNatTrans.app x ≫ 𝟙 ((qM.app b).toFunctor.obj x) =
        (α₁.hom.as.app b).toNatTrans.app x := Category.comp_id _
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.Hom₂.comp_app,
      Cat.whiskerRight_app, hproj]
    change (ν.nu.left.app b).toFunctor.map m.fst ≫
      (α₂.hom.as.app b).toNatTrans.app x = (α₁.hom.as.app b).toNatTrans.app x
    change (ν.nu.left.app b).toFunctor.map m.fst ≫
      (e₂.hom.as.app b).toNatTrans.app x =
      (e₁.hom.as.app b).toNatTrans.app x ≫ (qM.app b).toFunctor.map m.snd at hw
    simpa only [e₁, e₂, β₁, β₂, Iso.trans_hom, Iso.symm_hom,
      Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
      Pseudofunctor.StrongTrans.leftUnitor_inv_as_app, Cat.leftUnitor_inv_app,
      eqToHom_refl, hm, hq, hc, Category.comp_id, Category.assoc] using hw
  refine ⟨η, hcompat, ?_⟩
  intro η' hη'
  have hthin : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (p q : (TauCeti.Stack.twoFiberProduct.{u + 1, u} ν.nu.left qM).obj b),
      Subsingleton (p ⟶ q) := by
    intro b p q
    let e := RM.bicategoricalEquivalence
    haveI : (e.inv.app b).toFunctor.IsEquivalence := by
      have a := Iso.mk (e.counit.inv.as.app b) (e.counit.hom.as.app b)
        (congrArg (fun z => z.as.app b) e.counit.inv_hom_id)
        (congrArg (fun z => z.as.app b) e.counit.hom_inv_id)
      have c := Iso.mk (e.unit.inv.as.app b) (e.unit.hom.as.app b)
        (congrArg (fun z => z.as.app b) e.unit.inv_hom_id)
      apply Functor.IsEquivalence.mk' (e.hom.app b).toFunctor
      · simpa using Cat.Hom.toNatIso a
      · simpa using Cat.Hom.toNatIso c
    constructor
    intro f g
    apply (e.inv.app b).toFunctor.map_injective
    let p' : ULift.{u + 1} (Discrete (RM.space.obj b.as)) := (e.inv.app b).toFunctor.obj p
    let q' : ULift.{u + 1} (Discrete (RM.space.obj b.as)) := (e.inv.app b).toFunctor.obj q
    exact Subsingleton.elim (α := p'.down ⟶ q'.down) _ _
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  ext x
  let PV := ν.sourceWhole.W.objects
  letI : ((inclW.app b).toFunctor).Faithful :=
    (ObjectProperty.fullyFaithfulι (PV.prop b)).faithful
  apply (inclW.app b).toFunctor.map_injective
  let m := (eL.hom.as.app b).toNatTrans.app x
  let m' : (L₁.app b).toFunctor.obj x ⟶ (L₂.app b).toFunctor.obj x :=
    { fst := (inclW.app b).toFunctor.map ((η'.hom.as.app b).toNatTrans.app x)
      snd := 𝟙 x
      w := by
        have hh := congrArg (fun z => (z.hom.as.app b).toNatTrans.app x) hη'
        have hq : (qM.app b).toFunctor.map (𝟙 x) = 𝟙 _ := (qM.app b).toFunctor.map_id x
        have hc : (α₁.hom.as.app b).toNatTrans.app x ≫ 𝟙 ((qM.app b).toFunctor.obj x) =
            (α₁.hom.as.app b).toNatTrans.app x := Category.comp_id _
        simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.Hom₂.comp_app,
      Cat.whiskerRight_app, Functor.map_comp, Functor.map_id, Category.id_comp,
      Category.comp_id] at hh
        change (ν.nu.left.app b).toFunctor.map
            ((inclW.app b).toFunctor.map ((η'.hom.as.app b).toNatTrans.app x)) ≫
            (e₂.hom.as.app b).toNatTrans.app x =
          (e₁.hom.as.app b).toNatTrans.app x ≫ (qM.app b).toFunctor.map (𝟙 x)
        simpa only [e₁, e₂, β₁, β₂, Iso.trans_hom, Iso.symm_hom,
          Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
          Pseudofunctor.StrongTrans.leftUnitor_inv_as_app, Cat.leftUnitor_inv_app,
          eqToHom_refl, hq, hc, Category.comp_id, Category.assoc] using hh }
  have heq : m' = m := (hthin b _ _).elim _ _
  have hf := congrArg (fun z => z.fst) heq
  change (inclW.app b).toFunctor.map ((η'.hom.as.app b).toNatTrans.app x) =
    (inclW.app b).toFunctor.map ((η.hom.as.app b).toNatTrans.app x)
  have hh := congrArg (fun z => (z.as.app b).toNatTrans.app x) hη
  simp only [Pseudofunctor.StrongTrans.whiskerRight_as_app, Cat.whiskerRight_app] at hh
  rw [hproj] at hh
  change (inclW.app b).toFunctor.map ((η.hom.as.app b).toNatTrans.app x) = m.fst at hh
  exact hf.trans hh.symm

end HodgeAtoms.Stack
