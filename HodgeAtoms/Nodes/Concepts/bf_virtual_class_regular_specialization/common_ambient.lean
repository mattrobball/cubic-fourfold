module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_ambient_quotient_comparison_public.coneSchemeMapComp
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.bicategory_cells
import HodgeAtoms.Nodes.«def».stack_layer.space_representation
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_to_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart.common_smooth_ambient

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The common ambient lift can be chosen étale over the product of the two
smooth charts, retaining both projection identifications. -/
theorem regularSpecialization_commonAmbient
    {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (c₀ c₁ : RelativeConeEmbeddingChart p)
    {T : Scheme.{0}} (f₀ : T ⟶ c₀.P) (f₁ : T ⟶ c₁.P)
    (ζ : (show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack c₀.P).toSchPseudofunctor
          from HodgeAtoms.schemeStackMap f₀) ≫ c₀.toTarget ≅
         (show (schemeStack T).toSchPseudofunctor ⟶ (schemeStack c₁.P).toSchPseudofunctor
          from HodgeAtoms.schemeStackMap f₁) ≫ c₁.toTarget) :
    ∃ (E : Scheme.{0}) (e₀ : E ⟶ c₀.P) (e₁ : E ⟶ c₁.P),
      Smooth e₀ ∧ Smooth e₁ ∧
      (∃ chart : StackInGroupoids.Hom (schemeStack E) (twoFibreProductStack c₀.toTarget c₁.toTarget),
        IsRepresentableWith (HoldsViaSome @Etale) chart ∧
        Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.fst c₀.toTarget c₁.toTarget ≅ schemeStackMap e₀) ∧
        Nonempty (chart ≫ TauCeti.Stack.twoFiberProduct.snd c₀.toTarget c₁.toTarget ≅ schemeStackMap e₁)) ∧
      ∃ (γ : (show (schemeStack E).toSchPseudofunctor ⟶ (schemeStack c₀.P).toSchPseudofunctor
                from HodgeAtoms.schemeStackMap e₀) ≫ c₀.toTarget ≅
             (show (schemeStack E).toSchPseudofunctor ⟶ (schemeStack c₁.P).toSchPseudofunctor
                from HodgeAtoms.schemeStackMap e₁) ≫ c₁.toTarget)
        (T' : Scheme.{0}) (q : T' ⟶ T) (_ : Etale q) (_ : Surjective q)
        (r : T' ⟶ E) (hre₀ : r ≫ e₀ = q ≫ f₀) (hre₁ : r ≫ e₁ = q ≫ f₁),
        let m {V W : Scheme.{0}} (g : V ⟶ W) :
            (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
          HodgeAtoms.schemeStackMap g
        let μ₀ : m r ≫ m e₀ ≅ m q ≫ m f₀ :=
          (coneSchemeMapComp r e₀).symm ≪≫ eqToIso (congrArg m hre₀) ≪≫ coneSchemeMapComp q f₀
        let μ₁ : m r ≫ m e₁ ≅ m q ≫ m f₁ :=
          (coneSchemeMapComp r e₁).symm ≪≫ eqToIso (congrArg m hre₁) ≪≫ coneSchemeMapComp q f₁
        (α_ (m r) (m e₀) c₀.toTarget).symm ≪≫ whiskerRightIso μ₀ c₀.toTarget ≪≫
          α_ (m q) (m f₀) c₀.toTarget ≪≫ whiskerLeftIso (m q) ζ ≪≫
          (α_ (m q) (m f₁) c₁.toTarget).symm ≪≫ whiskerRightIso μ₁.symm c₁.toTarget ≪≫
          α_ (m r) (m e₁) c₁.toTarget =
        whiskerLeftIso (m r) γ := by
  let m {V W : Scheme.{0}} (g : V ⟶ W) :
      (schemeStack V).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap g
  -- Step B: represent `c₀.P ×_S c₁.P` by an algebraic space `R` and take an étale presentation `π`.
  rcases c₀.smooth with ⟨hP₀grp, _hSgrp, hrep₀⟩
  obtain ⟨R, hBaseSome⟩ := hrep₀ c₁.P c₁.toTarget
  have hSourceSome : HoldsViaSome @Smooth R.toSource :=
    holdsViaSome_smooth_toSource R hP₀grp c₁.smooth
  obtain ⟨E, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨E, a, ha⟩
  have hBaseEvery : HoldsViaEvery @Smooth R.toBase :=
    (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
      R.isAlgebraicSpace R.toBase).mp hBaseSome
  have hSourceEvery : HoldsViaEvery @Smooth R.toSource :=
    (holdsViaSome_iff_holdsViaEvery (P := @Smooth) (Or.inl rfl)
      R.isAlgebraicSpace R.toSource).mp hSourceSome
  let e₀ : E ⟶ c₀.P := yoneda.preimage (a ≫ R.toSource)
  let e₁ : E ⟶ c₁.P := yoneda.preimage (a ≫ R.toBase)
  have he₀map : yoneda.map e₀ = a ≫ R.toSource := yoneda.map_preimage _
  have he₁map : yoneda.map e₁ = a ≫ R.toBase := yoneda.map_preimage _
  have hsm₀ : Smooth e₀ := hSourceEvery π
  have hsm₁ : Smooth e₁ := hBaseEvery π
  let Fst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} c₀.toTarget c₁.toTarget
  let Snd := TauCeti.Stack.twoFiberProduct.snd.{1, 0} c₀.toTarget c₁.toTarget
  let I := TauCeti.Stack.twoFiberProduct.iso.{1, 0} c₀.toTarget c₁.toTarget
  let gE : (schemeStack E).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0} c₀.toTarget c₁.toTarget :=
    ofPresheafHom a ≫ R.bicategoricalEquivalence.hom
  let hη₀ : gE ≫ Fst ≅ m e₀ :=
    α_ (ofPresheafHom a) R.bicategoricalEquivalence.hom Fst ≪≫
    whiskerLeftIso (ofPresheafHom a) R.bicategoricalEquivalenceToSource ≪≫
    (Pseudofunctor.ofPresheafMapComp a R.toSource).symm ≪≫
    eqToIso (congrArg ofPresheafHom he₀map.symm)
  let hη₁ : gE ≫ Snd ≅ m e₁ :=
    α_ (ofPresheafHom a) R.bicategoricalEquivalence.hom Snd ≪≫
    whiskerLeftIso (ofPresheafHom a) R.bicategoricalEquivalenceToBase ≪≫
    (Pseudofunctor.ofPresheafMapComp a R.toBase).symm ≪≫
    eqToIso (congrArg ofPresheafHom he₁map.symm)
  let γ : m e₀ ≫ c₀.toTarget ≅ m e₁ ≫ c₁.toTarget :=
    whiskerRightIso hη₀.symm c₀.toTarget ≪≫
    α_ gE Fst c₀.toTarget ≪≫
    whiskerLeftIso gE I ≪≫
    (α_ gE Snd c₁.toTarget).symm ≪≫
    whiskerRightIso hη₁ c₁.toTarget
  -- Step C: lift `(f₀, f₁, ζ)` to `T ⟶ R.space`, then along the étale atlas `a : E ⟶ R.space`.
  let lift : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0} c₀.toTarget c₁.toTarget :=
    TauCeti.Stack.twoFiberProduct.lift.{1, 0} c₀.toTarget c₁.toTarget (m f₀) (m f₁) ζ
  let lF : lift ≫ Fst ≅ m f₀ :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{1, 0} c₀.toTarget c₁.toTarget (m f₀) (m f₁) ζ
  let lS : lift ≫ Snd ≅ m f₁ :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} c₀.toTarget c₁.toTarget (m f₀) (m f₁) ζ
  obtain ⟨τ, hτ⟩ := Pseudofunctor.exists_eq_ofPresheafMap.{1}
    (lift ≫ R.bicategoricalEquivalence.inv)
  let φ : ofPresheafHom τ ≫ R.bicategoricalEquivalence.hom ≅ lift :=
    whiskerRightIso (eqToIso hτ.symm) R.bicategoricalEquivalence.hom ≪≫
    α_ lift R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom ≪≫
    whiskerLeftIso lift R.bicategoricalEquivalence.counit ≪≫
    ρ_ lift
  have hτSource : τ ≫ R.toSource = yoneda.map f₀ := by
    let e : ofPresheafHom (τ ≫ R.toSource) ≅ m f₀ :=
      Pseudofunctor.ofPresheafMapComp τ R.toSource ≪≫
      whiskerLeftIso (ofPresheafHom τ) R.bicategoricalEquivalenceToSource.symm ≪≫
      (α_ (ofPresheafHom τ) R.bicategoricalEquivalence.hom Fst).symm ≪≫
      whiskerRightIso φ Fst ≪≫ lF
    exact Pseudofunctor.eq_of_ofPresheafMap_modification e.hom.as
  have hτBase : τ ≫ R.toBase = yoneda.map f₁ := by
    let e : ofPresheafHom (τ ≫ R.toBase) ≅ m f₁ :=
      Pseudofunctor.ofPresheafMapComp τ R.toBase ≪≫
      whiskerLeftIso (ofPresheafHom τ) R.bicategoricalEquivalenceToBase.symm ≪≫
      (α_ (ofPresheafHom τ) R.bicategoricalEquivalence.hom Snd).symm ≪≫
      whiskerRightIso φ Snd ≪≫ lS
    exact Pseudofunctor.eq_of_ofPresheafMap_modification e.hom.as
  let hf := ha.relativelyRepresentable
  let T' : Scheme.{0} := hf.pullback τ
  let q : T' ⟶ T := hf.snd τ
  let r : T' ⟶ E := hf.fst' τ
  have hq_et : Etale q := ha.etale_snd τ
  have hq_surj : Surjective q := ha.surjective_snd τ
  have hlift : yoneda.map r ≫ a = yoneda.map q ≫ τ := by
    have h := hf.w τ
    simpa [r, q, hf.map_fst'] using h
  have hre₀ : r ≫ e₀ = q ≫ f₀ := by
    apply yoneda.map_injective
    calc yoneda.map (r ≫ e₀) = yoneda.map r ≫ yoneda.map e₀ := yoneda.map_comp r e₀
      _ = yoneda.map r ≫ (a ≫ R.toSource) := by rw [he₀map]
      _ = (yoneda.map r ≫ a) ≫ R.toSource := (Category.assoc _ _ _).symm
      _ = (yoneda.map q ≫ τ) ≫ R.toSource := by rw [hlift]
      _ = yoneda.map q ≫ (τ ≫ R.toSource) := Category.assoc _ _ _
      _ = yoneda.map q ≫ yoneda.map f₀ := by rw [hτSource]
      _ = yoneda.map (q ≫ f₀) := (yoneda.map_comp q f₀).symm
  have hre₁ : r ≫ e₁ = q ≫ f₁ := by
    apply yoneda.map_injective
    calc yoneda.map (r ≫ e₁) = yoneda.map r ≫ yoneda.map e₁ := yoneda.map_comp r e₁
      _ = yoneda.map r ≫ (a ≫ R.toBase) := by rw [he₁map]
      _ = (yoneda.map r ≫ a) ≫ R.toBase := (Category.assoc _ _ _).symm
      _ = (yoneda.map q ≫ τ) ≫ R.toBase := by rw [hlift]
      _ = yoneda.map q ≫ (τ ≫ R.toBase) := Category.assoc _ _ _
      _ = yoneda.map q ≫ yoneda.map f₁ := by rw [hτBase]
      _ = yoneda.map (q ≫ f₁) := (yoneda.map_comp q f₁).symm
  let ψ : m r ≫ gE ≅ m q ≫ lift :=
    (α_ (m r) (ofPresheafHom a) R.bicategoricalEquivalence.hom).symm ≪≫
    whiskerRightIso (Pseudofunctor.ofPresheafMapCompIsoOfEq hlift)
      R.bicategoricalEquivalence.hom ≪≫
    α_ (m q) (ofPresheafHom τ) R.bicategoricalEquivalence.hom ≪≫
    whiskerLeftIso (m q) φ
  let μ₀ : m r ≫ m e₀ ≅ m q ≫ m f₀ :=
    (coneSchemeMapComp r e₀).symm ≪≫ eqToIso (congrArg m hre₀) ≪≫ coneSchemeMapComp q f₀
  let μ₁ : m r ≫ m e₁ ≅ m q ≫ m f₁ :=
    (coneSchemeMapComp r e₁).symm ≪≫ eqToIso (congrArg m hre₁) ≪≫ coneSchemeMapComp q f₁
  have hcell :
      (α_ (m r) (m e₀) c₀.toTarget).symm ≪≫ whiskerRightIso μ₀ c₀.toTarget ≪≫
        α_ (m q) (m f₀) c₀.toTarget ≪≫ whiskerLeftIso (m q) ζ ≪≫
        (α_ (m q) (m f₁) c₁.toTarget).symm ≪≫ whiskerRightIso μ₁.symm c₁.toTarget ≪≫
        α_ (m r) (m e₁) c₁.toTarget =
      whiskerLeftIso (m r) γ :=
    whisker_two_fiber_cell_abstract I hη₀ hη₁ γ rfl lF lS ζ
      (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{1, 0}
        c₀.toTarget c₁.toTarget (m f₀) (m f₁) ζ)
      ψ μ₀ μ₁ (iso_eq_of_target_schemeStack _ _) (iso_eq_of_target_schemeStack _ _)
  have he : IsRepresentableWith (HoldsViaSome @Etale) gE :=
    isRepresentableWith_postcomp_of_equivalenceData (etalePresentation_representable π).1
      R.bicategoricalEquivalence.hom R.bicategoricalEquivalence.inv
      R.bicategoricalEquivalence.unit.symm R.bicategoricalEquivalence.counit
  exact ⟨E, e₀, e₁, hsm₀, hsm₁, ⟨gE, he, ⟨hη₀⟩, ⟨hη₁⟩⟩, γ, T', q, hq_et, hq_surj, r, hre₀, hre₁, hcell⟩

end HodgeAtoms.Stack
