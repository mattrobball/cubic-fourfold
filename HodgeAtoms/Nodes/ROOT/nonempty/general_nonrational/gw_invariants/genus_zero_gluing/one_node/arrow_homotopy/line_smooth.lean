module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.spaceRep_bicategoricalEquivalence_fiberwise.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.two_fibre_product_lift_fst_snd_etale
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Correspondences.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_geometry.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy_product.api

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] dimensionStepStrongTransCategory

variable {K : Type} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Unit[" X "]" =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))
local notation "Hcoh(" X "," i ")" =>
  DerivedCategory.homologyFunctor (DifferentialStackModules X) i

/-- If `B` is smooth of dimension `b` over a field, then `B × A¹` is smooth of dimension `b + 1`. -/
theorem lineProduct_smooth {B : StackOver S} {b : ℤ} (hB : SmoothAlgebraicStackOfDimension B b) :
    SmoothAlgebraicStackOfDimension (arrowHomotopyProdA1 (K := K) B) (b + 1) := by
  have hiso : ∀ {P Q : SchemePresheaf.{0}} (e : P ≅ Q) (b : Scheme.{0}ᵒᵖ),
      ((ofPresheafHom e.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
    intro P Q e b
    refine { faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
             full := ⟨fun {x y} f ↦ ?_⟩
             essSurj := ⟨fun y ↦ ?_⟩ }
    · obtain ⟨⟨x⟩⟩ := x
      obtain ⟨⟨y⟩⟩ := y
      have hxy : e.hom.app b x = e.hom.app b y := Discrete.eq_of_hom f
      have heq : x = y := by
        calc x = (e.hom.app b ≫ e.inv.app b) x := by rw [e.hom_inv_id_app]; rfl
          _ = (e.hom.app b ≫ e.inv.app b) y := congrArg (e.inv.app b) hxy
          _ = y := by rw [e.hom_inv_id_app]; rfl
      subst heq
      exact ⟨𝟙 _, Subsingleton.elim _ _⟩
    · obtain ⟨⟨y⟩⟩ := y
      refine ⟨⟨⟨e.inv.app b y⟩⟩, ⟨eqToIso ?_⟩⟩
      change ULift.up (Discrete.mk ((e.inv.app b ≫ e.hom.app b) y)) =
        ULift.up (Discrete.mk y)
      rw [e.inv_hom_id_app]; rfl
  have chart : ∀ A : SmoothAtlas B.X.toSchPseudofunctor,
      ∃ (V : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack V)
          (twoFibreProductStack (arrowHomotopyProdFst (K := K) B).left A.map)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧
        SmoothOfRelativeDimension 1 (yoneda.preimage (homOfStrongTrans
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _)))) := by
    intro A
    obtain ⟨R0, e0, he0⟩ := arrowHomotopyA1_toBase_spaceRep (B.atlasStr A)
    have hmap : A.map.vcomp B.toBase = schemeStackMap (B.atlasStr A) :=
      vcomp_eq_schemeStackMap_atlasStr A
    have keySpace : ∀ (t) (e : schemeStackMap (B.atlasStr A) = t)
        (R : SpaceRep (arrowHomotopyA1Stack (K := K)).toBase (schemeStackMap (B.atlasStr A))),
        (e ▸ R).space = R.space := by
      intro t e R
      subst e
      rfl
    have keyToBase : ∀ (t) (e : schemeStackMap (B.atlasStr A) = t)
        (R : SpaceRep (arrowHomotopyA1Stack (K := K)).toBase (schemeStackMap (B.atlasStr A))),
        eqToHom (keySpace t e R).symm ≫ (e ▸ R).toBase = R.toBase := by
      intro t e R
      subst e
      rfl
    set R0' : SpaceRep (arrowHomotopyA1Stack (K := K)).toBase (A.map.vcomp B.toBase) :=
      hmap.symm ▸ R0 with hR0'def
    obtain ⟨R1, hR1sp, hR1toBase⟩ :=
      spaceRep_twoFiberProduct_fst B.toBase (arrowHomotopyA1Stack (K := K)).toBase A.map R0'
    have keyW : ∀ (W : StackInGroupoids.{0}) (f : StackInGroupoids.Hom W B.X)
        (eW : W = (arrowHomotopyProdA1 (K := K) B).X)
        (ef : HEq f (arrowHomotopyProdFst (K := K) B).left)
        (R : SpaceRep f A.map) (hsp : R.space = R0'.space)
        (hto : R.toBase = eqToHom hsp ≫ R0'.toBase),
        ∃ (R' : SpaceRep (arrowHomotopyProdFst (K := K) B).left A.map)
          (hsp' : R'.space = R0'.space),
          R'.toBase = eqToHom hsp' ≫ R0'.toBase := by
      intro W f eW ef R hsp hto
      subst eW
      obtain rfl : f = (arrowHomotopyProdFst (K := K) B).left := eq_of_heq ef
      exact ⟨R, hsp, hto⟩
    obtain ⟨R1', hsp1, hto1⟩ :=
      keyW (twoFibreProductStack B.toBase (arrowHomotopyA1Stack (K := K)).toBase)
        (TauCeti.Stack.twoFiberProduct.fst B.toBase (arrowHomotopyA1Stack (K := K)).toBase)
        (arrowHomotopyProdA1_X_eq' B).symm (arrowHomotopyProdFst_left_heq B).symm
        R1 hR1sp hR1toBase
    set μ : yoneda.obj (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A)) ⟶
        R1'.space :=
      e0.hom ≫ eqToHom (keySpace _ hmap.symm R0).symm ≫ eqToHom hsp1.symm with hμdef
    set p : StackInGroupoids.Hom
        (schemeStack (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A)))
        (twoFibreProductStack (arrowHomotopyProdFst (K := K) B).left A.map) :=
      ofPresheafHom μ ≫ R1'.bicategoricalEquivalence.hom with hpdef
    have hpEquiv : ∀ T : Scheme.{0}, (p.app ⟨Opposite.op T⟩).toFunctor.IsEquivalence := by
      intro T
      have h1 := hiso ((e0 ≪≫ eqToIso (keySpace _ hmap.symm R0).symm) ≪≫
        eqToIso hsp1.symm) (Opposite.op T)
      have h2 := R1'.bicategoricalEquivalence_hom_isFiberwiseEquiv T
      have hcomp : (p.app ⟨Opposite.op T⟩).toFunctor =
          ((ofPresheafHom μ).app ⟨Opposite.op T⟩).toFunctor ⋙
            (R1'.bicategoricalEquivalence.hom.app ⟨Opposite.op T⟩).toFunctor := rfl
      rw [hcomp]
      exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1 h2
    refine ⟨Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A), p, ?_, ?_, ?_⟩
    · exact IsRepresentableWith.of_fiberwiseEquiv p
        ((StackInGroupoids.Hom.isFiberwiseEquiv_iff p).mpr hpEquiv) _
        (fun T => holdsViaSome_id (fun W => inferInstanceAs (Etale (𝟙 W))) T)
    · exact IsRepresentableWith.of_fiberwiseEquiv p
        ((StackInGroupoids.Hom.isFiberwiseEquiv_iff p).mpr hpEquiv) _
        (fun T => holdsViaSome_id (fun W => inferInstanceAs (Surjective (𝟙 W))) T)
    · have hμR : μ ≫ R1'.toBase =
          yoneda.map (Limits.pullback.snd (arrowHomotopyA1Struct K) (B.atlasStr A)) := by
        have h1 : μ ≫ R1'.toBase = e0.hom ≫ R0.toBase := by
          calc μ ≫ R1'.toBase
              = (e0.hom ≫ eqToHom (keySpace _ hmap.symm R0).symm) ≫
                  R0'.toBase := by
                rw [hμdef, hto1]
                conv_lhs => rw [CategoryTheory.Category.assoc, CategoryTheory.Category.assoc,
                  ← CategoryTheory.Category.assoc (eqToHom hsp1.symm) (eqToHom hsp1) R0'.toBase,
                  eqToHom_trans,
                  show hsp1.symm.trans hsp1 = Eq.refl R0'.space from Subsingleton.elim _ _,
                  eqToHom_refl, CategoryTheory.Category.id_comp]
                rw [CategoryTheory.Category.assoc]
            _ = e0.hom ≫ R0.toBase := by
                rw [CategoryTheory.Category.assoc, keyToBase _ hmap.symm R0]
        rw [h1]
        have hpre0 := congrArg yoneda.map he0
        rw [yoneda.map_preimage] at hpre0
        exact hpre0
      have hisoSnd : p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _) ≅
          schemeStackMap (Limits.pullback.snd (arrowHomotopyA1Struct K) (B.atlasStr A)) :=
        (α_ (ofPresheafHom μ) R1'.bicategoricalEquivalence.hom _) ≪≫
        Bicategory.whiskerLeftIso (ofPresheafHom μ) R1'.bicategoricalEquivalenceToBase ≪≫
        (Pseudofunctor.ofPresheafMapComp μ R1'.toBase).symm ≪≫
        eqToIso (congrArg ofPresheafHom hμR)
      have hpre : yoneda.preimage (homOfStrongTrans (p.vcomp
            (TauCeti.Stack.twoFiberProduct.snd _ _))) =
          Limits.pullback.snd (arrowHomotopyA1Struct K) (B.atlasStr A) := by
        have hobj := eq_of_hom_schemeFibre
          ((hisoSnd.hom.as.app
            ⟨Opposite.op (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A))⟩).toNatTrans.app
            ⟨⟨𝟙 _⟩⟩)
        have h2 := congrArg (Pseudofunctor.ofPresheaf.objEquiv
          (Opposite.op (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A)))) hobj
        have key : (homOfStrongTrans (p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _))).app
              (Opposite.op (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A)))
              (𝟙 (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A))) =
            (𝟙 (Limits.pullback (arrowHomotopyA1Struct K) (B.atlasStr A))) ≫
              yoneda.preimage (homOfStrongTrans (p.vcomp
                (TauCeti.Stack.twoFiberProduct.snd _ _))) := by
          conv_lhs => rw [← yoneda.map_preimage (homOfStrongTrans (p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _)))]
          rfl
        rw [CategoryTheory.Category.id_comp, homOfStrongTrans_app, h2] at key
        exact key.symm.trans (by rfl)
      rw [hpre]
      infer_instance
  refine ⟨?_, ?_, ?_⟩
  · rw [arrowHomotopyProdA1_X_eq' (K := K) B]
    exact twoFibreProduct_isAlgebraicStack _ _ hB.1 (schemeStack_isAlgebraicStack _)
      ((arrowHomotopyA1Stack_X (K := K)).symm ▸ schemeStack_isAlgebraicStack _)
  · obtain ⟨A0, hA0⟩ := hB.2.1
    obtain ⟨V, p, hpE, hpS, hpSm⟩ := chart A0
    haveI : SmoothOfRelativeDimension 1 (yoneda.preimage (homOfStrongTrans
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _)))) := hpSm
    haveI : Smooth (yoneda.preimage (homOfStrongTrans
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd _ _)))) :=
      SmoothOfRelativeDimension.smooth 1 _
    haveI : Smooth (B.atlasStr A0) := hA0
    refine ⟨⟨V, p.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _),
      compositionRepresentableEtaleSmooth p _ hpE
        (twoFibreProductFst_isRepresentableWith_smooth _ _ A0.isSmooth),
      compositionRepresentableSurjective p _ hpE hpS
        (twoFibreProductFst_isRepresentableWith _ _ A0.isSurjective)⟩, ?_⟩
    rw [atlasStr_of_baseChange _
      ⟨eqToIso (CategoryTheory.Over.w (arrowHomotopyProdFst (K := K) B))⟩ A0 V p]
    infer_instance
  · intro y
    have hz := hB.2.2 ⟨y.K, y.point.vcomp (arrowHomotopyProdFst (K := K) B).left⟩
    have hdim := hasDimensionAt_add_of_smooth_charts
      (arrowHomotopyProdFst (K := K) B).left 1 (fun A => chart A)
      ⟨eqToIso (CategoryTheory.Over.w (arrowHomotopyProdFst (K := K) B))⟩ y hz
    exact hdim

/-- The projection `Y × A¹ ⟶ Y` is representable and flat. -/
theorem lineProduct_fst_representableFlat (Y : StackOver S) :
    IsRepresentableWith (HoldsViaSome @Flat) (arrowHomotopyProdFst (K := K) Y).left := by
  have key : ∀ (F : SchPseudofunctor.{0}) (f : F.StrongTrans Y.X.toSchPseudofunctor)
      (eF : F = (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor)
      (ef : HEq f (arrowHomotopyProdFst (K := K) Y).left),
      IsRepresentableWith (HoldsViaSome @Flat) f →
        IsRepresentableWith (HoldsViaSome @Flat) (arrowHomotopyProdFst (K := K) Y).left := by
    intro F f eF ef hf
    subst eF
    exact (eq_of_heq ef) ▸ hf
  exact key _ _
    (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyProdA1_X_eq' Y)).symm
    (arrowHomotopyProdFst_left_heq Y).symm
    (twoFibreProductFst_isRepresentableWith _ _
      (arrowHomotopyA1Stack_toBase_representableFlat (K := K)))

/-- For a separated finite-type Deligne–Mumford stack `Y`, the projection `Y × A¹ ⟶ Y` is flat of pure
relative dimension one. -/
theorem lineProduct_fst_flat_pure {Y : StackOver S} (hY : IsSeparatedDMFiniteType Y) :
    IsFlatMorphismDMStacks (arrowHomotopyProdFst (K := K) Y).left ∧
      IsPureRelativeDimensionDMStacks (arrowHomotopyProdFst (K := K) Y).left 1 := by
  have key : ∀ (F : SchPseudofunctor.{0}) (f : F.StrongTrans Y.X.toSchPseudofunctor)
      (eF : F = (arrowHomotopyProdA1 (K := K) Y).X.toSchPseudofunctor)
      (ef : HEq f (arrowHomotopyProdFst (K := K) Y).left),
      (IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f 1) →
        IsFlatMorphismDMStacks (arrowHomotopyProdFst (K := K) Y).left ∧
          IsPureRelativeDimensionDMStacks (arrowHomotopyProdFst (K := K) Y).left 1 := by
    intro F f eF ef hf
    subst eF
    exact (eq_of_heq ef) ▸ hf
  exact key _ _
    (congrArg StackInGroupoids.toSchPseudofunctor (arrowHomotopyProdA1_X_eq' Y)).symm
    (arrowHomotopyProdFst_left_heq Y).symm
    (isFlat_and_pure_of_isTwoCartesian_left
      (isTwoCartesian_snd_fst Y.toBase (arrowHomotopyA1Stack (K := K)).toBase)
      (arrowHomotopyA1Stack_toBase_isFlatMorphismDMStacks (K := K))
      (arrowHomotopyA1Stack_toBase_isPureRelativeDimensionDMStacks (K := K)))

end HodgeAtoms.Stack
