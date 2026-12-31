module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
import HodgeAtoms.Nodes.«def».chow.eg_mixed_comparison_geometry
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.two_yoneda_schemeStack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.separated_of_stack_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor.quasi_compact_of_stack_finite_type
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence.MilnorChainLocalization
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.chart_action_of_lift.presents_chart.strong_trans_id_comp

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor.StrongTrans
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- The two maps from the overlap of two stable pairs to the quotients are smooth and
quasi-compact of the expected relative dimensions, and the overlap is separated of finite type. -/
theorem StablePairOverlap.smooth {t : ℕ} {v d : ℤ} {a c : EdidinGrahamStablePair (K := K) t v d}
    (O : StablePairOverlap a c) :
    SmoothOfRelativeDimension c.pair.dimension O.fst.left ∧
    SmoothOfRelativeDimension a.pair.dimension O.snd.left ∧
    IsSeparated O.W.hom ∧ QuasiCompact O.W.hom ∧ LocallyOfFiniteType O.W.hom := by
  letI hStrongCat : ∀ {X Y : SchPseudofunctor.{u}},
      Category (Pseudofunctor.StrongTrans X Y) :=
    fun {X Y} => Bicategory.homCategory X Y
  let W : Over S := O.W
  have hChartEqv : ∀ V, ((O.chart.left.app V).toFunctor).IsEquivalence := O.chart_equiv
  let E : Bicategory.Equivalence
      (TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} a.classifying.left c.classifying.left)
      (schemeStack W.left).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence O.chart.left
  have hEhom : E.hom = O.chart.left :=
    CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom O.chart.left
  -- The swap of the two factors of the 2-fibre product.
  let sw : TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} a.classifying.left c.classifying.left ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} c.classifying.left a.classifying.left :=
    TauCeti.Stack.twoFiberProduct.swap a.classifying.left c.classifying.left
  have he_inv : StackInGroupoids.Hom.IsFiberwiseEquiv (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct a.classifying c.classifying).X) E.inv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    have h := CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app E.symm ⟨op V⟩
    rw [CategoryTheory.Bicategory.Equivalence.symm_hom] at h
    exact h
  have he_swap : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := (StackOver.twoFibreProduct a.classifying c.classifying).X)
      (Y := (StackOver.twoFibreProduct c.classifying a.classifying).X) sw := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    exact TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app a.classifying.left
      c.classifying.left ⟨op V⟩
  let p : (schemeStack W.left).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} c.classifying.left a.classifying.left :=
    E.inv.vcomp sw
  have he_p : StackInGroupoids.Hom.IsFiberwiseEquiv (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct c.classifying a.classifying).X) p :=
    StackInGroupoids.Hom.IsFiberwiseEquiv.comp he_inv he_swap
  have hpE : IsRepresentableWith (HoldsViaSome @Etale) p :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale)
      (fun X => inferInstance)
      (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct c.classifying a.classifying).X) p he_p
  have hpS : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective)
      (fun X => inferInstance)
      (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct c.classifying a.classifying).X) p he_p
  -- Smoothness and pure relative dimension of the first projection.
  let u₁ : W.left ⟶ a.pair.quotient.left :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj W.left)
      (Y := yoneda.obj a.pair.quotient.left)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        c.classifying.left a.classifying.left)))
  have hc₁ : AlgebraicGeometry.Flat u₁ ∧ PureRelativeDimension c.pair.dimension u₁ ∧ Smooth u₁ :=
    classifying_atlas_flat_and_pureDim c a.classifying.left p hpE hpS
  have hfst_chart : O.chart.left.vcomp (schemeStackMap O.fst.left) =
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left := by
    rw [O.chart_fst]
    exact CategoryTheory.Over.homMk_left _ _
  have hiso₁ : (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        c.classifying.left a.classifying.left)) ≅ schemeStackMap O.fst.left := by
    let m₁ : (schemeStack W.left).toSchPseudofunctor ⟶
        (schemeStack a.pair.quotient.left).toSchPseudofunctor :=
      p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        c.classifying.left a.classifying.left)
    have hswap : sw ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        c.classifying.left a.classifying.left ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
          a.classifying.left c.classifying.left :=
      TauCeti.Stack.twoFiberProduct.swapCompSnd a.classifying.left c.classifying.left
    have h₁ : m₁ ≅ E.inv.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
          a.classifying.left c.classifying.left) :=
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc E.inv sw
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
          c.classifying.left a.classifying.left)) ≪≫
      CategoryTheory.Bicategory.whiskerLeftIso E.inv hswap
    have hfst_eq : TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left =
        E.hom.vcomp (schemeStackMap O.fst.left) := by
      rw [hEhom]
      exact hfst_chart.symm
    have h₂ : E.inv.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
          a.classifying.left c.classifying.left) ≅
        E.inv.vcomp (E.hom.vcomp (schemeStackMap O.fst.left)) :=
      CategoryTheory.Bicategory.whiskerLeftIso E.inv (eqToIso hfst_eq)
    have h₃ : E.inv.vcomp (E.hom.vcomp (schemeStackMap O.fst.left)) ≅
        (E.inv.vcomp E.hom).vcomp (schemeStackMap O.fst.left) :=
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc E.inv E.hom
        (schemeStackMap O.fst.left)).symm
    have h₄ : (E.inv.vcomp E.hom).vcomp (schemeStackMap O.fst.left) ≅
        (Pseudofunctor.StrongTrans.id _).vcomp (schemeStackMap O.fst.left) :=
      CategoryTheory.Bicategory.whiskerRightIso E.counit (schemeStackMap O.fst.left)
    have h₅ : (Pseudofunctor.StrongTrans.id _).vcomp (schemeStackMap O.fst.left) ≅
        schemeStackMap O.fst.left :=
      eqToIso (HodgeAtoms.Stack.catStrongTrans_id_comp (schemeStackMap O.fst.left))
    exact h₁ ≪≫ h₂ ≪≫ h₃ ≪≫ h₄ ≪≫ h₅
  have hu₁ : u₁ = O.fst.left := by
    have hpre := preimage_homOfStrongTrans_eq_of_iso hiso₁
    have h1 : u₁ = yoneda.preimage (homOfStrongTrans
        (X := yoneda.obj W.left) (Y := yoneda.obj a.pair.quotient.left)
        (schemeStackMap O.fst.left)) := hpre
    have h2 : schemeStackMap u₁ = schemeStackMap O.fst.left := by
      rw [h1]
      exact schemeStackMap_preimage_homOfStrongTrans (schemeStackMap O.fst.left)
    exact strictTransform_schemeStackMap_injective h2
  rw [hu₁] at hc₁
  have hfst_smooth : SmoothOfRelativeDimension c.pair.dimension O.fst.left :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension O.fst.left).2
      ⟨hc₁.2.2, hc₁.2.1⟩
  -- Smoothness and pure relative dimension of the second projection.
  let p₂ : (schemeStack W.left).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u, u, u + 1} a.classifying.left c.classifying.left := E.inv
  have he_p₂ : StackInGroupoids.Hom.IsFiberwiseEquiv (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct a.classifying c.classifying).X) p₂ := he_inv
  have hp₂E : IsRepresentableWith (HoldsViaSome @Etale) p₂ :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale)
      (fun X => inferInstance)
      (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct a.classifying c.classifying).X) p₂ he_p₂
  have hp₂S : IsRepresentableWith (HoldsViaSome @Surjective) p₂ :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective)
      (fun X => inferInstance)
      (X := (schemeStack W.left))
      (Y := (StackOver.twoFibreProduct a.classifying c.classifying).X) p₂ he_p₂
  let u₂ : W.left ⟶ c.pair.quotient.left :=
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj W.left)
      (Y := yoneda.obj c.pair.quotient.left)
      (p₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left)))
  have hc₂ : AlgebraicGeometry.Flat u₂ ∧ PureRelativeDimension a.pair.dimension u₂ ∧ Smooth u₂ :=
    classifying_atlas_flat_and_pureDim a c.classifying.left p₂ hp₂E hp₂S
  have hsnd_chart : O.chart.left.vcomp (schemeStackMap O.snd.left) =
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left := by
    rw [O.chart_snd]
    exact CategoryTheory.Over.homMk_left _ _
  have hiso₂ : (p₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left)) ≅ schemeStackMap O.snd.left := by
    let m₂ : (schemeStack W.left).toSchPseudofunctor ⟶
        (schemeStack c.pair.quotient.left).toSchPseudofunctor :=
      p₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left)
    have hsnd_eq : TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
        a.classifying.left c.classifying.left =
        E.hom.vcomp (schemeStackMap O.snd.left) := by
      rw [hEhom]
      exact hsnd_chart.symm
    have h₂ : E.inv.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
          a.classifying.left c.classifying.left) ≅
        E.inv.vcomp (E.hom.vcomp (schemeStackMap O.snd.left)) :=
      CategoryTheory.Bicategory.whiskerLeftIso E.inv (eqToIso hsnd_eq)
    have h₃ : E.inv.vcomp (E.hom.vcomp (schemeStackMap O.snd.left)) ≅
        (E.inv.vcomp E.hom).vcomp (schemeStackMap O.snd.left) :=
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc E.inv E.hom
        (schemeStackMap O.snd.left)).symm
    have h₄ : (E.inv.vcomp E.hom).vcomp (schemeStackMap O.snd.left) ≅
        (Pseudofunctor.StrongTrans.id _).vcomp (schemeStackMap O.snd.left) :=
      CategoryTheory.Bicategory.whiskerRightIso E.counit (schemeStackMap O.snd.left)
    have h₅ : (Pseudofunctor.StrongTrans.id _).vcomp (schemeStackMap O.snd.left) ≅
        schemeStackMap O.snd.left :=
      eqToIso (HodgeAtoms.Stack.catStrongTrans_id_comp (schemeStackMap O.snd.left))
    exact h₂ ≪≫ h₃ ≪≫ h₄ ≪≫ h₅
  have hu₂ : u₂ = O.snd.left := by
    have hpre := preimage_homOfStrongTrans_eq_of_iso hiso₂
    have h1 : u₂ = yoneda.preimage (homOfStrongTrans
        (X := yoneda.obj W.left) (Y := yoneda.obj c.pair.quotient.left)
        (schemeStackMap O.snd.left)) := hpre
    have h2 : schemeStackMap u₂ = schemeStackMap O.snd.left := by
      rw [h1]
      exact schemeStackMap_preimage_homOfStrongTrans (schemeStackMap O.snd.left)
    exact strictTransform_schemeStackMap_injective h2
  rw [hu₂] at hc₂
  have hsnd_smooth : SmoothOfRelativeDimension a.pair.dimension O.snd.left :=
    (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension O.snd.left).2
      ⟨hc₂.2.2, hc₂.2.1⟩
  -- Separatedness, quasi-compactness and local finite type via the chart and mixed quotient.
  have hDM : IsSeparated O.W.hom ∧ QuasiCompact O.W.hom ∧ LocallyOfFiniteType O.W.hom := by
    -- We prove the overlap is separated Deligne-Mumford of finite type, using the mixed quotient.
    let G : Grp (Over S) := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
    haveI : IsAffineHom G.X.hom := by
      infer_instance
    haveI : Flat G.X.hom := by
      infer_instance
    haveI : LocallyOfFinitePresentation G.X.hom := by
      infer_instance
    letI : ModObj G.X
        (Over.mk ((AffineSpace (ULift.{u} (Fin a.pair.dimension)) S) ↘ S)) := a.pair.action
    let Ea : Over S := a.pair.openTorsor.E
    letI : ModObj G.X Ea := a.pair.openTorsor.act
    obtain ⟨X_Ua, A_Ua, hX_val, hA_act, _, _⟩ :=
      stackActionQuotient_ofScheme (G := G) (P := Ea)
    haveI : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
    have hEa_hom : Ea.hom = a.pair.openTorsor.eps.left ≫
        (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S) :=
      (a.pair.openTorsor.eps.w).symm
    haveI : IsSeparated Ea.hom := by
      rw [hEa_hom]; infer_instance
    haveI : LocallyOfFiniteType Ea.hom := by
      rw [hEa_hom]; infer_instance
    haveI : QuasiCompact a.pair.openTorsor.eps.left :=
      Stacks.AlgebraicGeometry.quasiCompact_of_isOpenImmersion_of_locallyOfFiniteType
        (X := AffineSpace (ULift.{u} (Fin a.pair.dimension)) S)
        (q := (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S))
        a.pair.openTorsor.eps.left
    haveI : QuasiCompact Ea.hom := by
      rw [hEa_hom]; infer_instance
    have hX_Ua : IsSeparatedDMFiniteType
        (StackOver.ofSlice X_Ua.val X_Ua.property.1 X_Ua.property.2) := by
      obtain ⟨eS, heS⟩ := ofSlice_ofPresheaf_equiv_schemeStack Ea
        X_Ua.property.1 X_Ua.property.2 hX_val
      have hSch : IsSeparatedDMFiniteType
          ⟨schemeStack Ea.left, schemeStackMap Ea.hom⟩ :=
        schemeStackOver_dm_ft Ea
      exact isSeparatedDMFiniteType_of_isFiberwiseEquiv eS heS hSch
    let qA : StackOver.Hom (stackActionQuotient G X_Ua A_Ua) (BT t) :=
      stackActionQuotientForget G X_Ua A_Ua
    let cStd : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map c.pair.quotient.hom)))
        (BT t) :=
      Classical.choose (torsor_classifyingMap_exists G.X c.pair.quotient c.pair.torsorObject)
    have hcStd_spec : Nonempty
        ((cStd.left.app ⟨op c.pair.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 c.pair.quotient.left⟩⟩ ≅
          (show (BT t).X.toSchPseudofunctor.obj ⟨op c.pair.quotient.left⟩ from
            SliceExtension.mk c.pair.quotient.hom c.pair.torsorObject)) :=
      Classical.choose_spec (torsor_classifyingMap_exists G.X c.pair.quotient c.pair.torsorObject)
    haveI : IsSeparated c.pair.quotient.hom := c.pair.separated
    haveI : LocallyOfFiniteType c.pair.quotient.hom := c.pair.finiteType
    haveI : QuasiCompact c.pair.quotient.hom := c.pair.quasiCompact
    have hM0 : IsSeparatedDMFiniteType
        (stackActionMixedQuotient G X_Ua A_Ua c.pair.quotient c.pair.torsorObject) :=
      stackActionMixedQuotient_isSeparatedFiniteTypeDM rfl G X_Ua A_Ua
        c.pair.quotient c.pair.torsorObject hX_Ua
    have hM : IsSeparatedDMFiniteType (StackOver.twoFibreProduct qA cStd) := by
      change IsSeparatedDMFiniteType (StackOver.twoFibreProduct
        (stackActionQuotientForget G X_Ua A_Ua)
        (Classical.choose (torsor_classifyingMap_exists G.X c.pair.quotient
          c.pair.torsorObject))) at hM0
      exact hM0
    obtain ⟨eA, heA, hcompA_nonempty⟩ :=
      quotientStack_openTorsor_equiv G a.pair.quotient a.pair.torsorObject
        X_Ua A_Ua hA_act a.classifying a.classifies
    have hcompA : eA.left.vcomp qA.left ≅ a.classifying.left := hcompA_nonempty.some
    have heA' : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (StackOver.ofAlgSpace (Over.mk
          (AlgSpace.ofScheme.map a.pair.quotient.hom))).X)
        (Y := (stackActionQuotient G X_Ua A_Ua).X) eA.left := heA
    haveI hEAinst : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
        (eA.left.app b).toFunctor.IsEquivalence := by
      intro b
      exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff eA.left).mp heA' b.as.unop
    let EA : Bicategory.Equivalence
        (StackOver.ofAlgSpace (Over.mk
          (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor
        (stackActionQuotient G X_Ua A_Ua).X.toSchPseudofunctor :=
      CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence eA.left
    let uA : StackOver.Hom (stackActionQuotient G X_Ua A_Ua)
        (StackOver.ofAlgSpace (Over.mk
          (AlgSpace.ofScheme.map a.pair.quotient.hom))) :=
      StackOver.Hom.mk' EA.inv (by
        intro V x
        let b : LocallyDiscrete Scheme.{u}ᵒᵖ := ⟨op V⟩
        let y := (EA.inv.app b).toFunctor.obj x
        have hc : (stackActionQuotient G X_Ua A_Ua).str
            ((eA.left.app b).toFunctor.obj y) =
            (stackActionQuotient G X_Ua A_Ua).str x :=
          hom_eq (yoneda.obj S)
            (((stackActionQuotient G X_Ua A_Ua).toBase.app b).toFunctor.map
              ((Pseudofunctor.StrongTrans.isoApp EA.counit b).hom.toNatTrans.app x))
        exact (eA.str_app V y).symm.trans hc)
    have huA_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (stackActionQuotient G X_Ua A_Ua).X)
        (Y := (StackOver.ofAlgSpace (Over.mk
          (AlgSpace.ofScheme.map a.pair.quotient.hom))).X) uA.left := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro V
      have h := CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app EA.symm ⟨op V⟩
      rw [CategoryTheory.Bicategory.Equivalence.symm_hom] at h
      exact h
    let θf : uA.left.vcomp a.classifying.left ≅ qA.left :=
      CategoryTheory.Bicategory.whiskerLeftIso EA.inv hcompA.symm ≪≫
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc EA.inv EA.hom qA.left).symm ≪≫
      CategoryTheory.Bicategory.whiskerRightIso EA.counit qA.left ≪≫
      eqToIso (HodgeAtoms.Stack.catStrongTrans_id_comp qA.left)
    let L1 : StackOver.Hom (StackOver.twoFibreProduct qA cStd)
        (StackOver.twoFibreProduct a.classifying cStd) :=
      StackOver.twoFibreProductBaseChange qA a.classifying cStd uA θf
    have hcart1 : IsTwoCartesian L1.left
        (StackOver.twoFibreProductFst qA cStd).left
        (StackOver.twoFibreProductFst a.classifying cStd).left uA.left :=
      (StackOver.twoFibreProductBaseChange_isTwoCartesian qA a.classifying cStd uA θf).1
    have hL1_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (StackOver.twoFibreProduct qA cStd).X)
        (Y := (StackOver.twoFibreProduct a.classifying cStd).X) L1.left :=
      isFiberwiseEquiv_of_isTwoCartesian_bottom hcart1 huA_equiv
    have hN : IsSeparatedDMFiniteType
        (StackOver.twoFibreProduct a.classifying cStd) :=
      isSeparatedDMFiniteType_of_isFiberwiseEquiv L1 hL1_equiv hM
    let aC : (schemeStack a.pair.quotient.left).toSchPseudofunctor ⟶
        (BT t).X.toSchPseudofunctor := a.classifying.left
    let fC : (schemeStack c.pair.quotient.left).toSchPseudofunctor ⟶
        (BT t).X.toSchPseudofunctor := cStd.left
    let gC : (schemeStack c.pair.quotient.left).toSchPseudofunctor ⟶
        (BT t).X.toSchPseudofunctor := c.classifying.left
    have hIsoC : fC ≅ gC := by
      have hα : (fC.app ⟨op c.pair.quotient.left⟩).toFunctor.obj
          ⟨⟨𝟙 c.pair.quotient.left⟩⟩ ≅
          (gC.app ⟨op c.pair.quotient.left⟩).toFunctor.obj
            ⟨⟨𝟙 c.pair.quotient.left⟩⟩ :=
        hcStd_spec.some ≪≫ c.classifies.some.symm
      exact strongTrans_iso_of_schemeStack_id (B := c.pair.quotient.left) fC gC hα
    let fstN := StackOver.twoFibreProductFst a.classifying cStd
    let sndN := StackOver.twoFibreProductSnd a.classifying cStd
    let θ : fstN.left.vcomp aC ≅ sndN.left.vcomp gC :=
      CategoryTheory.Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u, u, u + 1}
            aC fC) (Iso.refl aC) ≪≫
        TauCeti.Stack.twoFiberProduct.iso.{u + 1, u, u, u + 1}
          aC fC ≪≫
        CategoryTheory.Bicategory.whiskerLeftIso
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u, u, u + 1}
            aC fC) hIsoC.symm.symm
    let L2 : StackOver.Hom (StackOver.twoFibreProduct a.classifying cStd)
        (StackOver.twoFibreProduct a.classifying c.classifying) :=
      (StackOver.twoFibreProductLiftWithCells a.classifying c.classifying fstN sndN θ).1
    have hL2_left : L2.left = twoFibreProductLift
        (Over.Hom.left a.classifying) (Over.Hom.left c.classifying)
        (Over.Hom.left fstN) (Over.Hom.left sndN) θ := by
      simpa only [L2] using
        (StackOver.twoFibreProductLiftWithCells_left a.classifying c.classifying
          fstN sndN θ)
    have hL2_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (StackOver.twoFibreProduct a.classifying cStd).X)
        (Y := (StackOver.twoFibreProduct a.classifying c.classifying).X) L2.left := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro V
      rw [hL2_left]
      simp only [HodgeAtoms.Stack.twoFibreProductLift, aC, fC, gC, fstN, sndN]
      exact twoFiberProduct_lift_app_isEquivalence_of_iso
        (W := (schemeStack c.pair.quotient.left).toSchPseudofunctor)
        (X := (schemeStack a.pair.quotient.left).toSchPseudofunctor)
        (Z := (BT t).X.toSchPseudofunctor)
        (s := gC) (t := fC)
        (f' := aC) (g' := aC)
        (Iso.refl aC) hIsoC.symm ⟨op V⟩
    have hX0 : IsSeparatedDMFiniteType
        (StackOver.twoFibreProduct a.classifying c.classifying) :=
      isSeparatedDMFiniteType_of_isFiberwiseEquiv L2 hL2_equiv hN
    -- Transfer to the scheme chart `Rep W`.
    have hChartEquiv : StackInGroupoids.Hom.IsFiberwiseEquiv
        (X := (StackOver.twoFibreProduct a.classifying c.classifying).X)
        (Y := (schemeStack W.left)) O.chart.left := by
      rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
      intro V
      exact hChartEqv ⟨op V⟩
    have hRep : IsSeparatedDMFiniteType (Rep W) :=
      isSeparatedDMFiniteType_of_isFiberwiseEquiv O.chart hChartEquiv hX0
    have hSep : IsSeparated O.W.hom :=
      schemeStack_isSeparated_of_isSeparatedStack O.W hRep.2.1
    have hQC : QuasiCompact O.W.hom :=
      schemeStack_quasiCompact_of_isFiniteTypeStack O.W hRep.2.2
    have hLFT : LocallyOfFiniteType O.W.hom := by
      have hsm : Smooth O.fst.left :=
        SmoothOfRelativeDimension.smooth c.pair.dimension O.fst.left
      haveI : LocallyOfFiniteType O.fst.left := by infer_instance
      haveI : LocallyOfFiniteType a.pair.quotient.hom := a.pair.finiteType
      rw [← Over.w O.fst]
      infer_instance
    exact ⟨hSep, hQC, hLFT⟩
  exact ⟨hfst_smooth, hsnd_smooth, hDM.1, hDM.2.1, hDM.2.2⟩

end HodgeAtoms.Stack
