module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_scheme_surj
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_normal_scheme_cover
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.two_fibre_product_fst_flat_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma reducedImageClosure_exists
    {K : Type u} [Field K] {X V : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (π : StackOver.Hom V X)
    (W : IntegralSubstack.IntegralClosedSubstack V) :
    ∃ (Z : IntegralSubstack.IntegralClosedSubstack X)
      (factor : StackOver.Hom (W.W.toStackOver V) (Z.W.toStackOver X)),
      ((show W.W.toStack.toSchPseudofunctor ⟶ Z.W.toStack.toSchPseudofunctor from factor.left) ≫
          (show Z.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (Z.W.inclusionOver X).left)) =
        (show W.W.toStack.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor from
          (W.W.inclusionOver V).left) ≫
          (show V.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from π.left) := by
  let ιW : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.W.toStack V.X :=
    (W.W.inclusionOver V).left
  let φ : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom W.W.toStack X.X :=
    Pseudofunctor.StrongTrans.vcomp ιW π.left
  obtain ⟨g, hgc, hg⟩ := exists_continuous_points_map_mk φ
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have _ : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  have hTirr : IsIrreducible (closure (Set.range g)) := by
    have h1 := (IrreducibleSpace.isIrreducible_univ
      (dmFiniteTypeProperStacks.points W.W.toStack)).image g hgc.continuousOn
    rw [Set.image_univ] at h1
    exact h1.closure
  obtain ⟨Z, hZ⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX _
    isClosed_closure hTirr
  have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints W φ Z.W (fun a =>
    (hZ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).2
      (subset_closure ⟨_, hg a⟩))
  exact ⟨Z, W.W.liftOver Z.W π hmem, Z.W.lift_comp_inclusion φ hmem⟩

private lemma chow_equiv_pushforward_flatPullback_cancel
    {K : Type u} [Field K] {S_T X' : StackOver (Spec (CommRingCat.of K))}
    (hS_T : IsDeligneMumford S_T.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S_T ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S_T)
    (hX' : IsDeligneMumford X'.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X')
    (eT : StackOver.Hom S_T X')
    (heT_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv eT.left)
    (heT_proper : IsProperMorphismDMStacks hS_T hX' eT)
    (heT_flat : IsFlatMorphismDMStacks eT.left)
    (heT_dim0 : IsPureRelativeDimensionDMStacks eT.left 0)
    (m : ℤ) (y : rationalChowGroup X'.X m) :
    rationalChowReindex (X := X'.X) (show m + ((0 : ℕ) : ℤ) = m by simp)
      (chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS_T hX' eT heT_proper
        (rationalChowFlatPullback hS_T hX' eT heT_flat 0 heT_dim0 m y)) = y := by
  let eX' := (rationalChowQuotientComparison X' hX' m).exists.choose
  obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K X' hX' m)
    (eX'.symm y)
  have hy : y = eX' (Submodule.Quotient.mk β) := by
    rw [hβ, LinearEquiv.apply_symm_apply]
  have hReindex_e : ∀ {a c : ℤ} (h : a = c)
      (u₁ : rationalCycleGroupDMStack X' hX'.1 hX'.2.1 hX'.2.2 a)
      (u₂ : rationalCycleGroupDMStack X' hX'.1 hX'.2.1 hX'.2.2 c),
      cast (congrArg (rationalCycleGroupDMStack X' hX'.1 hX'.2.1 hX'.2.2) h) u₁ = u₂ →
      rationalChowReindex (X := X'.X) h
        ((rationalChowQuotientComparison X' hX' a).exists.choose (Submodule.Quotient.mk u₁)) =
      (rationalChowQuotientComparison X' hX' c).exists.choose (Submodule.Quotient.mk u₂) := by
    intro a c h u₁ u₂ hu; subst h; subst hu; rfl
  rw [hy]
  have hstep1 : rationalChowFlatPullback hS_T hX' eT heT_flat 0 heT_dim0 m
      (eX' (Submodule.Quotient.mk β)) =
      (rationalChowQuotientComparison S_T hS_T (m + ((0 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (flatPullbackCycleMap hS_T hX' eT heT_flat 0 heT_dim0
            (flat_pullback_dimension_over_field K hS_T hX' eT heT_flat 0 heT_dim0) m β)) := by
    simp only [rationalChowFlatPullback, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    erw [LinearEquiv.symm_apply_apply, FlatPullback_mkQ, Submodule.mapQ_apply]
  rw [hstep1]
  have hstep2 : chowProperPushforward K (m + ((0 : ℕ) : ℤ)) hS_T hX' eT heT_proper
      ((rationalChowQuotientComparison S_T hS_T (m + ((0 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (flatPullbackCycleMap hS_T hX' eT heT_flat 0 heT_dim0
            (flat_pullback_dimension_over_field K hS_T hX' eT heT_flat 0 heT_dim0) m β))) =
      (rationalChowQuotientComparison X' hX' (m + ((0 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk
          (cyclePushforward hS_T hX' eT heT_proper (m + ((0 : ℕ) : ℤ))
            (flatPullbackCycleMap hS_T hX' eT heT_flat 0 heT_dim0
              (flat_pullback_dimension_over_field K hS_T hX' eT heT_flat 0 heT_dim0) m β))) := by
    simp only [chowProperPushforward, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    erw [LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
  rw [hstep2]
  exact hReindex_e (show m + ((0 : ℕ) : ℤ) = m by simp) _ β
    (cyclePushforward_comp_flatPullback_of_isEquivalence hS_T hX' eT heT_equiv heT_proper
      heT_flat heT_dim0 m β)

private lemma swap_snd_comp_iso
    {K E0 F G H : SchPseudofunctor.{u}}
    (α : F ⟶ H) (β : G ⟶ H)
    (eSpace : K ⟶ E0) (Rhom : E0 ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} α β) :
    Nonempty (@Iso (K ⟶ F) Pseudofunctor.StrongTrans.homCategory
      ((eSpace.vcomp (Rhom.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β))).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α))
      (eSpace.vcomp (Rhom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} α β)))) :=
  ⟨Bicategory.associator eSpace
      (Rhom.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α) ≪≫
    Bicategory.whiskerLeftIso eSpace
      (Bicategory.associator Rhom
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β)
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} β α)) ≪≫
    Bicategory.whiskerLeftIso eSpace
      (Bicategory.whiskerLeftIso Rhom
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β))⟩

private lemma totalSpace_equiv_twoFibreProduct
    {K : Type u} [Field K] {X V : StackOver (Spec (CommRingCat.of K))}
    (π : StackOver.Hom V X)
    {N : Over (Spec (CommRingCat.of K))}
    (hS_N : IsDeligneMumford (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))))
    (p_N : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) X)
    {T : Scheme.{u}} (πT : T ⟶ N.left) :
    let S_N : StackOver (Spec (CommRingCat.of K)) :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))
    let X' : StackOver (Spec (CommRingCat.of K)) := StackOver.twoFibreProduct p_N π
    let g' : StackOver.Hom X' S_N := StackOver.twoFibreProductFst p_N π
    let p' : StackOver.Hom X' V := StackOver.twoFibreProductSnd p_N π
    let S_T : StackOver (Spec (CommRingCat.of K)) :=
      ⟨schemeStack T, HodgeAtoms.Stack.ofPresheafHom (yoneda.map (πT ≫ N.hom))⟩
    ∀ (hS_T : IsDeligneMumford S_T.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack S_T ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack S_T)
      (hX' : IsDeligneMumford X'.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack X'),
      IsFlatMorphismDMStacks g'.left →
      IsPureRelativeDimensionDMStacks g'.left 1 →
      ∀ (R : SpaceRep π.left p_N.left)
        (hSpace : R.space = yoneda.obj T),
        eqToHom hSpace.symm ≫ R.toBase = yoneda.map πT →
        ∃ (eT : StackOver.Hom S_T X')
          (gT : StackOver.Hom S_T S_N),
          Nonempty (@Iso (S_T.X.toSchPseudofunctor ⟶ S_N.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory (eT.left ≫ g'.left) gT.left) ∧
          gT.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT) ∧
          StackInGroupoids.Hom.IsFiberwiseEquiv eT.left ∧
          IsProperMorphismDMStacks hS_T hX' eT ∧
          IsFlatMorphismDMStacks eT.left ∧
          IsPureRelativeDimensionDMStacks eT.left 0 ∧
          IsFlatMorphismDMStacks gT.left ∧
          IsPureRelativeDimensionDMStacks gT.left 1 ∧
          Nonempty (@Iso (S_T.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
            Pseudofunctor.StrongTrans.homCategory
            ((show S_T.toOver ⟶ V.toOver from eT ≫ p').left)
            ((HodgeAtoms.Stack.ofPresheafHom (eqToHom hSpace.symm)).vcomp
              (R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π.left p_N.left)))) := by
  intro S_N X' g' p' S_T hS_T hX' hg' hg'1 R hSpace hBase
  let eSpace : S_T.X.toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
    HodgeAtoms.Stack.ofPresheafHom (eqToHom hSpace.symm)
  let eT_left : StackInGroupoids.Hom S_T.X X'.X :=
    eSpace.vcomp (R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π.left p_N.left))
  let gT_left : StackInGroupoids.Hom S_T.X S_N.X :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map πT)
  have hcomp_obj : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : S_T.X.toSchPseudofunctor.obj b),
      ((eT_left ≫ g'.left).app b).toFunctor.obj x = (gT_left.app b).toFunctor.obj x := by
    intro ⟨b⟩ x
    apply ULift.ext; apply Discrete.ext
    have hb := SpaceRep.toBase_app R b ((eqToHom hSpace.symm).app b x.down.as)
    have hbase_app : (eqToHom hSpace.symm ≫ R.toBase).app b x.down.as =
        (yoneda.map πT).app b x.down.as :=
      congrArg (fun τ => τ.app b x.down.as) hBase
    exact hb.symm.trans hbase_app
  have hthinN : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y₁ y₂ : S_N.X.toSchPseudofunctor.obj b) (k l : y₁ ⟶ y₂), k = l := fun b y₁ y₂ k l => by
    let y₁' : ULift.{u + 1} (Discrete ((yoneda.obj N.left).obj b.as)) := y₁
    let y₂' : ULift.{u + 1} (Discrete ((yoneda.obj N.left).obj b.as)) := y₂
    exact Subsingleton.elim (α := y₁'.down ⟶ y₂'.down) k l
  let iso_gT : @Iso (S_T.X.toSchPseudofunctor ⟶ S_N.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (eT_left ≫ g'.left) gT_left :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso (hcomp_obj b x))
        (by intros; exact hthinN b _ _ _ _)))
      (by intros; ext x; exact hthinN _ _ _ _ _)
  let eT : StackOver.Hom S_T X' := StackOver.Hom.mk' eT_left (fun T0 x => by
    have h1 : X'.str ((eT_left.app ⟨op T0⟩).toFunctor.obj x) =
        S_N.str (((eT_left ≫ g'.left).app ⟨op T0⟩).toFunctor.obj x) := rfl
    have h2 : S_N.str (((eT_left ≫ g'.left).app ⟨op T0⟩).toFunctor.obj x) =
        S_N.str ((gT_left.app ⟨op T0⟩).toFunctor.obj x) :=
      congrArg S_N.str (hcomp_obj ⟨op T0⟩ x)
    have h3 : S_N.str ((gT_left.app ⟨op T0⟩).toFunctor.obj x) = S_T.str x := by
      change (x.down.as ≫ πT) ≫ N.hom = x.down.as ≫ (πT ≫ N.hom)
      exact Category.assoc x.down.as πT N.hom
    exact h1.trans (h2.trans h3))
  let gT : StackOver.Hom S_T S_N := StackOver.Hom.mk' gT_left (fun T0 x => by
    change (x.down.as ≫ πT) ≫ N.hom = x.down.as ≫ (πT ≫ N.hom)
    exact Category.assoc x.down.as πT N.hom)
  have heT_equiv : StackInGroupoids.Hom.IsFiberwiseEquiv eT.left := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro U
    have h1 : (eSpace.app ⟨op U⟩).toFunctor.IsEquivalence := by
      refine Functor.IsEquivalence.mk'
        ((HodgeAtoms.Stack.ofPresheafHom (eqToHom hSpace)).app ⟨op U⟩).toFunctor
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          change z = (eqToHom hSpace.symm ≫ eqToHom hSpace).app (op U) z
          rw [eqToHom_trans, eqToHom_refl]; rfl))
          (fun {z₁ z₂} _ => Subsingleton.elim (α := z₁.down ⟶ _) _ _))
        (NatIso.ofComponents (fun z => eqToIso (by
          rcases z with ⟨⟨z⟩⟩
          apply ULift.ext; apply Discrete.ext
          change (eqToHom hSpace ≫ eqToHom hSpace.symm).app (op U) z = z
          rw [eqToHom_trans, eqToHom_refl]; rfl))
          (fun {z₁ z₂} _ => Subsingleton.elim (α := _ ⟶ z₂.down) _ _))
    have h2 : (R.bicategoricalEquivalence.hom.app ⟨op U⟩).toFunctor.IsEquivalence :=
      R.isEquivalence (op U)
    have h3 : ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} π.left p_N.left).app
        ⟨op U⟩).toFunctor.IsEquivalence := by
      erw [TauCeti.Stack.twoFiberProduct.swap_app_toFunctor]
      rw [← CategoryTheory.Limits.CategoricalPullback.swapEquiv_functor]
      exact (CategoryTheory.Limits.CategoricalPullback.swapEquiv _ _).isEquivalence_functor
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h1
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h2 h3)
  obtain ⟨heT_proper, heT_flat, heT_dim0⟩ :=
    equiv_isProper_flat_pureDimensionZero hS_T hX' eT heT_equiv
  obtain ⟨hfg_flat, hfg_dim⟩ :=
    flat_and_pure_rel_dim_comp hS_T hX' hS_N eT g' heT_flat hg' 0 1 heT_dim0 hg'1
  have hgT_flat : IsFlatMorphismDMStacks gT.left :=
    dmStacks_iso_transfer_flat iso_gT hfg_flat
  have hgT_pure : IsPureRelativeDimensionDMStacks gT.left 1 :=
    dmStacks_iso_transfer_pure iso_gT hfg_dim
  have hp'_T_iso : Nonempty (@Iso (S_T.X.toSchPseudofunctor ⟶ V.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((show S_T.toOver ⟶ V.toOver from eT ≫ p').left)
      (eSpace.vcomp (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π.left p_N.left)))) :=
    swap_snd_comp_iso π.left p_N.left eSpace R.bicategoricalEquivalence.hom
  exact ⟨eT, gT, ⟨iso_gT⟩, rfl, heT_equiv, heT_proper, heT_flat, heT_dim0,
    hgT_flat, hgT_pure, hp'_T_iso⟩

/-- Rank-one case of the nonnegative-degree core for a *globally trivial* rank-`1`
vector bundle (its `O_X`-module is isomorphic to `O_X` on `X`) over a separated
finite-type Deligne–Mumford stack: every integral cycle of dimension `d + 1` with
`0 ≤ d` is a flat pullback from the base. This is the `A^1`-homotopy core
(Kresch, Theorem 2.1.12(vi), for the affine line); the general rank is reduced
to it by induction in `vector_bundle_nonnegative_cycle_trivial_bundle_succ`. -/
@[blueprint "vector_bundle_nonnegative_cycle_trivial_bundle_rank_one"]
theorem vectorBundleNonnegativeCycleTrivialBundleRankOne
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 1 E)
    (htriv : E.carrier ≅
      CategoryTheory.Limits.limit (CategoryTheory.Discrete.functor
        (fun _ : ULift.{u} (Fin 1) => _root_.SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid))))) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left 1)
      (d : ℤ) (hd : 0 ≤ d)
      (W : {W : IntegralSubstack.IntegralClosedSubstack V //
        W.dimension = WithBot.some (Int.toNat (d + ((1 : ℕ) : ℤ)) : ℕ∞) ∧
          0 ≤ d + ((1 : ℕ) : ℤ)}),
        ∃ x : (rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
            rationalEquivalenceSubspace K X hX d),
          FlatPullback K hV hX π hf 1 hr d x =
            (rationalEquivalenceSubspace K V hV (d + ((1 : ℕ) : ℤ))).mkQ
              (Finsupp.single W (1 : ℚ)) := by
  classical
  intro V π hV hf hr d hd W
  let _ := htriv
  let _ := hd
  -- Step 1: Reduced image closure `Z = \overline{π(W)}` in `X`.
  obtain ⟨Z, factor, hfac⟩ := reducedImageClosure_exists hX π W.1
  -- Step 2: Finite normal scheme cover `ι : N → Z` and proper map `p_N : S_N → X`.
  have hZ_props := closedSubstack_inherits_stack_properties X Z
  have hZ_whole : (wholeIntegralClosedSubstack X Z).W.objects.prop = ⊤ :=
    ClosedSubstack.top_objects_prop _
  obtain ⟨N, ι, -, -, hcover⟩ :=
    integralDMStack_exists_finiteNormalSchemeCover (Z.W.toStackOver X)
      (wholeIntegralClosedSubstack X Z) hZ_whole
  have : IsSeparated N.hom := hcover.2.2.2.1
  have : LocallyOfFiniteType N.hom := hcover.2.2.2.2.1
  have : QuasiCompact N.hom := hcover.2.2.2.2.2.1
  let S_N : StackOver (Spec (CommRingCat.of K)) :=
    StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))
  have hS_N : IsDeligneMumford S_N.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S_N ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S_N := by
    have hgood := @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) N
      inferInstance inferInstance inferInstance
    refine ⟨?_, ?_, ?_⟩
    · simpa [S_N, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.1
    · simpa [S_N, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.1
    · simpa [S_N, StackOver.ofAlgSpace, HodgeAtoms.Stack.ofAlgSpace,
        AlgSpace.ofScheme, schemeStack, schemeStackMap] using hgood.2.2
  have hfinι : IsRepresentableWith
      (fun {Z0 : SchemePresheaf.{u}} {T0 : Scheme.{u}} (q : Z0 ⟶ yoneda.obj T0) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z0),
          IsFinite (yoneda.preimage (e.hom ≫ q))) ι.left :=
    ⟨hcover.2.2.2.2.2.2.1.1, hcover.2.2.2.2.2.2.1.2.1,
      fun T0 t0 => let ⟨R0, hR0⟩ := hcover.2.2.2.2.2.2.1.2.2 T0 t0; ⟨R0, hR0.2⟩⟩
  have hpι : IsProperMorphismDMStacks hS_N hZ_props ι :=
    ⟨isProperMorphismDMStacks_of_representable_finite_qc hS_N hZ_props ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_lft hS_N hZ_props ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_separated hS_N hZ_props ι hfinι,
      isProperMorphismDMStacks_of_representable_finite_closed hS_N hZ_props ι hfinι⟩
  have hpZincl : IsProperMorphismDMStacks hZ_props hX (Z.W.inclusionOver X) :=
    closedSubstack_inclusionOver_isProper hX Z.W hZ_props
  let p_N : StackOver.Hom S_N X := show S_N.toOver ⟶ X.toOver from ι ≫ Z.W.inclusionOver X
  have hp_N : IsProperMorphismDMStacks hS_N hX p_N :=
    dmStackProperComposition hS_N hZ_props hX ι (Z.W.inclusionOver X) hpι hpZincl
  -- Step 3: 2-fibre product `X' = S_N ×_X V` and flat-proper base change.
  let X' : StackOver (Spec (CommRingCat.of K)) := StackOver.twoFibreProduct p_N π
  let g' : StackOver.Hom X' S_N := StackOver.twoFibreProductFst p_N π
  let p' : StackOver.Hom X' V := StackOver.twoFibreProductSnd p_N π
  obtain ⟨hg', hg'1⟩ :=
    twoFibreProductFst_flat_pureDimension_of_isTwoCartesian hX hV hS_N π p_N hf 1 hr
  obtain ⟨hX', hp', hbase⟩ :=
    flatProperBaseChange hS_N hX hV p_N hp_N π hf 1 hr hg' hg'1 d
  -- Step 4: Identify `X'` with the scheme total space `T = (totalSpaceScheme N) (E.pullback x_N)`.
  let x_N : Pseudofunctor.CoGrothendieck X.X.toSchPseudofunctor :=
    ⟨N.left, (p_N.left.app ⟨op N.left⟩).toFunctor.obj ⟨⟨𝟙 N.left⟩⟩⟩
  let YObj := (MorphismProperty.Over.forget _ _ N.left).obj
    ((totalSpaceScheme N.left).obj (E.pullback x_N))
  let T : Scheme.{u} := YObj.left
  let πT : T ⟶ N.left := YObj.hom
  have : IsAffineHom πT := ((totalSpaceScheme N.left).obj (E.pullback x_N)).prop
  have : SmoothOfRelativeDimension 1 πT :=
    totalSpaceScheme_smoothOfRelativeDimension (E.pullback x_N) (bundle.rank_eq x_N)
  have : Smooth πT := SmoothOfRelativeDimension.smooth 1 πT
  have : IsSeparated (πT ≫ N.hom) := inferInstance
  have : LocallyOfFiniteType (πT ≫ N.hom) := inferInstance
  have : QuasiCompact (πT ≫ N.hom) := inferInstance
  let S_T : StackOver (Spec (CommRingCat.of K)) :=
    ⟨schemeStack T, HodgeAtoms.Stack.ofPresheafHom (yoneda.map (πT ≫ N.hom))⟩
  have hS_T : IsDeligneMumford S_T.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S_T ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S_T :=
    @schemeStackOver_dm_ft (Spec (CommRingCat.of K)) (Over.mk (πT ≫ N.hom))
      (inferInstanceAs (IsSeparated (πT ≫ N.hom)))
      (inferInstanceAs (LocallyOfFiniteType (πT ≫ N.hom)))
      (inferInstanceAs (QuasiCompact (πT ≫ N.hom)))
  obtain ⟨R, hSpace, hBase⟩ := bundle_spaceRep bundle.toBundleTotalGeography N.left p_N.left
  obtain ⟨eT, gT, ⟨iso_gT⟩, hgT_eq, heT_equiv, heT_proper, heT_flat, heT_dim0,
      hgT_flat, hgT_pure, hp'_T_iso⟩ :=
    totalSpace_equiv_twoFibreProduct π hS_N p_N πT hS_T hX' hg' hg'1 R hSpace hBase
  let p'_T : StackOver.Hom S_T V := show S_T.toOver ⟶ V.toOver from eT ≫ p'
  have hp'_T : IsProperMorphismDMStacks hS_T hV p'_T :=
    dmStackProperComposition hS_T hX' hV eT p' heT_proper hp'
  -- Step 5: Lift `[W]` to an integral cycle `[D_T]` on `S_T` with `p'_{T,*} [D_T] = b • [W]`.
  obtain ⟨D_T, b, hb, hpushD⟩ :=
    bundleFiniteCover_liftIntegralCycle X hX 1 E bundle hV (d + ((1 : ℕ) : ℤ)) W Z factor
      ⟨@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hfac⟩
      N ι hcover R hSpace hS_T p'_T hp'_T hp'_T_iso
  -- Step 6: Lift `[D_T]` along `gT : S_T → S_N` by scheme-level vector-bundle homotopy surjectivity.
  let m : ℤ := d + ((1 : ℕ) : ℤ)
  let eST := (rationalChowQuotientComparison S_T hS_T m).exists.choose
  let eV := (rationalChowQuotientComparison V hV m).exists.choose
  let eX := (rationalChowQuotientComparison X hX d).exists.choose
  let classD : rationalChowGroup S_T.X m :=
    eST (Submodule.Quotient.mk (Finsupp.single D_T (1 : ℚ)))
  let classW : rationalChowGroup V.X m :=
    eV (Submodule.Quotient.mk (Finsupp.single W (1 : ℚ)))
  obtain ⟨α, hα⟩ :=
    schemeTotalSpace_flatPullback_surjective N.left N.hom (E.pullback x_N) 1
      (bundle.rank_eq x_N) hS_T hS_N gT hgT_eq hgT_flat hgT_pure d classD
  -- Step 7: Pull back `α` to `X'`, push forward to `V`, and apply `flatProperBaseChange`.
  let fg : StackOver.Hom S_T S_N :=
    Over.homMk (eT.left ≫ g'.left) (by rw [Category.assoc, Over.w g', Over.w eT])
  obtain ⟨hfg', hfgd', hcomp_pull⟩ :=
    rationalChowFlatPullback_comp hS_T hX' hS_N eT g' heT_flat hg' 0 1 heT_dim0 hg'1 d
  have hiso_pull := dmFlatPullbackIsoInvariance hS_T hS_N fg gT iso_gT hfg' hgT_flat 1 hfgd'
    hgT_pure d
  have hdeg : d + ((1 + 0 : ℕ) : ℤ) = m + ((0 : ℕ) : ℤ) := by omega
  have heT_pull_g' : rationalChowFlatPullback hS_T hX' eT heT_flat 0 heT_dim0 m
      (rationalChowFlatPullback hX' hS_N g' hg' 1 hg'1 d α) =
      rationalChowReindex (X := S_T.X) hdeg classD := by
    rw [← hcomp_pull α]
    exact congrArg (rationalChowReindex (X := S_T.X) hdeg)
      ((LinearMap.congr_fun hiso_pull α).trans hα)
  have hReindex_push : ∀ {a c : ℤ} (h : a = c) (z : rationalChowGroup S_T.X a),
      rationalChowReindex (X := X'.X) h.symm
        (chowProperPushforward K c hS_T hX' eT heT_proper
          (rationalChowReindex (X := S_T.X) h z)) =
      chowProperPushforward K a hS_T hX' eT heT_proper z := by
    intro a c h z; subst h; rfl
  have hg'_eq : rationalChowFlatPullback hX' hS_N g' hg' 1 hg'1 d α =
      chowProperPushforward K m hS_T hX' eT heT_proper classD := by
    have h1 := chow_equiv_pushforward_flatPullback_cancel hS_T hX' eT heT_equiv heT_proper
      heT_flat heT_dim0 m (rationalChowFlatPullback hX' hS_N g' hg' 1 hg'1 d α)
    rw [heT_pull_g'] at h1
    exact h1.symm.trans (hReindex_push hdeg classD)
  have hpush_p'T : chowProperPushforward K m hS_T hV p'_T hp'_T classD = b • classW := by
    simp only [chowProperPushforward, classD, classW, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    erw [LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
    rw [hpushD, Submodule.Quotient.mk_smul, map_smul]
  have hcomp_push := (chowProperPushforward_comp K m hS_T hX' hV eT p' heT_proper hp').2
  have hbase_α : rationalChowFlatPullback hV hX π hf 1 hr d
      (chowProperPushforward K d hS_N hX p_N hp_N α) =
      chowProperPushforward K m hX' hV p' hp'
        (rationalChowFlatPullback hX' hS_N g' hg' 1 hg'1 d α) :=
    LinearMap.congr_fun hbase α
  have hfinal_chow : rationalChowFlatPullback hV hX π hf 1 hr d
      (chowProperPushforward K d hS_N hX p_N hp_N α) = b • classW := by
    rw [hbase_α, hg'_eq]
    have hcomp_D : chowProperPushforward K m hS_T hV p'_T hp'_T classD =
        chowProperPushforward K m hX' hV p' hp'
          (chowProperPushforward K m hS_T hX' eT heT_proper classD) :=
      LinearMap.congr_fun hcomp_push classD
    exact hcomp_D.symm.trans hpush_p'T
  -- Step 8: Divide by `b ≠ 0` and translate back to the cycle quotient.
  let x : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d ⧸
      rationalEquivalenceSubspace K X hX d :=
    eX.symm (b⁻¹ • chowProperPushforward K d hS_N hX p_N hp_N α)
  refine ⟨x, ?_⟩
  apply eV.injective
  have hflat_def : eV (FlatPullback K hV hX π hf 1 hr d x) =
      rationalChowFlatPullback hV hX π hf 1 hr d
        (b⁻¹ • chowProperPushforward K d hS_N hX p_N hp_N α) := by
    simp only [rationalChowFlatPullback, x, eV, eX, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
  rw [hflat_def, map_smul, hfinal_chow, smul_smul, inv_mul_cancel₀ hb, one_smul]
  rfl

end HodgeAtoms.Stack
