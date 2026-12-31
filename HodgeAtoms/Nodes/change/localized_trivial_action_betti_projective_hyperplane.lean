module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space.api
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.def.chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.fundamental_class_single
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api

import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.delta_chart.scheme_class
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme_hom.api
import HodgeAtoms.Nodes.def.chow.stack_chow_scheme
import HodgeAtoms.Nodes.def.chow.stack_cycles_scheme_hom
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.def.chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_cap
import TauCeti.AlgebraicGeometry.Chow.DivisorClass
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.AffineLineExample
import StacksFrontier.AlgebraicGeometry.Chow.RelativeDimension

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the scheme stack of `P^(m+1)` over a field, the first Chern operation of `O(1)` applied to
the fundamental class is the class of the hyperplane `P^m`. -/
theorem firstChernChowOperation_projStack_top_eq_hyperplane
    {K : Type} [Field K] (m : ℕ) :
    let P : StackOver (Spec (CommRingCat.of K)) := projStack K (m + 1)
    let hP : IsSeparatedDMFiniteType P := projStack_dm K (m + 1)
    let L := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (m + 1))
    letI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf P.X.toSchPseudofunctor) L :=
      etaleModuleHasRank_one_isInvertible L
        (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackProjSpaceO1 K (m + 1)) 1
          (fun x t => stackProjSpaceO1_rank (K := K) (m + 1) x t))
    let H : ClosedSubstack P.X :=
      Classical.choose (closedSubstack_of_isClosedImmersion
        (AlgebraicGeometry.ProjectiveSpace.hyperplane m K))
    rationalChowReindex (by omega : ((m : ℤ) + 1) - 1 = (m : ℤ))
      (firstChernChowOperation P hP L ((m : ℤ) + 1)
        (closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1))) =
      closedSubstackFundamentalChowClass P hP H (m : ℤ) := by
  classical
  let T := AlgebraicGeometry.ProjectiveSpace (m + 1) K
  let D := AlgebraicGeometry.ProjectiveSpace m K
  let hT := AlgebraicGeometry.ProjectiveSpace.toSpec (m + 1) K
  let iD := AlgebraicGeometry.ProjectiveSpace.hyperplane m K
  let P : StackOver (Spec (CommRingCat.of K)) := projStack K (m + 1)
  let hP : IsSeparatedDMFiniteType P := projStack_dm K (m + 1)
  let L := stackFiniteLocallyFree_toEtale (stackProjSpaceO1 K (m + 1))
  letI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) L :=
    etaleModuleHasRank_one_isInvertible L
      (stackFiniteLocallyFree_toEtale_hasRank hP.1 (stackProjSpaceO1 K (m + 1)) 1
        (fun x t => stackProjSpaceO1_rank (K := K) (m + 1) x t))
  let H : ClosedSubstack P.X :=
    Classical.choose (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane m K))
  change rationalChowReindex (by omega : ((m : ℤ) + 1) - 1 = (m : ℤ))
      (firstChernChowOperation P hP L ((m : ℤ) + 1)
        (closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1))) =
      closedSubstackFundamentalChowClass P hP H (m : ℤ)
  let S_T : StackOver (Spec (CommRingCat.of K)) :=
    { X := schemeStack T, toBase := HodgeAtoms.Stack.ofPresheafHom (yoneda.map hT) }
  have hS_T : IsDeligneMumford S_T.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack S_T ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S_T := hP
  letI : T.Over (Spec (CommRingCat.of K)) := ⟨hT⟩
  haveI : LocallyOfFiniteType (T ↘ Spec (CommRingCat.of K)) :=
    (inferInstance : IsProper hT).toLocallyOfFiniteType
  haveI : AlgebraicGeometry.IsLocallyNoetherian T := by
    have : AlgebraicGeometry.IsLocallyNoetherian (Spec (CommRingCat.of K)) :=
      Stacks.AlgebraicGeometry.isLocallyNoetherian_Spec_of_field K
    exact LocallyOfFiniteType.isLocallyNoetherian (f := hT)
  haveI : AlgebraicGeometry.IsIntegral T := by
    let : IsDomain (MvPolynomial (Fin (m + 2)) K) := inferInstance
    refine AlgebraicGeometry.Proj.isIntegral_of_isDomain
      (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K) ?_
    intro h
    let i : Fin (m + 2) := ⟨0, by omega⟩
    have hx : (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) K) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K) :=
      HomogeneousIdeal.mem_irrelevant_of_mem
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K)
        (x := (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) K)) (i := (1 : ℕ))
        (hi := by norm_num) (hx := MvPolynomial.X_mem_homogeneousSubmodule (R := K) i)
    have hx' : (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) K) ∈
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K)).toIdeal :=
      HomogeneousIdeal.mem_iff.mpr hx
    rw [h] at hx'
    have hx0 : (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) K) = 0 := by
      simpa [HomogeneousIdeal.toIdeal_bot] using hx'
    exact MvPolynomial.X_ne_zero i hx0
  haveI : AlgebraicGeometry.IsIntegral D := by
    let : IsDomain (MvPolynomial (Fin (m + 1)) K) := inferInstance
    refine AlgebraicGeometry.Proj.isIntegral_of_isDomain
      (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) ?_
    intro h
    let i : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
    have hx : (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K) :=
      HomogeneousIdeal.mem_irrelevant_of_mem
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)
        (x := (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K)) (i := (1 : ℕ))
        (hi := by norm_num) (hx := MvPolynomial.X_mem_homogeneousSubmodule (R := K) i)
    have hx' : (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) ∈
        (HomogeneousIdeal.irrelevant
          (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) K)).toIdeal :=
      HomogeneousIdeal.mem_iff.mpr hx
    rw [h] at hx'
    have hx0 : (MvPolynomial.X i : MvPolynomial (Fin (m + 1)) K) = 0 := by
      simpa [HomogeneousIdeal.toIdeal_bot] using hx'
    exact MvPolynomial.X_ne_zero i hx0
  have hdimT : topologicalKrullDim T = ((m + 1 : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin K (r := m + 2) (by omega)]
    norm_num
  have hdimD : topologicalKrullDim D = ((m : ℕ) : WithBot ℕ∞) := by
    rw [Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin K (r := m + 1) (by omega)]
    norm_num

  -- A fiberwise equivalence from an isomorphism of the underlying strong transformations.
  have isFib_of_iso : ∀ {A B : StackInGroupoids.{0}}
      (e : StackInGroupoids.Hom A B) (e' : StackInGroupoids.Hom B A),
      e.vcomp e' = Pseudofunctor.StrongTrans.id A.toSchPseudofunctor →
      e'.vcomp e = Pseudofunctor.StrongTrans.id B.toSchPseudofunctor →
      e.IsFiberwiseEquiv := by
    intro A B e e' h1 h2
    rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro U
    let hIso1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := A.toSchPseudofunctor) (G := A.toSchPseudofunctor))
        (e.vcomp e') (Pseudofunctor.StrongTrans.id A.toSchPseudofunctor) := eqToIso h1
    let hIso2 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := B.toSchPseudofunctor) (G := B.toSchPseudofunctor))
        (e'.vcomp e) (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) := eqToIso h2
    have h1T := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hIso1 (.mk (Opposite.op U)))
    have h2T := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hIso2 (.mk (Opposite.op U)))
    exact Functor.IsEquivalence.mk' ((e'.app (.mk (Opposite.op U))).toFunctor) h1T.symm h2T

  -- Test-point characterization of a closed substack obtained from a closed immersion.
  have char_of_iso :
      ∀ {D0 : Scheme.{0}} (iD0 : D0 ⟶ T) [AlgebraicGeometry.IsClosedImmersion iD0]
        (I0 : IntegralSubstack.IntegralClosedSubstack S_T)
        (e0 : (ClosedSubstack.toStackOver S_T I0.W).toOver ≅
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.mk (iD0 ≫ hT)).hom))).toOver),
        Pseudofunctor.StrongTrans.vcomp (Over.Hom.left e0.inv)
          (Over.Hom.left (ClosedSubstack.inclusionOver S_T I0.W)) = schemeStackMap iD0 →
        ∀ (T0 : Scheme.{0}) (f : T0 ⟶ T),
          I0.W.objects.prop ⟨op T0⟩ ⟨⟨f⟩⟩ ↔ ∃ g : T0 ⟶ D0, g ≫ iD0 = f := by
    intro D0 iD0 hImm I0 e0 hincl0 T0 f
    have h1 : e0.hom.left.vcomp e0.inv.left =
        Pseudofunctor.StrongTrans.id I0.W.toStack.toSchPseudofunctor := by
      exact congrArg CategoryTheory.Over.Hom.left e0.hom_inv_id
    have h2 : e0.inv.left.vcomp e0.hom.left =
        Pseudofunctor.StrongTrans.id (schemeStack D0).toSchPseudofunctor := by
      exact congrArg CategoryTheory.Over.Hom.left e0.inv_hom_id
    constructor
    · intro hf
      let x : I0.W.toStack.toSchPseudofunctor.obj ⟨op T0⟩ := ⟨⟨⟨f⟩⟩, hf⟩
      let u : (schemeStack D0).toSchPseudofunctor.obj ⟨op T0⟩ :=
        (e0.hom.left.app ⟨op T0⟩).toFunctor.obj x
      let g : T0 ⟶ D0 := u.down.as
      refine ⟨g, ?_⟩
      have hxback : (e0.inv.left.app ⟨op T0⟩).toFunctor.obj u = x := by
        have h := congrArg (fun τ => (τ.app ⟨op T0⟩).toFunctor.obj x) h1
        change (e0.inv.left.app ⟨op T0⟩).toFunctor.obj
            ((e0.hom.left.app ⟨op T0⟩).toFunctor.obj x) =
          (Pseudofunctor.StrongTrans.id I0.W.toStack.toSchPseudofunctor |>.app ⟨op T0⟩).toFunctor.obj x at h
        have hid : (Pseudofunctor.StrongTrans.id I0.W.toStack.toSchPseudofunctor |>.app ⟨op T0⟩).toFunctor.obj x = x := rfl
        exact h.trans hid
      have hx_incl : ((I0.W.inclusionOver S_T).left.app ⟨op T0⟩).toFunctor.obj x =
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ from ⟨⟨g ≫ iD0⟩⟩) := by
        rw [← hxback]
        change ((e0.inv.left.vcomp (I0.W.inclusionOver S_T).left).app ⟨op T0⟩).toFunctor.obj u = _
        rw [hincl0]
        rfl
      have hfi : f = g ≫ iD0 := by
        have h := congrArg
          (fun z : (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ => z.down.as) hx_incl
        exact h
      exact hfi.symm
    · rintro ⟨g, hg⟩
      let u : (schemeStack D0).toSchPseudofunctor.obj ⟨op T0⟩ := ⟨⟨g⟩⟩
      let x := (e0.inv.left.app ⟨op T0⟩).toFunctor.obj u
      have hx_incl : ((I0.W.inclusionOver S_T).left.app ⟨op T0⟩).toFunctor.obj x =
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ from ⟨⟨f⟩⟩) := by
        change ((e0.inv.left.vcomp (I0.W.inclusionOver S_T).left).app ⟨op T0⟩).toFunctor.obj u = _
        rw [hincl0]
        change (show (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ from ⟨⟨g ≫ iD0⟩⟩) =
          (show (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ from ⟨⟨f⟩⟩)
        rw [hg]
      have hprop : I0.W.objects.prop ⟨op T0⟩ x.1 := x.2
      have hxval : x.1 = (show (schemeStack T).toSchPseudofunctor.obj ⟨op T0⟩ from ⟨⟨f⟩⟩) := hx_incl
      rw [hxval] at hprop
      exact hprop

  -- The fundamental class of an integral closed substack of the scheme stack, read on the scheme.
  have fundamental_eq :
      ∀ {D0 : Scheme.{0}} (iD0 : D0 ⟶ T) [AlgebraicGeometry.IsClosedImmersion iD0] [AlgebraicGeometry.IsIntegral D0]
        (I0 : IntegralSubstack.IntegralClosedSubstack S_T)
        (e0 : (ClosedSubstack.toStackOver S_T I0.W).toOver ≅
          (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.mk (iD0 ≫ hT)).hom))).toOver),
        Pseudofunctor.StrongTrans.vcomp (Over.Hom.left e0.inv)
          (Over.Hom.left (ClosedSubstack.inclusionOver S_T I0.W)) = schemeStackMap iD0 →
        ∀ (d : ℤ), I0.dimension = WithBot.some (Int.toNat d : ℕ∞) → 0 ≤ d →
        ∀ (p0 : T) (hp0eq :
            StackPoints.ofScheme (schemeStackMap iD0) (genericPoint D0) =
              StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) p0)
          (hp0mem : Function.locallyFinsuppWithin.single p0 1 ∈
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d),
          LinearMap.lTensor ℚ
              (exists_addEquiv_chowGroup_schemeStack K T d).choose.toAddMonoidHom.toIntLinearMap
              (closedSubstackFundamentalChowClass P hP I0.W d) =
            (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
              (⟨Function.locallyFinsuppWithin.single p0 1, hp0mem⟩ :
                TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d) := by
    intro D0 iD0 hImm hInt I0 e0 hincl0 d hIdim hd0 p0 hp0eq hp0mem
    have h1 : e0.hom.left.vcomp e0.inv.left =
        Pseudofunctor.StrongTrans.id I0.W.toStack.toSchPseudofunctor := by
      exact congrArg CategoryTheory.Over.Hom.left e0.hom_inv_id
    have h2 : e0.inv.left.vcomp e0.hom.left =
        Pseudofunctor.StrongTrans.id (schemeStack D0).toSchPseudofunctor := by
      exact congrArg CategoryTheory.Over.Hom.left e0.inv_hom_id
    have ht_fib : (show StackInGroupoids.Hom (schemeStack D0) I0.W.toStack from e0.inv.left).IsFiberwiseEquiv :=
      isFib_of_iso (show StackInGroupoids.Hom (schemeStack D0) I0.W.toStack from e0.inv.left)
        (show StackInGroupoids.Hom I0.W.toStack (schemeStack D0) from e0.hom.left) h2 h1
    have htEt : IsRepresentableWith (HoldsViaSome @Etale)
        (F := (schemeStack D0).toSchPseudofunctor) (G := I0.W.toStack.toSchPseudofunctor)
        (show StackInGroupoids.Hom (schemeStack D0) I0.W.toStack from e0.inv.left) :=
      IsRepresentableWith.of_fiberwiseEquiv _ ht_fib (HoldsViaSome @Etale)
        (fun S => holdsViaSome_id (P := @Etale) (fun _ => inferInstance) S)
    have htSurj : IsRepresentableWith (HoldsViaSome @Surjective)
        (F := (schemeStack D0).toSchPseudofunctor) (G := I0.W.toStack.toSchPseudofunctor)
        (show StackInGroupoids.Hom (schemeStack D0) I0.W.toStack from e0.inv.left) :=
      IsRepresentableWith.of_fiberwiseEquiv _ ht_fib (HoldsViaSome @Surjective)
        (fun S => holdsViaSome_id (P := @Surjective) (fun _ => inferInstance) S)
    obtain ⟨ξ, α, hξ, huniq, hα, hgen_basis⟩ :=
      (rationalCycleBasisComparison P hP d).choose_spec ⟨I0, ⟨hIdim, hd0⟩⟩ D0
        (show StackInGroupoids.Hom (schemeStack D0) I0.W.toStack from e0.inv.left) htEt htSurj
    let phi := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
    let psi := StackPoints.ofScheme (schemeStackMap iD0)
    have hpsi_phi : ∀ x : D0, psi x = phi (iD0 x) := fun x =>
      schemeStackMap_ofScheme_id iD0 x
    have hphi_cont : Continuous phi :=
      (isHomeomorph_stackPointsOfScheme_id T).homeomorph.continuous
    have hpsi_cont : Continuous psi := by
      have hEq : psi = fun x => phi (iD0 x) := funext hpsi_phi
      rw [hEq]
      exact hphi_cont.comp (Scheme.Hom.continuous iD0)
    have hclosed_range : IsClosed (Set.range iD0.base) :=
      (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding iD0).isClosed_range
    have hrange_closed : IsClosed (Set.range psi) := by
      have hEq_range : Set.range psi = phi '' Set.range iD0 := by
        ext z
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨iD0 x, ⟨x, rfl⟩, (hpsi_phi x).symm⟩
        · rintro ⟨y, ⟨x, rfl⟩, rfl⟩
          exact ⟨x, hpsi_phi x⟩
      rw [hEq_range]
      exact (isHomeomorph_stackPointsOfScheme_id T).homeomorph.isClosedMap _ hclosed_range
    have hpsi_closure : closure ({psi (genericPoint D0)} : Set (StackPoints (schemeStack T))) =
        Set.range psi := by
      apply Set.Subset.antisymm
      · apply closure_minimal (by simp [Set.range]) hrange_closed
      · have hg : closure ({genericPoint D0} : Set D0) = Set.univ := genericPoint_spec D0
        calc Set.range psi = psi '' (Set.univ : Set D0) := by simp [Set.image_univ]
          _ = psi '' closure ({genericPoint D0} : Set D0) := by rw [hg]
          _ ⊆ closure (psi '' ({genericPoint D0} : Set D0)) :=
            image_closure_subset_closure_image hpsi_cont
          _ = closure ({psi (genericPoint D0)} : Set (StackPoints (schemeStack T))) := by simp
    have hrange_t : Set.range (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.vcomp (Over.Hom.left e0.inv)
          (Over.Hom.left (ClosedSubstack.inclusionOver P I0.W)))) =
        Set.range psi := by
      exact congrArg (fun τ => Set.range (StackPoints.ofScheme τ)) hincl0
    have hξ' : closure ({ξ} : Set (StackPoints (schemeStack T))) = Set.range psi := by
      exact hξ.trans hrange_t
    have hξ_eq : psi (genericPoint D0) = ξ :=
      huniq (psi (genericPoint D0)) (hpsi_closure.trans hξ'.symm)
    have hξ_phi : ξ = phi p0 :=
      hξ_eq.symm.trans hp0eq
    let e_chow := (exists_addEquiv_chowGroup_schemeStack K T d).choose
    have he_spec := (exists_addEquiv_chowGroup_schemeStack K T d).choose_spec
    have hcycle_fun : ∀ y : T,
        ((cyclesSchemeStackHom T d α :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d) : AlgebraicCycle T ℤ) y =
          (Function.locallyFinsuppWithin.single p0 1 : AlgebraicCycle T ℤ) y := by
      intro y
      have hlhs : ((cyclesSchemeStackHom T d α :
            TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d) : AlgebraicCycle T ℤ) y =
          (α : Function.locallyFinsuppWithin (Set.univ : Set (StackPoints (schemeStack T))) ℤ)
            (StackPoints.ofScheme
              (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) y) := rfl
      rw [hlhs, hα]
      rw [Function.locallyFinsuppWithin.single_apply, Function.locallyFinsuppWithin.single_apply]
      have hφinj : Function.Injective phi :=
        (isHomeomorph_stackPointsOfScheme_id T).homeomorph.injective
      by_cases hy : y = p0
      · have hEq : phi y = ξ := by rw [hy, hξ_phi]
        rw [if_pos hEq, if_pos hy]
      · have hne : phi y ≠ ξ := by
          intro h
          apply hy
          apply hφinj
          rw [h, hξ_phi]
        rw [if_neg hne, if_neg hy]
    have hcycle_eq : cyclesSchemeStackHom T d α =
        (⟨Function.locallyFinsuppWithin.single p0 1, hp0mem⟩ :
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d) := by
      apply Subtype.ext
      ext y
      exact hcycle_fun y
    rw [closedSubstackFundamentalChowClass_eq_quotient_single (X := P) hP I0 d ⟨hIdim, hd0⟩]
    rw [rationalChowQuotientComparison_mk P hP d
      (Finsupp.single ⟨I0, ⟨hIdim, hd0⟩⟩ (1 : ℚ))]
    rw [hgen_basis]
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
    have he : e_chow (ChowGroup.cycleClass α) =
        Chow.cycleClass (cyclesSchemeStackHom T d α) :=
      he_spec α (cyclesSchemeStackHom T d α) (fun _ => rfl)
    change (1 : ℚ) ⊗ₜ[ℤ] e_chow (ChowGroup.cycleClass α) =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass (⟨Function.locallyFinsuppWithin.single p0 1, hp0mem⟩ :
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T d)
    rw [he, hcycle_eq]

  -- The hyperplane closed substack and its integral closed substack model.
  have hH := Classical.choose_spec (closedSubstack_of_isClosedImmersion iD)
  obtain ⟨I, eD, hdimI, hinclI⟩ :=
    exists_integralClosedSubstack_of_closedSubscheme (K := K) (T := T)
      (hT := hT) hS_T iD
  have hIW_char := char_of_iso iD I eD hinclI
  have hobj : H.objects = I.W.objects := by
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T' x
    apply propext
    rcases T' with ⟨T0'⟩
    rcases T0' with ⟨T0⟩
    rcases x with ⟨x⟩
    rcases x with ⟨f⟩
    rw [hH T0 f, hIW_char T0 f]
  have hIH : H = I.W := ClosedSubstack.ext hobj
  have hIdim : I.dimension = WithBot.some (Int.toNat (m : ℤ) : ℕ∞) ∧ 0 ≤ (m : ℤ) := by
    constructor
    · have : I.dimension = (m : WithBot ℕ∞) := hdimI.trans hdimD
      simpa using this
    · exact Int.natCast_nonneg m
  have hIdim' : I.dimension = (m : WithBot ℕ∞) := hIdim.1.trans (by simp)

  -- The eta point of the hyperplane and the cycle computation of the first Chern class.
  have hgen : genericPoint T ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T ((m : ℤ) + 1) := by
    have h1 : genericPoint T ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension T ((m + 1 : ℕ) : ℤ) := by
      refine (TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension_iff_eq_genericPoint K hdimT).2 ?_
      rfl
    convert h1 using 2
    omega
  haveI : Nontrivial (Fin (m + 2)) :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  obtain ⟨eta, hetaid, hetamem, hcyc⟩ :=
    HodgeAtoms.cyclesChernCap_twistingSheaf_genericPoint (K := K)
      (I := Fin (m + 2)) (i₀ := Fin.last (m + 1)) (n := (m : ℤ)) hgen
  have hrange : Set.range iD.base = {y : T | MvPolynomial.X (Fin.last (m + 1)) ∈
      (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K) from y).asHomogeneousIdeal.toIdeal} := by
    ext y
    have hmem := HodgeAtoms.mem_range_proj_map_iff (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom m K)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom m K)
      (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_surjective (n := m) (R := K)) y
    change (y ∈ Set.range (AlgebraicGeometry.Proj.map
      (AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom m K)
      (AlgebraicGeometry.ProjectiveSpace.irrelevant_le_map_hyperplaneGradedHom m K)).base) ↔
      MvPolynomial.X (Fin.last (m + 1)) ∈
        (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K) from y).asHomogeneousIdeal.toIdeal
    rw [hmem]
    constructor
    · intro hy
      have hX : MvPolynomial.X (Fin.last (m + 1)) ∈
          (show ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K) from y).asHomogeneousIdeal.toIdeal := by
        apply hy
        simp [AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_apply]
      exact hX
    · intro hX a ha
      have hker : MvPolynomial.killLast K (m + 1) a = 0 := by
        simpa [AlgebraicGeometry.ProjectiveSpace.hyperplaneGradedHom_apply] using ha
      obtain ⟨q, rfl⟩ := MvPolynomial.exists_eq_X_last_mul_of_killLast_eq_zero (R := K) (n := m + 1) hker
      exact Ideal.mul_mem_right q _ hX
  have heta_closure : closure ({eta} : Set T) = Set.range iD.base := by
    rw [hrange]
    ext y
    constructor
    · intro hy
      let A := ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K)
      have hyP : (y : A) ∈ closure ({eta} : Set A) := hy
      have hle := (ProjectiveSpectrum.le_iff_mem_closure (x := (eta : A)) (y := (y : A))).2 hyP
      have hle' := (ProjectiveSpectrum.as_ideal_le_as_ideal (x := (eta : A)) (y := (y : A))).1 hle
      exact (show (eta : A).asHomogeneousIdeal.toIdeal ≤ (y : A).asHomogeneousIdeal.toIdeal from hle')
        (by rw [hetaid]; exact Ideal.mem_span_singleton_self _)
    · intro hX
      let A := ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (m + 2)) K)
      have hle := (ProjectiveSpectrum.as_ideal_le_as_ideal (x := (eta : A)) (y := (y : A))).2 (by
        show (eta : A).asHomogeneousIdeal.toIdeal ≤ (y : A).asHomogeneousIdeal.toIdeal
        rw [hetaid, Ideal.span_singleton_le_iff_mem]
        exact hX)
      have hyP : (y : A) ∈ closure ({eta} : Set A) :=
        (ProjectiveSpectrum.le_iff_mem_closure (x := (eta : A)) (y := (y : A))).1 hle
      exact hyP
  have hclosed_range : IsClosed (Set.range iD.base) :=
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding iD).isClosed_range
  have hpD_closure : closure ({iD (genericPoint D)} : Set T) = Set.range iD.base := by
    apply Set.Subset.antisymm
    · exact closure_minimal (by simp [Set.range]) hclosed_range
    · have hg : closure ({genericPoint D} : Set D) = Set.univ := genericPoint_spec D
      calc Set.range iD.base = iD.base '' (Set.univ : Set D) := by simp [Set.image_univ]
        _ = iD.base '' closure ({genericPoint D} : Set D) := by rw [hg]
        _ ⊆ closure (iD.base '' ({genericPoint D} : Set D)) :=
          image_closure_subset_closure_image iD.continuous
        _ = closure ({iD (genericPoint D)} : Set T) := by simp
  haveI : T0Space T := (Stacks.Chow.scheme_t0Space_and_quasiSober T).1
  have heta_eq : iD (genericPoint D) = eta :=
    (IsGenericPoint.eq (show IsGenericPoint eta (Set.range iD.base) from heta_closure)
      (show IsGenericPoint (iD (genericPoint D)) (Set.range iD.base) from hpD_closure)).symm

  -- The normalized cycle class is the hyperplane class on the scheme stack.
  have heta_mem_shift : Function.locallyFinsuppWithin.single (iD (genericPoint D)) 1 ∈
      TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T (m : ℤ) := by
    rw [heta_eq]
    exact hetamem
  have hp0eq : StackPoints.ofScheme (schemeStackMap iD) (genericPoint D) =
      StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor) eta := by
    rw [schemeStackMap_ofScheme_id iD (genericPoint D), heta_eq]
  have hfund_I : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K T (m : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        (closedSubstackFundamentalChowClass P hP I.W (m : ℤ)) =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
        (⟨Function.locallyFinsuppWithin.single eta 1, hetamem⟩ :
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T (m : ℤ)) :=
    fundamental_eq iD I eD hinclI (m : ℤ) hIdim.1 hIdim.2 eta hp0eq hetamem

  -- The top fundamental class on the scheme stack is the generic point cycle.
  haveI : AlgebraicGeometry.IsClosedImmersion (𝟙 T) := inferInstance
  obtain ⟨Itop, eDtop, hdimTop, hinclTop⟩ :=
    exists_integralClosedSubstack_of_closedSubscheme (K := K) (T := T)
      (hT := hT) hS_T (𝟙 T)
  have hItop_char := char_of_iso (𝟙 T) Itop eDtop hinclTop
  have htop_eq : ClosedSubstack.top P.X = Itop.W := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    funext T' x
    apply propext
    rcases T' with ⟨T0'⟩
    rcases T0' with ⟨T0⟩
    rcases x with ⟨x⟩
    rcases x with ⟨f⟩
    rw [hItop_char T0 f]
    constructor
    · intro _
      exact ⟨f, by simp⟩
    · intro _
      rw [ClosedSubstack.top_objects_prop]
      trivial
  have hItopdim : Itop.dimension = WithBot.some (Int.toNat ((m : ℤ) + 1) : ℕ∞) ∧
      0 ≤ ((m : ℤ) + 1) := by
    constructor
    · have : Itop.dimension = ((m + 1 : ℕ) : WithBot ℕ∞) := hdimTop.trans hdimT
      have hcast : ((m + 1 : ℕ) : WithBot ℕ∞) =
          WithBot.some (Int.toNat ((m : ℤ) + 1) : ℕ∞) := by
        have hnat : Int.toNat ((m : ℤ) + 1) = m + 1 := by omega
        rw [hnat]
        rfl
      exact this.trans hcast
    · omega
  have hfund_top : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K T ((m : ℤ) + 1)).choose.toAddMonoidHom.toIntLinearMap
        (closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1)) =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
        (⟨Function.locallyFinsuppWithin.single (genericPoint T) 1,
          TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension hgen 1⟩ :
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T ((m : ℤ) + 1)) := by
    rw [htop_eq]
    have hp0eq_top : StackPoints.ofScheme (schemeStackMap (𝟙 T)) (genericPoint T) =
        StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)
          (genericPoint T) := by
      simpa using schemeStackMap_ofScheme_id (𝟙 T) (genericPoint T)
    exact fundamental_eq (𝟙 T) Itop eDtop hinclTop ((m : ℤ) + 1) hItopdim.1 hItopdim.2
      (genericPoint T) hp0eq_top (TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension hgen 1)

  -- Apply the scheme comparison to the first Chern operation.
  let Z : Over (Spec (CommRingCat.of K)) := Over.mk hT
  let B := stackProjSpaceO1 K (m + 1)
  have hB : ∀ (x : (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck)
      (t : x.base), (B.pullback x).rank t = 1 := by
    intro x t
    exact stackProjSpaceO1_rank (K := K) (m + 1) x t
  obtain ⟨eO1⟩ := stackProjSpaceO1_pullback_identity_iso (K := K) (m + 1)
  let N := (projSpaceO1 K (m + 1)).obj
  let beta_top : TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T ((m : ℤ) + 1) :=
    ⟨Function.locallyFinsuppWithin.single (genericPoint T) 1,
      TauCeti.AlgebraicGeometry.Chow.single_mem_cyclesOfDimension hgen 1⟩
  have hx_top : LinearMap.lTensor ℚ
        (exists_addEquiv_chowGroup_schemeStack K T ((m : ℤ) + 1)).choose.toAddMonoidHom.toIntLinearMap
        (closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1)) =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass beta_top := hfund_top
  haveI : SheafOfModules.isInvertible Z.left N := (projSpaceO1 K (m + 1)).property
  haveI : AlgebraicGeometry.IsLocallyNoetherian Z.left := by
    change AlgebraicGeometry.IsLocallyNoetherian T
    infer_instance
  haveI : LocallyOfFiniteType Z.hom := by
    change LocallyOfFiniteType hT
    exact (inferInstance : IsProper hT).toLocallyOfFiniteType
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf (StackOver.ofAlgSpace
        (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B) := by
    change TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P.X.toSchPseudofunctor) L
    infer_instance
  have hmain := firstChernChowOperation_schemeStack (K := K) (Z := Z)
    hP B hB N eO1 (m : ℤ) beta_top
    (closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1))
    hx_top
  have hcycN : HodgeAtoms.Chow.cyclesChernCap K N beta_top =
      Chow.cycleClass (⟨Function.locallyFinsuppWithin.single eta 1, hetamem⟩ :
        TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T (m : ℤ)) := by
    simpa [N, beta_top] using hcyc
  let xTop : rationalChowGroup P.X ((m : ℤ) + 1) :=
    closedSubstackFundamentalChowClass P hP (ClosedSubstack.top P.X) ((m : ℤ) + 1)
  let LHS : rationalChowGroup P.X (m : ℤ) :=
    rationalChowReindex (by omega : ((m : ℤ) + 1) - 1 = (m : ℤ))
      (firstChernChowOperation P hP L ((m : ℤ) + 1) xTop)
  let e_m := (exists_addEquiv_chowGroup_schemeStack K T (m : ℤ)).choose
  have hlin_inj : Function.Injective
      (LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap) := by
    have hcomp : (e_m.symm.toAddMonoidHom.toIntLinearMap).comp
        e_m.toAddMonoidHom.toIntLinearMap = LinearMap.id := by
      ext x
      change e_m.symm (e_m x) = x
      exact e_m.symm_apply_apply x
    have hleft : (LinearMap.lTensor ℚ
          (e_m.symm.toAddMonoidHom.toIntLinearMap)).comp
        (LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap) = LinearMap.id := by
      rw [← LinearMap.lTensor_comp, hcomp, LinearMap.lTensor_id]
    intro x y hxy
    have hx := congrArg (LinearMap.lTensor ℚ
      (e_m.symm.toAddMonoidHom.toIntLinearMap)) hxy
    change (LinearMap.lTensor ℚ (e_m.symm.toAddMonoidHom.toIntLinearMap)).comp
        (LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap) x =
      (LinearMap.lTensor ℚ (e_m.symm.toAddMonoidHom.toIntLinearMap)).comp
        (LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap) y at hx
    rw [hleft, LinearMap.id_apply, LinearMap.id_apply] at hx
    exact hx
  have hmain_lin : LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap LHS =
      (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
        (⟨Function.locallyFinsuppWithin.single eta 1, hetamem⟩ :
          TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T (m : ℤ)) := by
    calc LinearMap.lTensor ℚ e_m.toAddMonoidHom.toIntLinearMap LHS
        = (1 : ℚ) ⊗ₜ[ℤ] HodgeAtoms.Chow.cyclesChernCap K N beta_top := by
          dsimp only [LHS, xTop, e_m, P, Z, L, B, hT, T]
          exact hmain
      _ = (1 : ℚ) ⊗ₜ[ℤ] Chow.cycleClass
            (⟨Function.locallyFinsuppWithin.single eta 1, hetamem⟩ :
              TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension T (m : ℤ)) := by rw [hcycN]
  rw [hIH]
  apply hlin_inj
  exact hmain_lin.trans hfund_I.symm

end HodgeAtoms.Stack
