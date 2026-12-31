module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.proj_product_chern_pow_zero_base
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.closed_open_chern_operation_total_pow_eq_zero
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_hyperplane_preimage_equiv
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_projective_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_good
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_complement_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
public import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward_public.schemeStackOver_isProper
public import HodgeAtoms.Nodes.def.chow.refined_gysin_proper_public.proper_base_change
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_top_chern_cap_biprod.chern_cap_iso
public import HodgeAtoms.Nodes.def.chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
public import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_surjective.below_rank_cycle_trivial_bundle_localization_trivializing_open_finite_over_open
public import HodgeAtoms.Nodes.def.dm_stack_chern_character.chern_operation_total.api
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum Pseudofunctor.StrongTrans
open scoped CategoryTheory.Pseudofunctor.StrongTrans
open scoped AlgebraicGeometry.ProjectiveSpace
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

/-- The closed substack of `P^{n+1} × X` cut out by the inverse image of Oka's hyperplane
`{X_{n+1} = 0}`. -/
abbrev projProductHyperplane (K : Type u) [CommRing K] (n : ℕ)
    (X : StackOver (Spec (CommRingCat.of K))) :
    ClosedSubstack (StackOver.twoFibreProduct
      (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).X :=
  let H0 : ClosedSubstack (projStack K (n + 1)).X :=
    Classical.choose (closedSubstack_of_isClosedImmersion
      (AlgebraicGeometry.ProjectiveSpace.hyperplane n K))
  H0.inverseImage (StackOver.twoFibreProductFst
    (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).left

/-- Surjectivity of the flat pullback from `X` to the complement of the hyperplane in
`P^{n+1} ×_{Spec K} X`, in all degrees shifted by the relative dimension. -/
def projProductHyperplanePullbackSurj (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (n : ℕ) : Prop :=
  let P := StackOver.twoFibreProduct (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
  let q := StackOver.twoFibreProductSnd
    (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
  let H := projProductHyperplane K n X
  let hP : IsSeparatedDMFiniteType P :=
    twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K (n + 1))
      (toBaseHomL X) (toBaseHomL (projStack K (n + 1)))
  let hH : IsSeparatedDMFiniteType (H.toStackOver P) :=
    isSeparatedDMFiniteType_closedSubstack P hP H
  let hU : IsSeparatedDMFiniteType (H.openComplement P).1 :=
    chowLocalizationOpenGood P H hP
  let uX : StackOver.Hom (H.openComplement P).1 X :=
    Over.homMk ((H.openComplement P).2.left ≫ q.left)
      (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2])
  let hj := representableOpenImmersion_flat_pure_zero
    (H.openComplement P).2.left (chowLocalizationOpenComplementRepresentable P H)
  let qfp := projProductPr_flat_pureL K (n + 1) X hX
  let hu := flat_and_pure_rel_dim_comp hU hP hX (H.openComplement P).2 q
    hj.1 qfp.1 0 (n + 1) hj.2 qfp.2
  let huFlat : IsFlatMorphismDMStacks uX.left := hu.1
  let huDim : IsPureRelativeDimensionDMStacks uX.left (n + 1) := hu.2
  ∀ (k' : ℤ)
    (y : rationalChowGroup (H.openComplement P).1.X (k' + ((n + 1 : ℕ) : ℤ))),
    ∃ a : rationalChowGroup X.X k',
      rationalChowFlatPullback hU hX uX huFlat (n + 1) huDim k' a = y

/-- The induction step of the Chern-operation nilpotence argument on `P^n × X`: if the
`k`-th power of the total `j`-th Chern operation of a constant-rank bundle `B` on `X`
vanishes, then its pullback to `P^n × X` has vanishing `k`-th power of the same total Chern
operation, provided the flat pullback from `X` to the hyperplane complement in
`P^{n+1} × X` is surjective in all degrees. -/
@[blueprint "HodgeAtoms.Stack.projProduct_chernOperationTotal_pow_eq_zero"]
theorem projProduct_chernOperationTotal_pow_eq_zero
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (hX : IsSeparatedDMFiniteType X)
    (B : StackFiniteLocallyFreeModule X.X) (d : ℕ)
    (hB : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = d)
    (j k : ℕ)
    (hXnil : chernOperationTotal X hX B d hB j ^ k = 0)
    (hsurj : ∀ n : ℕ, projProductHyperplanePullbackSurj K X hX n) :
    ∀ n : ℕ,
      let P := StackOver.twoFibreProduct (toBaseHomL (projStack K n)) (toBaseHomL X)
      let q := StackOver.twoFibreProductSnd
        (toBaseHomL (projStack K n)) (toBaseHomL X)
      let hP : IsSeparatedDMFiniteType P :=
        twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K n)
          (toBaseHomL X) (toBaseHomL (projStack K n))
      chernOperationTotal P hP (stackFiniteLocallyFree_pullback q.left B) d
        (fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj x) t) j ^ k = 0 := by
  intro n
  induction n with
  | zero =>
      exact twoFibreProduct_chernOperationTotal_pow_eq_zero_zero X hX B d hB j k hXnil
  | succ n ih =>
      -- The output stack `P = P^{n+1} × X`, its second projection `q`, and the closed
      -- hyperplane `H`.
      let P := StackOver.twoFibreProduct
        (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
      let q := StackOver.twoFibreProductSnd
        (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)
      let H : ClosedSubstack P.X := projProductHyperplane K n X
      let hP : IsSeparatedDMFiniteType P :=
        twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K (n + 1))
          (toBaseHomL X) (toBaseHomL (projStack K (n + 1)))
      let hH : IsSeparatedDMFiniteType (H.toStackOver P) :=
        isSeparatedDMFiniteType_closedSubstack P hP H
      let hU : IsSeparatedDMFiniteType (H.openComplement P).1 :=
        chowLocalizationOpenGood P H hP
      let uX : StackOver.Hom (H.openComplement P).1 X :=
        Over.homMk ((H.openComplement P).2.left ≫ q.left)
          (by rw [Category.assoc, Over.w q, Over.w (H.openComplement P).2])
      have hqfp := projProductPr_flat_pureL K (n + 1) X hX
      have hqflat : IsFlatMorphismDMStacks q.left := hqfp.1
      have hqpure : IsPureRelativeDimensionDMStacks q.left (n + 1) := hqfp.2
      have hj := representableOpenImmersion_flat_pure_zero
        (H.openComplement P).2.left (chowLocalizationOpenComplementRepresentable P H)
      have hu := flat_and_pure_rel_dim_comp hU hP hX (H.openComplement P).2 q
        hj.1 hqflat 0 (n + 1) hj.2 hqpure
      have huFlat : IsFlatMorphismDMStacks uX.left := hu.1
      have huDim : IsPureRelativeDimensionDMStacks uX.left (n + 1) := hu.2
      -- Properness of the second projection `q = pr_X`.
      have hProp : IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K) :=
        inferInstance
      have hProjProper : dmFiniteTypeProperStacks.IsProperStack (projStack K (n + 1)) :=
        @schemeStackOver_isProper (Spec (CommRingCat.of K)) _ _
          (Over.mk (AlgebraicGeometry.ProjectiveSpace.toSpec (n + 1) K)) hProp
      have hBase : IsSeparatedDMFiniteType (baseStackL (Spec (CommRingCat.of K))) :=
        baseStackL_dm K
      have hpBase : IsProperMorphismDMStacks (projStack_dm K (n + 1)) hBase
          (toBaseHomL (projStack K (n + 1))) :=
        properDMStack_hom_isProper (projStack_dm K (n + 1)) hBase hProjProper _
      have hsq : IsTwoCartesian
          (StackOver.twoFibreProductFst
            (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).left
          (StackOver.twoFibreProductSnd
            (toBaseHomL (projStack K (n + 1))) (toBaseHomL X)).left
          (toBaseHomL (projStack K (n + 1))).left (toBaseHomL X).left :=
        stackTwoFibreProductCartesianCell_isTwoCartesian
          (toBaseHomL (projStack K (n + 1))).left (toBaseHomL X).left
      have hqproper : IsProperMorphismDMStacks hP hX q :=
        isProperMorphismDMStacks_of_isTwoCartesian (projStack_dm K (n + 1)) hBase hP hX
          hpBase hsq
      -- Nilpotence on the hyperplane `H`, transferred from the induction hypothesis on
      -- `P^n × X` via the fibrewise equivalence `e` and its inverse `e'`.
      let X' := StackOver.twoFibreProduct
        (toBaseHomL (projStack K n)) (toBaseHomL X)
      let q' := StackOver.twoFibreProductSnd
        (toBaseHomL (projStack K n)) (toBaseHomL X)
      let hX' : IsSeparatedDMFiniteType X' :=
        twoFibreProduct_dmFiniteType hX (baseStackL_dm K) (projStack_dm K n)
          (toBaseHomL X) (toBaseHomL (projStack K n))
      let B' := stackFiniteLocallyFree_pullback q'.left B
      let hB' : ∀ (x : X'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (B'.pullback x).rank t = d :=
        fun x t => hB ((Pseudofunctor.CoGrothendieck.map q'.left).obj x) t
      have hn' : chernOperationTotal X' hX' B' d hB' j ^ k = 0 := ih
      have hHnil : chernOperationTotal (H.toStackOver P) hH
          (stackFiniteLocallyFree_pullback (H.inclusionOver P).left
            (stackFiniteLocallyFree_pullback q.left B)) d
          (fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj
            ((Pseudofunctor.CoGrothendieck.map (H.inclusionOver P).left).obj x)) t) j ^ k = 0 := by
        obtain ⟨e, he, ⟨σ0⟩, _⟩ := projProduct_hyperplane_inverseImage_equiv K n X
        obtain ⟨e', he', ⟨u⟩, ⟨_⟩⟩ :=
          StackOver.exists_inverse_of_isFiberwiseEquiv e he
        have hσ0' :
            (show X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
                e.left.vcomp ((H.inclusionOver P).left.vcomp q.left)) ≅
              (show X'.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from q'.left) :=
          σ0
        let e'L : ((H.toStackOver P).X.toSchPseudofunctor ⟶
              X'.X.toSchPseudofunctor) := e'.left
        let eL : (X'.X.toSchPseudofunctor ⟶
              (H.toStackOver P).X.toSchPseudofunctor) := e.left
        let iq : ((H.toStackOver P).X.toSchPseudofunctor ⟶
              X.X.toSchPseudofunctor) :=
          (H.inclusionOver P).left.vcomp q.left
        let τ :
            (show (H.toStackOver P).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
                (H.inclusionOver P).left.vcomp q.left) ≅
              (show (H.toStackOver P).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
                e'.left.vcomp q'.left) :=
          (Bicategory.leftUnitor iq).symm ≪≫
            Bicategory.whiskerRightIso u.symm iq ≪≫
            Bicategory.associator e'L eL iq ≪≫
            Bicategory.whiskerLeftIso e'L hσ0'
        let B_e := stackFiniteLocallyFree_pullback e'.left B'
        let hB_e : ∀ (x : (H.toStackOver P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (B_e.pullback x).rank t = d :=
          fun x t => hB' ((Pseudofunctor.CoGrothendieck.map e'.left).obj x) t
        have hTransfer : chernOperationTotal (H.toStackOver P) hH B_e d hB_e j ^ k = 0 :=
          chernOperationTotal_pow_eq_zero_of_isFiberwiseEquiv hH hX' e' he' B' d hB' j k hn'
        let B_H := stackFiniteLocallyFree_pullback (H.inclusionOver P).left
          (stackFiniteLocallyFree_pullback q.left B)
        let hB_H : ∀ (x : (H.toStackOver P).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
            (B_H.pullback x).rank t = d :=
          fun x t => hB ((Pseudofunctor.CoGrothendieck.map q.left).obj
            ((Pseudofunctor.CoGrothendieck.map (H.inclusionOver P).left).obj x)) t
        obtain ⟨isoH⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
          (H.inclusionOver P).left q.left
          ((H.inclusionOver P).left.vcomp q.left) (Iso.refl _) B
        obtain ⟨isoE⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso
          e'.left q'.left (e'.left.vcomp q'.left) (Iso.refl _) B
        obtain ⟨isoτ⟩ := pullback_carrier_iso_of_modification τ B
        have hCarrier : B_H.carrier ≅ B_e.carrier :=
          isoH ≪≫ isoτ.symm ≪≫ isoE.symm
        have hEtale := stackFiniteLocallyFree_toEtaleIso_of_carrierIso hCarrier
        have hopEq : chernOperationTotal (H.toStackOver P) hH B_H d hB_H j =
            chernOperationTotal (H.toStackOver P) hH B_e d hB_e j := by
          apply DirectSum.linearMap_ext ℚ
          intro m
          apply LinearMap.ext
          intro γ
          change chernOperationTotal (H.toStackOver P) hH B_H d hB_H j
              (DirectSum.lof ℚ ℤ
                (fun v => rationalChowGroup (H.toStackOver P).X v) m γ) =
            chernOperationTotal (H.toStackOver P) hH B_e d hB_e j
              (DirectSum.lof ℚ ℤ
                (fun v => rationalChowGroup (H.toStackOver P).X v) m γ)
          rw [chernOperationTotal_lof (Y := H.toStackOver P) hH B_H d hB_H j m γ,
            chernOperationTotal_lof (Y := H.toStackOver P) hH B_e d hB_e j m γ]
          exact congrArg (DirectSum.lof ℚ ℤ
            (fun v => rationalChowGroup (H.toStackOver P).X v) (m - (j : ℤ)))
            (chernOperationsDMStacks_eq_of_toEtale_iso (H.toStackOver P) hH
              B_H B_e d hB_H hB_e hEtale j m γ)
        show chernOperationTotal (H.toStackOver P) hH B_H d hB_H j ^ k = 0
        rw [hopEq]
        exact hTransfer
      -- The flat pullback surjectivity on the open complement of the hyperplane.
      have hsurj_m := hsurj n
      exact closedOpen_chernOperationTotal_pow_eq_zero X hX P hP q hqflat (n + 1) hqpure
        hqproper B d hB j k hXnil H hH hU huFlat huDim hsurj_m hHnil

end HodgeAtoms.Stack

