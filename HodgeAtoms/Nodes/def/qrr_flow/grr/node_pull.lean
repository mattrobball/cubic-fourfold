module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_gysin
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.character_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.index_projection
import HodgeAtoms.Nodes.«def».qrr_flow.symmetry
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.twoFibreProductBaseChange.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

/-! # The Gysin map of a node under flat base change

Tools on all rational Chow groups for the flat pullback of the operator of a node datum. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)

/-- Proper pushforward along a composite is the composite of the pushforwards. -/
theorem qrrFlowGRRPush_comp {X Y Z : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z) (pq : StackOver.Hom X Z)
    (h : pq = (show X.toOver ⟶ Z.toOver from p ≫ q))
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (hpq : IsProperMorphismDMStacks hX hZ pq) (x : CH[X]) :
    qrrFlowGRRPush hX hZ pq hpq x = qrrFlowGRRPush hY hZ q hq (qrrFlowGRRPush hX hY p hp x) := by
  subst h
  have e : qrrFlowGRRPush hX hZ _ hpq = qrrFlowGRRPush hY hZ q hq ∘ₗ qrrFlowGRRPush hX hY p hp := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPush_lof, qrrFlowGRRPush_lof, qrrFlowGRRPush_lof,
      chowProperPushforward_comp_eq_of_iso hX hY hZ p q _ hp hq hpq ⟨Iso.refl _⟩ m]
    rfl
  exact LinearMap.congr_fun e x

/-- The projection formula for the Chern character on all rational Chow groups. -/
theorem qrrFlowGRRPush_character {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y)
    (hf : IsProperMorphismDMStacks hX hY f) (E : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) (x : CH[X]) :
    qrrFlowGRRPush hX hY f hf (qrrFlowGRRCharacterTotal hX (stackFiniteLocallyFree_pullback f.left E) r
      (stackFiniteLocallyFree_pullback_rank f.left E r hr) l x) =
      qrrFlowGRRCharacterTotal hY E r hr l (qrrFlowGRRPush hX hY f hf x) := by
  have e : qrrFlowGRRPush hX hY f hf ∘ₗ qrrFlowGRRCharacterTotal hX
      (stackFiniteLocallyFree_pullback f.left E) r
      (stackFiniteLocallyFree_pullback_rank f.left E r hr) l =
      qrrFlowGRRCharacterTotal hY E r hr l ∘ₗ qrrFlowGRRPush hX hY f hf := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRCharacterTotal_lof, qrrFlowGRRPush_lof, qrrFlowGRRPush_lof,
      qrrFlowGRRCharacterTotal_lof]
    exact congrArg _ (dmStackChernCharacter_properPushforward hX hY f hf E r hr l m γ)
  exact LinearMap.congr_fun e x

/-- Bundles that are isomorphic on the étale site have the same Chern character. -/
theorem qrrFlowGRRCharacterTotal_congr {X : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (A B : StackFiniteLocallyFreeModule X.X) (r : ℕ) (hA : ∀ x t, (A.pullback x).rank t = r)
    (hB : ∀ x t, (B.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale A ≅ stackFiniteLocallyFree_toEtale B)) (l : ℕ) :
    qrrFlowGRRCharacterTotal hX A r hA l = qrrFlowGRRCharacterTotal hX B r hB l := by
  obtain ⟨e⟩ := e
  refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
  simp only [LinearMap.comp_apply]
  rw [qrrFlowGRRCharacterTotal_lof, qrrFlowGRRCharacterTotal_lof,
    dmStackChernCharacter_eq_of_toEtale_iso X hX A B r hA hB e l m]

/-- The iterated pullback of a bundle is its pullback along a map isomorphic to the composite. -/
theorem qrrFlowGRRBundle_comp {A B C : StackInGroupoids.{0}}
    (ha : IsDeligneMumford A) (hb : IsDeligneMumford B) (hc : IsDeligneMumford C)
    (f : StackInGroupoids.Hom A B) (g : StackInGroupoids.Hom B C) (h : StackInGroupoids.Hom A C)
    (σ : Nonempty (@Iso (A.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (f.vcomp g) h)) (E : StackFiniteLocallyFreeModule C) :
    Nonempty (stackFiniteLocallyFree_toEtale
      (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback h E)) := by
  obtain ⟨σ⟩ := σ
  obtain ⟨i⟩ := stackFiniteLocallyFree_toEtale_pullback_iso f hb ha
    (stackFiniteLocallyFree_pullback g E)
  obtain ⟨j⟩ := nonempty_iso_pullback_toEtale_of_twoIso ha hb hc f g h σ E _
    (stackFiniteLocallyFree_toEtale_pullback_iso g hc hb E)
  exact ⟨i.symm ≪≫ j⟩

/-- A cell between maps to `U` gives one between their composites with a map from `U`. -/
theorem qrrFlowGRRCell_right {W Z U V : StackInGroupoids.{0}} {ψ : StackInGroupoids.Hom W Z}
    {s : StackInGroupoids.Hom Z U} {t : StackInGroupoids.Hom W U}
    (c : Nonempty (@Iso (W.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.vcomp s) t)) (v : StackInGroupoids.Hom U V) :
    Nonempty (@Iso (W.toSchPseudofunctor ⟶ V.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.vcomp (s.vcomp v)) (t.vcomp v)) := by
  obtain ⟨c⟩ := c
  let ψ' : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := ψ
  let s' : Z.toSchPseudofunctor ⟶ U.toSchPseudofunctor := s
  let t' : W.toSchPseudofunctor ⟶ U.toSchPseudofunctor := t
  let v' : U.toSchPseudofunctor ⟶ V.toSchPseudofunctor := v
  let c' : ψ' ≫ s' ≅ t' := c
  exact ⟨(α_ ψ' s' v').symm ≪≫ Bicategory.whiskerRightIso c' v'⟩

/-- Flat pullback takes a power of the character of a bundle to that of a bundle isomorphic to its
pullback. -/
theorem qrrFlowGRRCharacterPow_pull {X Y : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (d : ℕ) (hd : IsPureRelativeDimensionDMStacks f.left d)
    (E : StackFiniteLocallyFreeModule Y.X) (E' : StackFiniteLocallyFreeModule X.X) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hr' : ∀ x t, (E'.pullback x).rank t = r)
    (e : Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f.left E) ≅
      stackFiniteLocallyFree_toEtale E')) (l a : ℕ) (z : CH[Y]) :
    qrrFlowGRRPull hX hY f hf d hd ((qrrFlowGRRCharacterTotal hY E r hr l ^ a) z) =
      (qrrFlowGRRCharacterTotal hX E' r hr' l ^ a) (qrrFlowGRRPull hX hY f hf d hd z) := by
  rw [← qrrFlowGRRCharacterTotal_congr hX _ E' r (stackFiniteLocallyFree_pullback_rank f.left E r hr)
    hr' e l]
  induction a generalizing z with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ, pow_succ]
    exact (ih _).trans (congrArg _ (qrrFlowGRRCharacterTotal_pull hX hY f hf d hd E r hr l z))

/-- The Gysin map of a regular closed immersion commutes with flat pullback, with one base change
of the fibre product for all degrees. -/
theorem qrrFlowGRRGysin_pull {U A X C : StackOver B₀} (hU : IsSeparatedDMFiniteType U)
    (hA : IsSeparatedDMFiniteType A) (hX : IsSeparatedDMFiniteType X)
    (hC : IsSeparatedDMFiniteType C) (i : StackOver.Hom U A) (g : StackOver.Hom X A) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) (φ : StackOver.Hom C X)
    (flat : IsFlatMorphismDMStacks φ.left) (e : ℕ)
    (pure : IsPureRelativeDimensionDMStacks φ.left e) (g₁ : StackOver.Hom C A)
    (hg : g₁ = (show C.toOver ⟶ A.toOver from φ ≫ g))
    (hZ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g i))
    (hZ₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g₁ i)) :
    ∃ (ψ : StackOver.Hom (StackOver.twoFibreProduct g₁ i) (StackOver.twoFibreProduct g i))
      (flat' : IsFlatMorphismDMStacks ψ.left) (pure' : IsPureRelativeDimensionDMStacks ψ.left e),
      IsTwoCartesian ψ.left (StackOver.twoFibreProductFst g₁ i).left
        (StackOver.twoFibreProductFst g i).left φ.left ∧
      Nonempty (@Iso ((StackOver.twoFibreProduct g₁ i).X.toSchPseudofunctor ⟶ U.X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp (StackOver.twoFibreProductSnd g i).left)
        (StackOver.twoFibreProductSnd g₁ i).left) ∧
      ∀ x : CH[X], qrrFlowGRRGysin hU hA hC i g₁ d hi (qrrFlowGRRPull hC hX φ flat e pure x) =
        qrrFlowGRRPull hZ₁ hZ ψ flat' e pure' (qrrFlowGRRGysin hU hA hX i g d hi x) := by
  subst hg
  let g₁ : StackOver.Hom C A := (show C.toOver ⟶ A.toOver from φ ≫ g)
  let θ : @Iso (C.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((φ.left : C.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫
        (g.left : X.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor)) g₁.left := eqToIso rfl
  obtain ⟨sq, m, hm⟩ := StackOver.twoFibreProductBaseChange_isTwoCartesian g₁ g i φ θ
  let ψ := StackOver.twoFibreProductBaseChange g₁ g i φ θ
  obtain ⟨flat', pure'⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap sq) flat pure
  have hff : ∀ S : LocallyDiscrete Scheme.{0}ᵒᵖ,
      Nonempty ((((StackOver.twoFibreProductFst g i).left).app S).toFunctor.FullyFaithful) := by
    intro S
    obtain ⟨h₁, h₂⟩ := isClosedImmersion_fibrewise_fullyFaithful (StackOver.twoFibreProductFst g i).left
      (isClosedImmersion_twoFibreProductFst i g
        ((isStackRegularClosedImmersionOfCodimension_iff d i.left).1 hi).1) S.as.unop
    exact ⟨@Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ h₂ h₁⟩
  refine ⟨ψ, flat', pure', sq, ⟨Pseudofunctor.StrongTrans.isoMk (fun U => @asIso _ _ _ _ (m.app U) (hm U))
    (fun f => m.naturality f)⟩, ?_⟩
  have h : qrrFlowGRRGysin hU hA hC i g₁ d hi ∘ₗ qrrFlowGRRPull hC hX φ flat e pure =
      qrrFlowGRRPull hZ₁ hZ ψ flat' e pure' ∘ₗ qrrFlowGRRGysin hU hA hX i g d hi := by
    refine DirectSum.linearMap_ext ℚ fun k => LinearMap.ext fun γ => ?_
    obtain ⟨q, hq, hqn, sq', hk⟩ := refinedGysin_flat hU hA hX hC i g d hi φ flat e pure k
    obtain ⟨c₁⟩ := sq.twoCell
    obtain ⟨c₂⟩ := sq'.twoCell
    obtain ⟨σ⟩ := cancel_fullyFaithful_iso q.left ψ.left (StackOver.twoFibreProductFst g i).left
      (fun S => (hff S).some) (c₂ ≪≫ c₁.symm)
    change qrrFlowGRRGysin hU hA hC i g₁ d hi (qrrFlowGRRPull hC hX φ flat e pure
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) k γ)) =
      qrrFlowGRRPull hZ₁ hZ ψ flat' e pure' (qrrFlowGRRGysin hU hA hX i g d hi
        (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup X.X d) k γ))
    rw [qrrFlowGRRPull_lof, qrrFlowGRRGysin_lof, qrrFlowGRRGysin_lof, qrrFlowGRRPull_lof,
      ← dmFlatPullbackIsoInvariance hZ₁ hZ q ψ σ hq flat' e hqn pure' (k - (d : ℤ))]
    exact (congrArg _ (LinearMap.congr_fun hk γ)).trans
      (directSum_of_rationalChowReindex (show k - (d : ℤ) + (e : ℤ) = k + (e : ℤ) - (d : ℤ) by omega) _)
  exact fun x => LinearMap.congr_fun h x

end HodgeAtoms
