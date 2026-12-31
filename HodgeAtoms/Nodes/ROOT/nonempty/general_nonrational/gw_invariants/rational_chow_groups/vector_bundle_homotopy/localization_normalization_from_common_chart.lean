module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback.api
import Mathlib.CategoryTheory.MorphismProperty.Representable

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Packaging a common dominant chart into the stack pullback: the represented pullback
of the selected dense affine open of `S̄'` along `V_S → M_S → M_S̄` is an integral scheme
`C` with an open immersion into `V_S` and a dominant map into `V_S̄`; the common chart
lifts to `C`, and the function-field equation descends along the dominant lift. This is
the final step of `localization_normalization_function_field_pullback`. -/
@[blueprint "localization_normalization_from_common_chart"]
theorem localizationNormalizationFromCommonChart
    {K : Type u} [Field K] (S : StackOver (Spec (CommRingCat.of K)))
    (Sbar : StackOver (Spec (CommRingCat.of K)))
    (Sp : IntegralClosedSubstack S) (Sbarp : IntegralClosedSubstack Sbar)
    (_hSpWhole : Sp.W.objects.prop = ⊤) (_hSbarpWhole : Sbarp.W.objects.prop = ⊤)
    (i : StackOver.Hom S (Sbarp.W.toStackOver Sbar))
    (ψ : substackFunctionField Sbar Sbarp →+*
      substackFunctionField S Sp)
    (c : (selectedCoarseDenseAffineOpen S Sp).1 ⟶
        (selectedCoarseDenseAffineOpen Sbar Sbarp).1)
    (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen S Sp).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver S Sp.W).left.vcomp i.left).vcomp
          (selectedCoarseDenseAffineOpen Sbar Sbarp).2.1.left)))
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen S Sp).2.2.1]
    [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.1]
    (Ω : Scheme.{u}) [AlgebraicGeometry.IsIntegral Ω]
    (α : Ω ⟶ (selectedCoarseDenseAffineOpen S Sp).2.2.1)
    (β : Ω ⟶ (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.1)
    [IsDominant α] [IsDominant β]
    (hαβ : yoneda.map α ≫ (selectedCoarseDenseAffineOpen S Sp).2.2.2.1 ≫
        c.left.hom =
      yoneda.map β ≫ (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.2.1)
    (hFM : ∀ x : substackFunctionField Sbar Sbarp,
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) (ψ x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) :
    StackFunctionFieldPullback Sbar S Sbarp Sp i ψ := by
  classical
  have hjbar : (@IsOpenImmersion).presheaf
      (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.2.1 :=
    (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.2.2.2.2.2.2.2.1
  set g : yoneda.obj (selectedCoarseDenseAffineOpen S Sp).2.2.1 ⟶
      (selectedCoarseDenseAffineOpen Sbar Sbarp).1.left.obj :=
    (selectedCoarseDenseAffineOpen S Sp).2.2.2.1 ≫ c.left.hom with hg
  set C : Scheme.{u} := hjbar.rep.pullback g with hC
  set pSbar : C ⟶ (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.1 :=
    hjbar.rep.fst' g with hpSbar
  set pS : C ⟶ (selectedCoarseDenseAffineOpen S Sp).2.2.1 :=
    hjbar.rep.snd g with hpS
  haveI : IsOpenImmersion pS := hjbar.property_snd g
  have hℓeq : yoneda.map β ≫
        (selectedCoarseDenseAffineOpen Sbar Sbarp).2.2.2.1 =
      yoneda.map α ≫ g := by
    simp only [hg, Category.assoc]
    exact hαβ.symm
  set ℓ : Ω ⟶ C := hjbar.rep.lift' β α hℓeq with hℓ
  have hℓβ : ℓ ≫ pSbar = β := hjbar.rep.lift'_fst β α hℓeq
  have hℓα : ℓ ≫ pS = α := hjbar.rep.lift'_snd β α hℓeq
  haveI : Nonempty C := by
    obtain ⟨x⟩ : Nonempty Ω := inferInstance
    exact ⟨ℓ x⟩
  haveI : AlgebraicGeometry.IsIntegral C := isIntegral_of_isOpenImmersion pS
  have hdenseS : DenseRange pS := by
    have hopen : IsOpen (Set.range pS) := by
      have h := pS.isOpenMap Set.univ isOpen_univ
      simpa using h
    have hne : (Set.range pS).Nonempty := by
      obtain ⟨x⟩ : Nonempty C := inferInstance
      exact ⟨pS x, x, rfl⟩
    rw [DenseRange, dense_iff_inter_open]
    intro A hA hAne
    obtain ⟨y, -, hyA, hyR⟩ :=
      PreirreducibleSpace.isPreirreducible_univ A (Set.range pS) hA hopen
        (by simpa using hAne) (by simpa using hne)
    exact ⟨y, hyA, hyR⟩
  haveI : IsDominant (ℓ ≫ pS) := by
    rw [hℓα]
    infer_instance
  haveI : IsDominant ℓ := IsDominant.of_comp_of_isOpenImmersion ℓ pS
  haveI : IsDominant (ℓ ≫ pSbar) := by
    rw [hℓβ]
    infer_instance
  haveI : IsDominant pSbar := IsDominant.of_comp ℓ pSbar
  obtain ⟨hcm⟩ := hc
  rw [stackFunctionFieldPullback_eq_substack, substackFunctionFieldPullback_def]
  refine ⟨c, C, pS, pSbar, ?_, ?_, inferInstance, hdenseS, inferInstance, inferInstance,
    inferInstance, ?_⟩
  · exact ⟨hcm⟩
  · rw [← hg, hpSbar, hpS, hjbar.rep.map_fst']
    exact (hjbar.rep.w g).symm
  · intro _ _ _ x
    have e1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ pS)) (ψ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pS) (ψ x)) := by
      rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
      rfl
    have e2 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ pSbar)) x =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pSbar) x) := by
      rw [AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp]
      rfl
    have eα : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ pS)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) := by
      congr 1
    have eβ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (ℓ ≫ pSbar)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) := by
      congr 1
    have key : (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pS) (ψ x)) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ)
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap pSbar) x) := by
      rw [← e1, ← e2, eα, eβ]
      exact hFM x
    have hinj : Function.Injective
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap ℓ) :=
      RingHom.injective _
    exact hinj key

end HodgeAtoms.Stack
