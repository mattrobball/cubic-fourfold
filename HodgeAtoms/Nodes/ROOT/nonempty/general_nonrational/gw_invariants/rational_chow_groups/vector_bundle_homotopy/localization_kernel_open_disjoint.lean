module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.basis_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Topology.AlexandrovDiscrete
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step of the localization kernel: distinct basis cycles have disjoint flat pullback
supports along the open complement inclusion. -/
@[blueprint "localization_kernel_open_disjoint"]
theorem chowLocalizationKernelOpenDisjoint
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (V W : {W : IntegralSubstack.IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (hVW : V ≠ W)
    (Z : {W : IntegralSubstack.IntegralClosedSubstack (Z₀.openComplement X).1 //
      W.dimension = WithBot.some (Int.toNat (k + 0 : ℤ) : ℕ∞) ∧ 0 ≤ k + 0})
    (hZ : (flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k V.1 V.2.1 V.2.2)) Z ≠ 0) :
    (flatPullbackBasisCycle hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim k W.1 W.2.1 W.2.2)) Z = 0 := by
  classical
  by_contra hW
  let U := (Z₀.openComplement X).1
  let j := (Z₀.openComplement X).2
  have hcomp_of_ne : ∀ (A : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
      (flatPullbackBasisCycle hU hX j hj 0 hjdim k A.1 A.2.1 A.2.2
        (flat_pullback_dimension_over_field K hU hX j hj 0 hjdim k A.1 A.2.1 A.2.2)) Z ≠ 0 →
      IsInverseImageComponent j A.1 Z.1 := by
    intro A hA
    by_contra hnot
    apply hA
    unfold flatPullbackBasisCycle
    change (Finsupp.applyAddHom Z) _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun U' _ => ?_
    change (Finsupp.single _ _) Z = 0
    refine Finsupp.single_eq_of_ne ?_
    intro hEq
    exact hnot (congrArg Subtype.val hEq ▸ U'.2)
  have hZV : IsInverseImageComponent j V.1 Z.1 := hcomp_of_ne V hZ
  have hZW : IsInverseImageComponent j W.1 Z.1 := hcomp_of_ne W hW
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points U.X) :=
    dmFiniteTypeProperStacks.pointsTopology U.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack
  obtain ⟨j_pts, hj_cont, hj_field⟩ := stackPoints_map_continuous (X := U.X) (Y := X.X) j.left
  obtain ⟨η_Z, hη_Z⟩ := integral_points_generic Z.1
  let Kset : Set (dmFiniteTypeProperStacks.points X.X) := closure {j_pts (Z.1.W.pointsMap η_Z)}
  obtain ⟨V₀, hV₀_pts⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    X hX Kset isClosed_closure isIrreducible_singleton.closure
  have hZV₀ : IsContainedInInverseImage j.left V₀.W Z.1.W := by
    apply (isContainedInInverseImage_iff ..).mpr
    intro T x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints Z.1
      ((Z.1.W.inclusionOver U).left.vcomp j.left) V₀.W (fun a => ?_) T ⟨x, hx⟩
    change V₀.W.objects.prop ⟨op a.S⟩ ((j.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
    rw [hV₀_pts ⟨a.S, a.isSpecOfField, (j.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩]
    let q_Z : dmFiniteTypeProperStacks.points Z.1.W.toStack :=
      Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
    have hq_mem : q_Z ∈ closure ({η_Z} : Set _) := by
      rw [hη_Z]; exact Set.mem_univ q_Z
    have hcont_comp : Continuous (j_pts ∘ Z.1.W.pointsMap) :=
      hj_cont.comp Z.1.W.pointsMap_embedding.continuous
    have hImg : (j_pts ∘ Z.1.W.pointsMap) q_Z ∈ Kset := by
      have h1 := image_closure_subset_closure_image hcont_comp ⟨q_Z, hq_mem, rfl⟩
      simpa [Kset, Set.image_singleton] using h1
    have hEqPt : (j_pts ∘ Z.1.W.pointsMap) q_Z =
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (j.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
      hj_field ⟨a.S, a.isSpecOfField, a.x.obj⟩
    rwa [← hEqPt]
  have hV₀_le : ∀ D : ClosedSubstack X.X, IsContainedInInverseImage j.left D Z.1.W → V₀.W ≤ D := by
    intro D hZD
    have hη_inD : j_pts (Z.1.W.pointsMap η_Z) ∈ Set.range D.pointsMap := by
      obtain ⟨⟨S, hS, u⟩, hu⟩ := Quot.exists_rep (show StackPoints Z.1.W.toStack from η_Z)
      have hpt : Z.1.W.pointsMap η_Z =
          (show dmFiniteTypeProperStacks.points U.X from Quot.mk _ ⟨S, hS, u.obj⟩) := by
        rw [← hu]; rfl
      rw [hpt, hj_field ⟨S, hS, u.obj⟩]
      have huD : D.objects.prop ⟨op S⟩ ((j.left.app ⟨op S⟩).toFunctor.obj u.obj) :=
        (inverseImage_prop_iff j.left D.objects ⟨op S⟩ u.obj).mp
          ((isContainedInInverseImage_iff j.left D Z.1.W).mp hZD ⟨op S⟩ u.obj u.property)
      exact ⟨Quot.mk _ ⟨S, hS, ⟨(j.left.app ⟨op S⟩).toFunctor.obj u.obj, huD⟩⟩, rfl⟩
    have hK_sub : Kset ⊆ Set.range D.pointsMap :=
      closure_minimal (Set.singleton_subset_iff.mpr hη_inD) (ClosedSubstack.pointsMap_isClosed_range D)
    intro T x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V₀ (V₀.W.inclusionOver X).left D
      (fun a => ?_) T ⟨x, hx⟩
    have haK : (show dmFiniteTypeProperStacks.points X.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ Kset :=
      (hV₀_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
    obtain ⟨q, hq⟩ := hK_sub haK
    obtain ⟨b, rfl⟩ := Quot.exists_rep (show StackPoints D.toStack from q)
    exact ClosedSubstack.mem_of_points_eq D ⟨a.S, a.isSpecOfField, a.x.obj⟩
      ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
  have hV₀V : V₀.W ≤ V.1.W := hV₀_le V.1.W hZV.1
  have hVV₀ : V.1.W ≤ V₀.W :=
    (flat_components_dominate hU hX j hj V.1 Z.1 hZV V₀.W hV₀V).resolve_right (not_not.mpr hZV₀)
  have hV₀W : V₀.W ≤ W.1.W := hV₀_le W.1.W hZW.1
  have hWV₀ : W.1.W ≤ V₀.W :=
    (flat_components_dominate hU hX j hj W.1 Z.1 hZW V₀.W hV₀W).resolve_right (not_not.mpr hZV₀)
  have hEqW : V.1.W = W.1.W := le_antisymm (le_trans hVV₀ hV₀W) (le_trans hWV₀ hV₀V)
  apply hVW
  apply Subtype.ext
  obtain ⟨A, p, hpE, hpS⟩ := V.1.etaleAtlas_exists
  rcases V with ⟨⟨s₁, f₁, d₁, V₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩, hv1⟩
  rcases W with ⟨⟨s₂, f₂, d₂, V₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩, hw1⟩
  dsimp only at hEqW ⊢
  subst hEqW
  have hEqDim : dim₁ = dim₂ := (hdim₁ A p hpE hpS).symm.trans (hdim₂ A p hpE hpS)
  subst hEqDim
  rfl

end HodgeAtoms.Stack
