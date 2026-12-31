module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.selected_affine_open_finite_type
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Topology.AlexandrovDiscrete
import TauCeti.RingTheory.Nagata

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Under a flat morphism of pure relative dimension `r` between separated finite-type DM stacks
over a field, maximal integral components of the scheme-theoretic inverse image `f⁻¹(Z)` of
dimension `n + r` correspond uniquely to inverse-image components of maximal integral components
of `Z` of dimension `n`. -/
@[blueprint "dm_flat_pullback_closed_fundamental_class.component_correspondence"]
theorem dmFlatPullback_componentCorrespondence {k : Type u} [Field k]
    {X Y : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (flat : IsFlatMorphismDMStacks f.left) (r : ℕ)
    (pure : IsPureRelativeDimensionDMStacks f.left r) (Z : ClosedSubstack Y.X) (n : ℤ)
    (W : IntegralClosedSubstack X)
    (hWdim : W.dimension = WithBot.some (Int.toNat (n + (r : ℤ)) : ℕ∞))
    (hnr : 0 ≤ n + (r : ℤ)) :
    (∀ V : IntegralClosedSubstack Y,
      V.W ≤ Z →
      (∀ V' : IntegralClosedSubstack Y, V'.W ≤ Z → V.W ≤ V'.W → V'.W ≤ V.W) →
      IsInverseImageComponent f V W →
      W.W ≤ Z.inverseImage f.left ∧
        ∀ W' : IntegralClosedSubstack X,
          W'.W ≤ Z.inverseImage f.left → W.W ≤ W'.W → W'.W ≤ W.W) ∧
    ((W.W ≤ Z.inverseImage f.left ∧
      ∀ W' : IntegralClosedSubstack X,
        W'.W ≤ Z.inverseImage f.left → W.W ≤ W'.W → W'.W ≤ W.W) →
      0 ≤ n ∧
      ∃ V₀ : IntegralClosedSubstack Y,
        V₀.W ≤ Z ∧
        (∀ V' : IntegralClosedSubstack Y, V'.W ≤ Z → V₀.W ≤ V'.W → V'.W ≤ V₀.W) ∧
        V₀.dimension = WithBot.some (Int.toNat n : ℕ∞) ∧
        IsInverseImageComponent f V₀ W ∧
        ∀ V : IntegralClosedSubstack Y, IsInverseImageComponent f V W → V = V₀) := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  obtain ⟨f_pts, hf_cont, hf_field⟩ := stackPoints_map_continuous (X := X.X) (Y := Y.X) f.left
  have hMemInv : ∀ (C : ClosedSubstack X.X) (D : ClosedSubstack Y.X),
      C ≤ D.inverseImage f.left ↔ IsContainedInInverseImage f.left D C := by
    intro C D
    refine Iff.trans ?_ (isContainedInInverseImage_iff f.left D C).symm
    constructor
    · intro h T x hx
      exact (D.mem_inverseImage_iff f.left T x).mp (h T x hx)
    · intro h T x hx
      exact (D.mem_inverseImage_iff f.left T x).mpr (h T x hx)
  have hEqIntegral : ∀ (V₁ V₂ : IntegralClosedSubstack Y), V₁.W = V₂.W → V₁ = V₂ := by
    intro V₁ V₂ hW
    obtain ⟨U, p, hpE, hpS⟩ := V₁.etaleAtlas_exists
    cases V₁
    cases V₂
    dsimp only at hW
    subst hW
    rename_i hdim₁ _ _ _ _ _ _ _ hdim₂
    have hEqDim : _ = _ := (hdim₁ U p hpE hpS).symm.trans (hdim₂ U p hpE hpS)
    subst hEqDim
    rfl
  have hReducedClosure : ∀ U : IntegralClosedSubstack X,
      ∃ V₀ : IntegralClosedSubstack Y,
        IsContainedInInverseImage f.left V₀.W U.W ∧
        ∀ D : ClosedSubstack Y.X, IsContainedInInverseImage f.left D U.W → V₀.W ≤ D := by
    intro U
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points U.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology U.W.toStack
    obtain ⟨η_U, hη_U⟩ := integral_points_generic U
    let K : Set (dmFiniteTypeProperStacks.points Y.X) :=
      closure {f_pts (U.W.pointsMap η_U)}
    have hK_closed : IsClosed K := isClosed_closure
    have hK_irr : IsIrreducible K := isIrreducible_singleton.closure
    obtain ⟨V₀, hV₀_pts⟩ :=
      exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY K hK_closed hK_irr
    refine ⟨V₀, ?_, ?_⟩
    · apply (isContainedInInverseImage_iff f.left V₀.W U.W).mpr
      intro T x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints U
        ((U.W.inclusionOver X).left.vcomp f.left) V₀.W (fun a => ?_) T ⟨x, hx⟩
      change V₀.W.objects.prop ⟨op a.S⟩ ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj)
      rw [hV₀_pts ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩]
      let q_U : dmFiniteTypeProperStacks.points U.W.toStack :=
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
      have hq_mem : q_U ∈ closure ({η_U} : Set _) := by
        rw [hη_U]
        exact Set.mem_univ q_U
      have hcont_comp : Continuous (f_pts ∘ U.W.pointsMap) :=
        hf_cont.comp U.W.pointsMap_embedding.continuous
      have hImg : (f_pts ∘ U.W.pointsMap) q_U ∈ K := by
        have h1 := image_closure_subset_closure_image hcont_comp ⟨q_U, hq_mem, rfl⟩
        simpa [K, Set.image_singleton] using h1
      have hEqPt : (f_pts ∘ U.W.pointsMap) q_U =
          (show dmFiniteTypeProperStacks.points Y.X from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (f.left.app ⟨op a.S⟩).toFunctor.obj a.x.obj⟩) :=
        hf_field ⟨a.S, a.isSpecOfField, a.x.obj⟩
      rwa [← hEqPt]
    · intro D hUD
      have hη_inD : f_pts (U.W.pointsMap η_U) ∈ Set.range D.pointsMap := by
        obtain ⟨⟨S, hS, u⟩, hu⟩ := Quot.exists_rep (show StackPoints U.W.toStack from η_U)
        have hpt : U.W.pointsMap η_U =
            (show dmFiniteTypeProperStacks.points X.X from Quot.mk _ ⟨S, hS, u.obj⟩) := by
          rw [← hu]
          rfl
        rw [hpt, hf_field ⟨S, hS, u.obj⟩]
        have huD : D.objects.prop ⟨op S⟩ ((f.left.app ⟨op S⟩).toFunctor.obj u.obj) :=
          (isContainedInInverseImage_iff f.left D U.W).mp hUD ⟨op S⟩ u.obj u.property
        exact ⟨Quot.mk _ ⟨S, hS, ⟨(f.left.app ⟨op S⟩).toFunctor.obj u.obj, huD⟩⟩, rfl⟩
      have hK_sub : K ⊆ Set.range D.pointsMap :=
        closure_minimal (Set.singleton_subset_iff.mpr hη_inD) (ClosedSubstack.pointsMap_isClosed_range D)
      intro T x hx
      refine IntegralClosedSubstack.map_mem_of_fieldPoints V₀ (V₀.W.inclusionOver Y).left D
        (fun a => ?_) T ⟨x, hx⟩
      have haK : (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈ K :=
        (hV₀_pts ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp a.x.property
      obtain ⟨q, hq⟩ := hK_sub haK
      obtain ⟨b, rfl⟩ := Quot.exists_rep (show StackPoints D.toStack from q)
      exact ClosedSubstack.mem_of_points_eq D ⟨a.S, a.isSpecOfField, a.x.obj⟩
        ⟨b.S, b.isSpecOfField, b.x.obj⟩ hq.symm b.x.property
  constructor
  · intro V hVZ hVmax hComp
    refine ⟨?_, ?_⟩
    · rw [hMemInv]
      apply (isContainedInInverseImage_iff f.left Z W.W).mpr
      intro T x hx
      exact hVZ T _ ((isContainedInInverseImage_iff f.left V.W W.W).mp hComp.1 T x hx)
    · intro W' hW'Z hWW'
      obtain ⟨V', hW'V', hV'le⟩ := hReducedClosure W'
      have hV'Z : V'.W ≤ Z := hV'le Z ((hMemInv W'.W Z).mp hW'Z)
      obtain ⟨V₀, hWV₀, hV₀le⟩ := hReducedClosure W
      have hV₀V : V₀.W ≤ V.W := hV₀le V.W hComp.1
      have hV₀V' : V₀.W ≤ V'.W := hV₀le V'.W
        ((isContainedInInverseImage_iff f.left V'.W W.W).mpr fun T x hx =>
          (isContainedInInverseImage_iff f.left V'.W W'.W).mp hW'V' T x (hWW' T x hx))
      have hVV₀ : V.W ≤ V₀.W := by
        rcases flat_components_dominate hX hY f flat V W hComp V₀.W hV₀V with hle | hnot
        · exact hle
        · exact False.elim (hnot hWV₀)
      have hVV' : V.W ≤ V'.W := le_trans hVV₀ hV₀V'
      have hV'V : V'.W ≤ V.W := hVmax V' hV'Z hVV'
      have hW'V : IsContainedInInverseImage f.left V.W W'.W :=
        (isContainedInInverseImage_iff f.left V.W W'.W).mpr fun T x hx =>
          hV'V T _ ((isContainedInInverseImage_iff f.left V'.W W'.W).mp hW'V' T x hx)
      exact hComp.2 W' hW'V hWW'
  · intro hWmax
    obtain ⟨V₀, hWV₀, hV₀le⟩ := hReducedClosure W
    have hV₀Z : V₀.W ≤ Z := hV₀le Z ((hMemInv W.W Z).mp hWmax.1)
    have hCompOfLe : ∀ V : IntegralClosedSubstack Y,
        V.W ≤ Z → IsContainedInInverseImage f.left V.W W.W → IsInverseImageComponent f V W := by
      intro V hVZ hWV
      refine ⟨hWV, fun W' hW'V hWW' => ?_⟩
      apply hWmax.2 W' _ hWW'
      rw [hMemInv]
      apply (isContainedInInverseImage_iff f.left Z W'.W).mpr
      intro T x hx
      exact hVZ T _ ((isContainedInInverseImage_iff f.left V.W W'.W).mp hW'V T x hx)
    have hCompV₀ : IsInverseImageComponent f V₀ W := hCompOfLe V₀ hV₀Z hWV₀
    have hV₀max : ∀ V' : IntegralClosedSubstack Y, V'.W ≤ Z → V₀.W ≤ V'.W → V'.W ≤ V₀.W := by
      intro V' hV'Z hle
      have hWV' : IsContainedInInverseImage f.left V'.W W.W :=
        (isContainedInInverseImage_iff f.left V'.W W.W).mpr fun T x hx =>
          hle T _ ((isContainedInInverseImage_iff f.left V₀.W W.W).mp hWV₀ T x hx)
      have hCompV' : IsInverseImageComponent f V' W := hCompOfLe V' hV'Z hWV'
      rcases flat_components_dominate hX hY f flat V' W hCompV' V₀.W hle with h | hnot
      · exact h
      · exact False.elim (hnot hWV₀)
    have hUnique : ∀ V : IntegralClosedSubstack Y, IsInverseImageComponent f V W → V = V₀ := by
      intro V hCompV
      have hV₀V : V₀.W ≤ V.W := hV₀le V.W hCompV.1
      have hVV₀ : V.W ≤ V₀.W := by
        rcases flat_components_dominate hX hY f flat V W hCompV V₀.W hV₀V with h | hnot
        · exact h
        · exact False.elim (hnot hWV₀)
      exact hEqIntegral V V₀ (le_antisymm hVV₀ hV₀V)
    have hV₀_fin : ∃ m : ℕ, V₀.dimension = WithBot.some (m : ℕ∞) := by
      let A := (selectedCoarseDenseAffineOpen Y V₀).2.2.1
      obtain ⟨hAff, hNe, _⟩ := selectedCoarseDenseAffineOpen_properties Y V₀
      obtain ⟨s, hs⟩ := selectedAffineOpenFiniteType Y V₀
      have hDimA : topologicalKrullDim A = V₀.dimension := coarseDenseAffineDimension Y V₀
      have _ : IsAffine A := hAff
      have _ : Nonempty A := hNe
      have _ : LocallyOfFiniteType s := hs
      have hNeTop : topologicalKrullDim A ≠ ⊤ :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_ne_top_of_locallyOfFiniteType s
      have hNeBot : topologicalKrullDim A ≠ ⊥ := by
        have hIrrNe : Nonempty (TopologicalSpace.IrreducibleCloseds A) :=
          ⟨⟨closure {Classical.choice hNe}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
        exact Order.krullDim_ne_bot_iff.mpr hIrrNe
      rw [hDimA] at hNeTop hNeBot
      cases hD : V₀.dimension with
      | bot => exact False.elim (hNeBot hD)
      | coe x =>
        cases x with
        | top => exact False.elim (hNeTop hD)
        | coe m => exact ⟨m, rfl⟩
    obtain ⟨m, hm⟩ := hV₀_fin
    have hW_from_V₀ : W.dimension = WithBot.some (Int.toNat ((m : ℤ) + (r : ℤ)) : ℕ∞) :=
      flat_pullback_dimension_over_field k hX hY f flat r pure (m : ℤ) V₀
        (by simpa using hm) (Int.natCast_nonneg m) W hCompV₀
    have hNatEq : Int.toNat ((m : ℤ) + (r : ℤ)) = Int.toNat (n + (r : ℤ)) := by
      have h1 : (WithBot.some (Int.toNat ((m : ℤ) + (r : ℤ)) : ℕ∞) : WithBot ℕ∞) =
          WithBot.some (Int.toNat (n + (r : ℤ)) : ℕ∞) := hW_from_V₀.symm.trans hWdim
      exact_mod_cast h1
    have hmn : (m : ℤ) = n := by omega
    have hn_nonneg : 0 ≤ n := by omega
    have hV₀_dim : V₀.dimension = WithBot.some (Int.toNat n : ℕ∞) := by
      rw [hm]
      have : Int.toNat n = m := by omega
      rw [this]
    exact ⟨hn_nonneg, V₀, hV₀Z, hV₀max, hV₀_dim, hCompV₀, hUnique⟩

end HodgeAtoms.Stack
