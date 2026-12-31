module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.pushforward_div_dimension_drop
import TauCeti.Topology.LocallyFinite.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import TauCeti.AlgebraicGeometry.Chow.Pushforward
public import TauCeti.AlgebraicGeometry.Curves.Basic

/-!
# Proper pushforward preserves rational equivalence (Stacks 02S2)

Let `k` be a field and `p : X ⟶ Y` a proper morphism over `k` of schemes locally of finite type
over `k`. The pushforward of `n`-cycles `Chow.cyclesMap k p` sends cycles rationally equivalent to
zero to cycles rationally equivalent to zero
([Stacks, Lemma 42.20.3](https://stacks.math.columbia.edu/tag/02S2)).

A cycle rationally equivalent to zero is `Σ_j (i_j)_* div(r_j)` for a locally finite family of
integral closed subschemes `W_j` of dimension `n + 1`. Since `p` is proper, the pushforward of a
locally finite sum is the locally finite sum of the pushforwards (the fibres of `p` are compact).
For each `j`, either `p(W_j)` has smaller dimension than `W_j`, and then `p_* (i_j)_* div(r_j) = 0`
(`def.chow.pushforward_div_dimension_drop`), or `p(W_j)` has the dimension of `W_j`, and then,
writing `T_j` for the scheme-theoretic image of `W_j`, `p_* (i_j)_* div(r_j)` is the pushforward
from `T_j` of the principal cycle of the norm of `r_j` (Stacks 02RT,
`def.chow.pushforward_div_norm`). The images `T_j` form a locally finite family, since `p` is a
closed map with compact fibres.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardChow/Reduction.lean
(`Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_killsPrincipalDivisor`,
`Stacks.Chow.algebraicCycle_map_finsum_apply`) and
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/GenericFibre.lean
(`Stacks.Chow.properPushforwardFactorsThroughRationalEquivalence_of_isProper`), Apache-2.0.
Modified: restated on TauCeti's Chow carrier over a field, with the dimension of a point its
height.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Order TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Proper pushforward preserves rational equivalence** (Stacks 02S2). Let `p : X ⟶ Y` be a
proper morphism over a field `k` of schemes locally of finite type over `k`. If an `n`-cycle `α`
on `X` is rationally equivalent to zero, so is its pushforward `p_* α` on `Y`. -/
@[blueprint "def.chow.pushforward_ratequiv", stacks 02S2]
theorem cyclesMap_mem_ratEquiv (k : Type u) [Field k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
    [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [p.IsOver (Spec (.of k))] [IsProper p] {n : ℤ}
    {α : cyclesOfDimension X n} (hα : α ∈ RatEquiv X n) :
    cyclesMap k p α ∈ RatEquiv Y n := by
  classical
  -- One member of the family: dimension drop (02S2 step) or the norm (02RT).
  have one : ∀ (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] [IsLocallyNoetherian W] (i : W ⟶ X)
      [IsClosedImmersion i] (r : W.functionFieldˣ),
      genericPoint W ∈ pointsOfDimension W (n + 1) →
      AlgebraicGeometry.AlgebraicCycle.map p height height
          (AlgebraicGeometry.AlgebraicCycle.map i height height
            (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)) = 0 ∨
        ∃ (T : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral T) (_ : IsLocallyNoetherian T) (iT : T ⟶ Y)
          (_ : IsClosedImmersion iT), genericPoint T ∈ pointsOfDimension T (n + 1) ∧
          Set.range iT ⊆ p '' Set.range i ∧ ∃ r' : T.functionFieldˣ,
          AlgebraicGeometry.AlgebraicCycle.map p height height
              (AlgebraicGeometry.AlgebraicCycle.map i height height
                (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r)) =
            AlgebraicGeometry.AlgebraicCycle.map iT height height
              (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r') := by
    intro W _ _ i _ r hW
    by_cases hdim : height (p (i (genericPoint W))) = height (genericPoint W)
    swap
    · exact Or.inl (HodgeAtoms.AlgebraicCycle.map_height_div_eq_zero_of_dim_ne k p i hdim r)
    right
    let : W.Over (Spec (.of k)) := ⟨i ≫ X ↘ Spec (.of k)⟩
    have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
    have : LocallyOfFiniteType (W ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (i ≫ X ↘ Spec (.of k)))
    -- Factor `q = i ≫ p` through its scheme-theoretic image `T`.
    set q : W ⟶ Y := i ≫ p with hq
    let T : Scheme.{u} := q.image
    let π : W ⟶ T := q.toImage
    let j : T ⟶ Y := q.imageι
    have hπj : π ≫ j = q := q.toImage_imageι
    let : T.Over (Spec (.of k)) := ⟨j ≫ Y ↘ Spec (.of k)⟩
    have : j.IsOver (Spec (.of k)) := ⟨rfl⟩
    have : π.IsOver (Spec (.of k)) := ⟨by
      change π ≫ j ≫ Y ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k)
      rw [reassoc_of% hπj, hq, Category.assoc, comp_over]⟩
    have : LocallyOfFiniteType (T ↘ Spec (.of k)) :=
      inferInstanceAs (LocallyOfFiniteType (j ≫ Y ↘ Spec (.of k)))
    have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (T ↘ Spec (.of k))
    have : IsProper q := by rw [hq]; infer_instance
    have : IsProper (π ≫ j) := by rw [hπj]; infer_instance
    have : IsProper π := IsProper.of_comp π j
    have hsurj : Function.Surjective π :=
      q.toImage_surjective_of_isClosed_range q.isClosedMap.isClosed_range
    have : IrreducibleSpace T := hsurj.irreducibleSpace π.continuous
    have : AlgebraicGeometry.IsIntegral T := isIntegral_of_irreducibleSpace_of_isReduced T
    have : IsDominant π := ⟨hsurj.denseRange⟩
    -- Dimensions of the generic points.
    set ξ := genericPoint W with hξ
    set η := genericPoint T with hη
    have hπξ : π ξ = η := π.genericPoint_eq_of_isDominant
    have hjη : height (j η) = height η := Scheme.Hom.height_apply_eq_height j η
    have hjη' : j η = p (i ξ) := by
      rw [← hπξ]
      change (π ≫ j) ξ = _
      rw [hπj]
      rfl
    have hηξ : height η = height ξ := by rw [← hjη, hjη', hdim]
    have hdimW : topologicalKrullDim W = topologicalKrullDim T := by
      have hW0 : coheight ξ = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
      have hT0 : coheight η = 0 := Order.coheight_eq_zero.mpr Scheme.isMax_genericPoint
      rw [← coheight_add_height_eq_topologicalKrullDim k ξ,
        ← coheight_add_height_eq_topologicalKrullDim k η, hW0, hT0, hηξ]
    refine ⟨T, inferInstance, inferInstance, j, inferInstance, ?_, ?_, ?_⟩
    · rw [mem_pointsOfDimension] at hW ⊢
      rwa [hηξ]
    · rintro _ ⟨t, rfl⟩
      obtain ⟨w, rfl⟩ := hsurj t
      exact ⟨i w, ⟨w, rfl⟩, (congrArg (fun f : W ⟶ Y ↦ f w) hπj).symm⟩
    let : Algebra T.functionField W.functionField := (AlgebraicGeometry.Scheme.Hom.functionFieldMap π).hom.toAlgebra
    refine ⟨Units.map (Algebra.norm T.functionField : W.functionField →* T.functionField) r, ?_⟩
    rw [← HodgeAtoms.AlgebraicCycle.map_height_div_eq_div_norm k π hdimW r,
      ← AlgebraicGeometry.AlgebraicCycle.map_height_comp k π j,
      ← AlgebraicGeometry.AlgebraicCycle.map_height_comp k i p]
    have key : ∀ (f g : W ⟶ Y) [QuasiCompact f] [QuasiCompact g], f = g →
        AlgebraicGeometry.AlgebraicCycle.map f height height
            (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
          AlgebraicGeometry.AlgebraicCycle.map g height height
            (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) := by
      rintro f g _ _ rfl
      rfl
    exact key _ _ hπj.symm
  -- The pushforward of a locally finite sum is the sum of the pushforwards.
  have hsum : ∀ (F : RatEquivFamily X n) (y : Y),
      AlgebraicGeometry.AlgebraicCycle.map p height height F.cycle y =
        ∑ᶠ j, AlgebraicGeometry.AlgebraicCycle.map p height height (F.component j) y := by
    intro F y
    set K : Set X := p ⁻¹' {y} with hKdef
    have hK : IsCompact K := p.isProperMap.isCompact_preimage isCompact_singleton
    have hJ : {j | (Set.range (F.i j) ∩ K).Nonempty}.Finite :=
      F.locallyFinite.finite_nonempty_inter_compact hK
    set w : X → ℤ := fun x ↦ (p.residueDegree x : ℤ) with hw
    have ht : ∀ j ∉ hJ.toFinset, ∀ x : K, F.component j x = 0 := by
      intro j hj x
      by_contra hx
      exact hj (hJ.mem_toFinset.mpr ⟨x, F.support_component_subset j hx, x.2⟩)
    have hsupp : ∀ j, Function.HasFiniteSupport fun x : K ↦ F.component j x * w x := by
      intro j
      refine (((F.component j).locallyFiniteSupport.finite_inter_support_of_isCompact
        hK).preimage Subtype.coe_injective.injOn).subset fun x hx ↦ ?_
      exact ⟨x.2, (mul_ne_zero_iff.mp hx).1⟩
    have hct : ∀ x : K, F.cycle x = ∑ j ∈ hJ.toFinset, F.component j x := by
      intro x
      rw [RatEquivFamily.cycle_apply]
      refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
      by_contra hjt
      exact hj (ht j hjt x)
    have hpush : ∀ d : AlgebraicCycle X ℤ,
        AlgebraicGeometry.AlgebraicCycle.map p height height d y = ∑ᶠ x : K, d x * w x := by
      intro d
      rw [AlgebraicGeometry.AlgebraicCycle.map_height_apply k, ← finsum_set_coe_eq_finsum_mem]
    rw [hpush]
    simp_rw [hpush]
    calc (∑ᶠ x : K, F.cycle x * w x)
        = ∑ᶠ x : K, ∑ j ∈ hJ.toFinset, F.component j x * w x :=
          finsum_congr fun x ↦ by rw [hct x, Finset.sum_mul]
      _ = ∑ j ∈ hJ.toFinset, ∑ᶠ x : K, F.component j x * w x :=
          finsum_sum_comm hJ.toFinset _ fun j _ ↦ hsupp j
      _ = ∑ᶠ j, ∑ᶠ x : K, F.component j x * w x := by
          refine (finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_).symm
          by_contra hjt
          exact hj (finsum_eq_zero_of_forall_eq_zero fun x ↦ by rw [ht j hjt x, zero_mul])
  obtain ⟨F, hF⟩ := mem_ratEquiv_iff.mp hα
  -- The new family: the members whose pushforward is a principal cycle on the image.
  set P : F.ι → Prop := fun j ↦
    ∃ (T : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral T) (_ : IsLocallyNoetherian T) (iT : T ⟶ Y)
      (_ : IsClosedImmersion iT), genericPoint T ∈ pointsOfDimension T (n + 1) ∧
      Set.range iT ⊆ p '' Set.range (F.i j) ∧ ∃ r' : T.functionFieldˣ,
      AlgebraicGeometry.AlgebraicCycle.map p height height
          (AlgebraicGeometry.AlgebraicCycle.map (F.i j) height height
            (TauCeti.AlgebraicGeometry.AlgebraicCycle.div (F.r j))) =
        AlgebraicGeometry.AlgebraicCycle.map iT height height
          (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r') with hP
  have hzero : ∀ j, ¬ P j →
      AlgebraicGeometry.AlgebraicCycle.map p height height (F.component j) = 0 := fun j hj ↦ by
    rw [RatEquivFamily.component_def]
    exact (one (F.W j) (F.i j) (F.r j) (F.genericPoint_mem j)).resolve_right hj
  choose T hTi hTn iT hiT hTdim hTrange r' heq using fun j : {j // P j} ↦ j.2
  have hfib : ∀ y : Y, IsCompact (p ⁻¹' {y}) := fun y ↦
    p.isProperMap.isCompact_preimage isCompact_singleton
  let G : RatEquivFamily Y n :=
    { ι := {j // P j}
      W := T
      i := iT
      isClosedImmersion := hiT
      isIntegral := hTi
      genericPoint_mem := hTdim
      r := r'
      locallyFinite := ((F.locallyFinite.image_of_isClosedMap p.isClosedMap hfib).comp_injective
        Subtype.val_injective).subset hTrange }
  refine mem_ratEquiv_iff.mpr ⟨G, Function.locallyFinsuppWithin.ext fun y ↦ ?_⟩
  rw [RatEquivFamily.cycle_apply, coe_cyclesMap, ← hF, hsum F y]
  have hG : ∀ j : {j // P j}, G.component j y =
      AlgebraicGeometry.AlgebraicCycle.map p height height (F.component j.1) y := by
    intro j
    rw [RatEquivFamily.component_def, RatEquivFamily.component_def, heq j]
  simp_rw [hG]
  rw [finsum_subtype_eq_finsum_cond
    (f := fun j : F.ι ↦ AlgebraicGeometry.AlgebraicCycle.map p height height (F.component j) y) P]
  refine finsum_congr fun j ↦ ?_
  by_cases hj : P j
  · have _ : Unique (P j) := ⟨⟨hj⟩, fun _ ↦ rfl⟩
    rw [finsum_unique]
  · have _ : IsEmpty (P j) := ⟨hj⟩
    rw [finsum_of_isEmpty, hzero j hj]
    rfl

end HodgeAtoms.Chow
