module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import StacksFrontier.AlgebraicGeometry.Properties.DimensionFunctionClosure

public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
open scoped Classical

/-- A closed cover disjoint at height one computes image one-cycles additively. -/
theorem imageCycle_closedCover {C Y : Scheme.{0}} [IsNoetherian C]
    (f : C ⟶ Y) [QuasiCompact f] {ι : Type} [Fintype ι]
    (D : ι → Scheme.{0}) [∀ i, IsNoetherian (D i)]
    (p : ∀ i, D i ⟶ C) [∀ i, IsClosedImmersion (p i)]
    (cov : ∀ x : C, ∃ i, x ∈ Set.range (p i))
    (sep : ∀ x : C, Order.height x = 1 → ∀ i j, x ∈ Set.range (p i) →
      x ∈ Set.range (p j) → i = j) :
    imageCycle f = ∑ i, imageCycle (p i ≫ f) := by
  have hc : fundamentalCycle C = ∑ i, AlgebraicCycle.map (p i) Order.height Order.height
      (fundamentalCycle (D i)) := by
    ext x
    rw [Function.locallyFinsuppWithin.coe_sum, Finset.sum_apply]
    by_cases hx : Order.height x = 1
    · obtain ⟨i,y,rfl⟩ := cov x
      rw [Finset.sum_eq_single i, AlgebraicCycle.map_height_apply_of_isClosedImmersion]
      · have emb := (p i).isClosedEmbedding
        have hmax : IsMax (p i y) ↔ IsMax y := by
          constructor
          · intro h z hz
            exact emb.isInducing.specializes_iff.mp (h (emb.isInducing.specializes_iff.mpr hz))
          · intro h z hz
            obtain ⟨j,w,rfl⟩ := cov z
            have hij := sep _ hx i j ⟨y,rfl⟩
              (Specializes.mem_closed hz (p j).isClosedEmbedding.isClosed_range ⟨w,rfl⟩)
            subst j
            exact emb.isInducing.specializes_iff.mpr (h (emb.isInducing.specializes_iff.mp hz))
        simp only [fundamentalCycle, Function.locallyFinsuppWithin.coe_mk,
          ← Stacks.AlgebraicGeometry.isMax_iff_closure_mem_irreducibleComponents,
          hmax, Scheme.Hom.height_apply_eq_height]
      · intro j _ hji
        exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ fun hj =>
          hji (sep _ hx _ _ hj ⟨y,rfl⟩)
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [fundamentalCycle, hx]
      intro i _
      by_cases hi : x ∈ Set.range (p i)
      · obtain ⟨y,rfl⟩ := hi
        rw [AlgebraicCycle.map_height_apply_of_isClosedImmersion]
        rw [Scheme.Hom.height_apply_eq_height] at hx
        simp [fundamentalCycle, hx]
      exact AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hi
  apply Subtype.ext
  let G := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup Y
  change _ = G.subtype (∑ i, imageCycle (p i ≫ f))
  rw [map_sum]
  change AlgebraicCycle.map f Order.height Order.height (fundamentalCycle C) =
    ∑ i, AlgebraicCycle.map (p i ≫ f) Order.height Order.height (fundamentalCycle (D i))
  let push : AlgebraicCycle C ℤ →+ AlgebraicCycle Y ℤ :=
    AddMonoidHom.mk' _ (AlgebraicCycle.map_add f Order.height Order.height)
  rw [hc]
  refine (map_sum push (fun i => AlgebraicCycle.map (p i) Order.height Order.height (fundamentalCycle (D i))) Finset.univ).trans ?_
  exact Finset.sum_congr rfl fun i _ =>
    (AlgebraicCycle.map_height_comp_of_isClosedImmersion (p i) f _).symm

end HodgeAtoms
